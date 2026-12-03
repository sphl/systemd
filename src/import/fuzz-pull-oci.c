/* SPDX-License-Identifier: LGPL-2.1-or-later */

/* Fuzz target for what systemd-pull parses from an OCI registry, as root: the authentication challenge,
 * the bearer token, the image index, the manifest and the image configuration, which it turns into a
 * .nspawn file. All of that is internal to pull-oci.c and runs from the callbacks of its download jobs,
 * hence the implementation is included here, and the jobs are completed without any download.
 *
 * Input: the registry's responses, separated by NUL bytes, which JSON cannot contain. Each goes to the first
 * pending job: the bearer token, else the manifest, else the configuration. For the manifest job, the first
 * byte selects the response: 'i'/'I' an OCI index/Docker manifest list, 'm'/'M' an OCI/Docker manifest,
 * 'n' no Content-Type (as for file:// URLs), 'a' HTTP 401 with the rest as challenge, anything else an
 * unexpected Content-Type. Checksums are not verified, since the registry picks the digests too. Once the
 * manifest is processed, its layers count as downloaded, so that the pull completes. */

#include <fcntl.h>
#include <stdio.h>

#include "alloc-util.h"
#include "fd-util.h"
#include "fileio.h"
#include "fs-util.h"
#include "fuzz.h"
#include "path-util.h"
#include "pull-job.h"
#include "pull-oci.h"
#include "rm-rf.h"
#include "signal-util.h"
#include "string-util.h"
#include "strv.h"
#include "tests.h"
#include "tmpfile-util.h"

/* Include the implementation directly, so we can poke at its internals. */
#include "pull-oci.c"

static void on_finished(OciPull *pull, int error, void *userdata) {
        bool *finished = ASSERT_PTR(userdata);

        *finished = true;
}

static PullJob* pending_job(OciPull *i) {
        if (i->bearer_token_job && !PULL_JOB_IS_COMPLETE(i->bearer_token_job))
                return i->bearer_token_job;
        if (!PULL_JOB_IS_COMPLETE(i->manifest_job))
                return i->manifest_job;
        if (i->config_job && !PULL_JOB_IS_COMPLETE(i->config_job))
                return i->config_job;
        return NULL;
}

/* Completes the job with the response, as pull_job_finish() does once the download is done */
static void respond(OciPull *i, PullJob *j, const char *data, size_t size) {
        const char *content_type = NULL;

        if (j == i->manifest_job) {
                char kind = 0;

                if (size > 0) {
                        kind = data[0];
                        data++;
                        size--;
                }

                switch (kind) {
                case 'a':
                        ASSERT_OK(free_and_strndup(&j->authentication_challenge, data, size));
                        j->state = PULL_JOB_FAILED;
                        j->error = -ENOKEY;
                        j->on_finished(j);
                        return;
                case 'i':
                        content_type = "application/vnd.oci.image.index.v1+json";
                        break;
                case 'I':
                        content_type = "application/vnd.docker.distribution.manifest.list.v2+json";
                        break;
                case 'm':
                        content_type = "application/vnd.oci.image.manifest.v1+json";
                        break;
                case 'M':
                        content_type = "application/vnd.docker.distribution.manifest.v2+json";
                        break;
                case 'n':
                        break;
                default:
                        content_type = "text/html";
                }
        }

        ASSERT_OK(free_and_strdup(&j->content_type, content_type));

        /* Like pull-job.c, NUL terminate the payload */
        iovec_done(&j->payload);
        j->payload = IOVEC_MAKE(ASSERT_NOT_NULL(memdup_suffix0(data, size)), size);
        j->state = PULL_JOB_DONE;
        j->on_finished(j); /* May free the job */
}

/* The settings must be exactly the ones pull-oci.c writes, one per line, so that nothing in the
 * configuration can inject others */
static void check_nspawn_settings(const char *dir) {
        _cleanup_free_ char *path = NULL, *settings = NULL;
        _cleanup_strv_free_ char **lines = NULL;
        const char *kill_signal;
        size_t size;
        int r;

        path = ASSERT_NOT_NULL(path_join(dir, "fuzz.nspawn"));
        r = read_full_file(path, &settings, &size);
        if (r == -ENOENT)
                return;
        ASSERT_OK(r);

        for (size_t k = 0; k < size; k++)
                ASSERT_TRUE(settings[k] == '\n' || !char_is_cc(settings[k]));

        lines = ASSERT_NOT_NULL(strv_split_newlines(settings));
        ASSERT_GE(strv_length(lines), 4u);
        ASSERT_STREQ(lines[0], "# Generated from OCI configuration object");
        ASSERT_STREQ(lines[1], "[Exec]");
        ASSERT_STREQ(lines[2], "Boot=no");
        kill_signal = ASSERT_NOT_NULL(startswith(lines[3], "KillSignal="));
        ASSERT_OK(signal_from_string(kill_signal));
        STRV_FOREACH(l, lines + 4)
                ASSERT_NOT_NULL(STARTSWITH_SET(*l, "User=", "WorkingDirectory=", "Environment=",
                                               "Parameters="));
}

/* The mount stack must link each layer, in order, to the directory named after its digest, next to it in
 * the image root */
static void check_mstack(const char *dir, size_t n_layers) {
        _cleanup_free_ char *path = NULL;
        _cleanup_close_ int fd = -EBADF;

        path = ASSERT_NOT_NULL(path_join(dir, "fuzz.mstack"));
        fd = xopenat(AT_FDCWD, path, O_DIRECTORY);
        if (fd == -ENOENT)
                return;
        ASSERT_OK(fd);

        for (size_t k = 0; k <= n_layers; k++) {
                _cleanup_free_ char *name = NULL, *target = NULL;
                const char *hash;
                int r;

                ASSERT_OK_ERRNO(asprintf(&name, "layer@%zu", k));
                r = readlinkat_malloc(fd, name, &target);
                if (k == n_layers) {
                        ASSERT_ERROR(r, ENOENT);
                        break;
                }
                ASSERT_OK(r);

                hash = ASSERT_NOT_NULL(startswith(target, "../.oci-sha256:"));
                ASSERT_EQ(strlen(hash), (size_t) SHA256_DIGEST_SIZE * 2);
                ASSERT_TRUE(in_charset(hash, LOWERCASE_HEXDIGITS));
        }
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
        _cleanup_(rm_rf_physical_and_freep) char *dir = NULL;
        _cleanup_(oci_pull_unrefp) OciPull *i = NULL;
        bool finished = false;

        if (outside_size_range(size, /* lower= */ 0, 64 * 1024))
                return 0;

        fuzz_setup_logging();

        ASSERT_OK(mkdtemp_malloc("/tmp/fuzz-pull-oci-XXXXXX", &dir));

        /* Fails without libcurl */
        if (oci_pull_new(&i, /* event= */ NULL, dir, on_finished, &finished) < 0)
                return 0;

        /* The event loop never runs, so curl never contacts the registry */
        ASSERT_OK(oci_pull_start(i, "registry.invalid/fuzz:latest", "fuzz", /* flags= */ 0));

        for (const char *p = (const char*) data, *end = p + size; p && !finished;) {
                PullJob *j = pending_job(i);
                if (!j)
                        break;

                const char *nul = memchr(p, 0, end - p);
                respond(i, j, p, (nul ?: end) - p);
                p = nul ? nul + 1 : NULL;
        }

        /* Pretend the layers are downloaded, so that the pull writes the .mstack and .nspawn files */
        if (!finished && i->n_layers > 0) {
                i->queued_layer_jobs = ordered_set_free(i->queued_layer_jobs);
                i->active_layer_jobs = set_free(i->active_layer_jobs);
                (void) oci_pull_work(i);
        }

        check_nspawn_settings(dir);
        check_mstack(dir, i->n_layers);

        return 0;
}
