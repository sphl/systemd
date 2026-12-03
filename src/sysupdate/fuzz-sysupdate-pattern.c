/* SPDX-License-Identifier: LGPL-2.1-or-later */

/* Fuzz target for the MatchPattern= logic of systemd-sysupdate, which runs as root on the host, also when
 * updating a container guest via --root=: the guest then provides the transfer definitions and the names of
 * the files in its source and target directories, while the server provides the manifest of URL sources.
 * The patterns extract the version and further fields from these names, and are formatted into the name of
 * the file or partition to install. Extended attributes of the guest's files and in UAPI.16 manifests may
 * restrict instances to specific systems, see MatchXAttr=.
 *
 * Input: the transfer definition, the manifest (SHA256SUMS or UAPI.16), and "name=value" lines, separated
 * by NUL bytes. Each file the manifest lists is created below the source and target paths in the guest's
 * root directory, and gets the extended attribute "user.<name>" of each line, with commas in the value
 * turned into NUL bytes. The manifest is handed over through the cache of downloaded manifests, so that
 * nothing is downloaded. */

#include "alloc-util.h"
#include "fd-util.h"
#include "fileio.h"
#include "fs-util.h"
#include "fuzz.h"
#include "hashmap.h"
#include "host-properties.h"
#include "iovec-util.h"
#include "manifest-util.h"
#include "mkdir.h"
#include "path-util.h"
#include "rm-rf.h"
#include "string-util.h"
#include "strv.h"
#include "sysupdate.h"
#include "sysupdate-cache.h"
#include "sysupdate-instance.h"
#include "sysupdate-resource.h"
#include "sysupdate-transfer.h"
#include "tests.h"
#include "tmpfile-util.h"
#include "xattr-util.h"

#define NAMES_MAX 64U
#define XATTRS_MAX 16U

/* Defined in sysupdate.c next to main(), and only used by transfer_vacuum(), which isn't called here */
bool component_version_is_protected(const Context *c, const char *version) {
        return false;
}

/* Resolves the path as transfer_resolve_paths() does with --root=, i.e. below the guest's root directory for
 * file system resources. Returns < 0 if the resource is refused, 0 if its path is not resolved, and > 0 if
 * it is backed by a directory in the guest's root directory. */
static int resolve_path(Resource *rr, const char *root) {
        int r;

        assert(rr);

        /* Partitions need a block device, and paths relative to the ESP or XBOOTLDR look for those */
        if (rr->type == RESOURCE_PARTITION ||
            (RESOURCE_IS_FILESYSTEM(rr->type) && rr->path_relative_to != PATH_RELATIVE_TO_ROOT))
                return 0;

        r = resource_resolve_path(rr, root, /* relative_to_directory= */ NULL, /* node= */ NULL);
        if (r < 0)
                return r;

        return RESOURCE_IS_FILESYSTEM(rr->type);
}

/* The properties of the system the extended attributes are matched against, loaded from the guest's root */
static void write_host_properties(const char *root) {
        STRV_FOREACH_PAIR(file, contents,
                          STRV_MAKE("etc/hostname", "fuzzhost",
                                    "etc/machine-id", "0123456789abcdef0123456789abcdef",
                                    "etc/machine-info", "TAGS=tag1:tag2",
                                    "etc/os-release",
                                    "ID=fuzz\nVERSION_ID=2.5\nIMAGE_ID=img\nIMAGE_VERSION=7.1")) {
                _cleanup_free_ char *path = ASSERT_NOT_NULL(path_join(root, *file));

                ASSERT_OK(write_string_file(path, *contents,
                                            WRITE_STRING_FILE_CREATE|WRITE_STRING_FILE_MKDIR_0755));
        }
}

static void set_xattrs(const char *path, const char *xattrs) {
        size_t n = 0;

        for (const char *p = xattrs; *p && n < XATTRS_MAX; n++) {
                _cleanup_free_ char *line = NULL, *name = NULL;
                size_t len = strcspn(p, "\n");
                char *e;

                line = ASSERT_NOT_NULL(strndup(p, len));
                p += len + (p[len] != 0);

                e = strchr(line, '=');
                if (!e)
                        continue;
                *e++ = 0;

                name = ASSERT_NOT_NULL(strjoin("user.", line));
                size_t size = strlen(e);
                for (char *c = e; (c = strchr(c, ',')); c++)
                        *c = 0;

                (void) xsetxattr_full(AT_FDCWD, path, /* at_flags= */ 0, name, e, size,
                                      /* xattr_flags= */ 0);
        }
}

/* Creates the files the manifest lists below the resource's path, as directories where those are expected */
static void create_files(const Resource *rr, const char *manifest, size_t size, const char *xattrs) {
        _cleanup_fclose_ FILE *f = NULL;

        if (size == 0)
                return;

        f = ASSERT_NOT_NULL(fmemopen_unlocked((char*) manifest, size, "r"));

        for (size_t line_nr = 0, n = 0; n < NAMES_MAX; n++) {
                _cleanup_free_ char *name = NULL, *path = NULL;
                _cleanup_(iovec_done) struct iovec digest = {};
                int r;

                if (manifest_parse_sums(f, &line_nr, &name, &digest) <= 0)
                        break;

                path = ASSERT_NOT_NULL(path_join(rr->path, name));
                if (IN_SET(rr->type, RESOURCE_DIRECTORY, RESOURCE_SUBVOLUME))
                        r = mkdir_p(path, 0755);
                else
                        r = touch_file(path, /* parents= */ true, USEC_INFINITY,
                                       UID_INVALID, GID_INVALID, 0644);
                if (r >= 0)
                        set_xattrs(path, xattrs);
        }
}

/* Whatever the names and the version, the instance must end up strictly below the target path. Note that
 * path_startswith() skips "." components, so that the remainder is empty if the path refers to the target
 * path itself. */
static void check_target_path(const Transfer *t, const char *path) {
        const char *rel;

        rel = ASSERT_NOT_NULL(path_startswith(path, t->target.path));
        ASSERT_TRUE(path_is_safe(rel));
}

/* Returns the part of the input up to the next NUL byte, and moves past it */
static const char* next_part(const char **p, const char *end, size_t *ret_size) {
        const char *part, *nul;

        assert(p);
        assert(*p);
        assert(end);
        assert(ret_size);

        part = *p;
        nul = memchr(part, 0, end - part);
        *ret_size = (nul ?: end) - part;
        *p = nul ? nul + 1 : end;
        return part;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
        _cleanup_(rm_rf_physical_and_freep) char *root = NULL;
        _cleanup_free_ char *definition = NULL, *xattrs = NULL, *path = NULL;
        _cleanup_(transfer_freep) Transfer *t = NULL;
        _cleanup_hashmap_free_ Hashmap *web_cache = NULL;
        _cleanup_(host_properties_done) HostProperties host = {};
        const char *p = (const char*) data, *end = p + size, *part, *manifest;
        size_t part_size, manifest_size;
        Context context = { .installdb_fd = -EBADF };
        bool source_local, target_local;
        int r;

        if (outside_size_range(size, /* lower= */ 0, 16 * 1024))
                return 0;

        fuzz_setup_logging();

        part = next_part(&p, end, &part_size);
        definition = ASSERT_NOT_NULL(memdup_suffix0(part, part_size));
        manifest = next_part(&p, end, &manifest_size);
        part = next_part(&p, end, &part_size);
        xattrs = ASSERT_NOT_NULL(memdup_suffix0(part, part_size));

        ASSERT_OK(mkdtemp_malloc("/tmp/fuzz-sysupdate-pattern-XXXXXX", &root));
        write_host_properties(root);
        path = ASSERT_NOT_NULL(path_join(root, "fuzz.transfer"));
        ASSERT_OK(write_string_file(path, definition, WRITE_STRING_FILE_CREATE));

        t = ASSERT_NOT_NULL(transfer_new(&context));
        if (transfer_read_definition(t, path, (const char**) STRV_EMPTY, /* features= */ NULL) < 0)
                return 0;

        r = resolve_path(&t->source, root);
        if (r < 0)
                return 0;
        source_local = r > 0;

        r = resolve_path(&t->target, root);
        if (r < 0)
                return 0;
        target_local = r > 0;

        if (source_local)
                create_files(&t->source, manifest, manifest_size, xattrs);
        if (target_local)
                create_files(&t->target, manifest, manifest_size, xattrs);

        if (RESOURCE_IS_URL(t->source.type)) {
                Resource *rr = &t->source;

                if (!rr->manifest_path)
                        ASSERT_OK(free_and_strdup(&rr->manifest_path, "https://fuzz.invalid/manifest"));

                ASSERT_OK(web_cache_add_item(&web_cache, rr->manifest_path, /* verified= */ false,
                                             manifest, manifest_size));

                /* A cache miss would download the manifest */
                ASSERT_NOT_NULL(web_cache_get_item(web_cache, rr->manifest_path, /* verified= */ false));
        } else if (!source_local)
                return 0;

        if (resource_load_instances(
                            &t->source,
                            /* verify= */ false,
                            /* certificates= */ NULL,
                            /* n_certificates= */ 0,
                            &web_cache,
                            &(const XAttrMatchFilter) {
                                    .mask = resource_xattr_match_mask(&t->source),
                                    .host = &host,
                                    .root = root,
                            },
                            t->target.partition_type_set ? &t->target.partition_type : NULL) < 0)
                return 0;

        if (target_local)
                (void) resource_load_instances(
                                &t->target,
                                /* verify= */ false,
                                /* certificates= */ NULL,
                                /* n_certificates= */ 0,
                                &web_cache,
                                &(const XAttrMatchFilter) {
                                        .mask = resource_xattr_match_mask(&t->target),
                                        .host = &host,
                                        .root = root,
                                },
                                /* match_partition_type= */ NULL);

        /* The target path must be resolved for the check, as it is for any other target than a partition */
        if (RESOURCE_IS_FILESYSTEM(t->target.type) && !target_local)
                return 0;

        FOREACH_ARRAY(i, t->source.instances, t->source.n_instances) {
                InstanceMetadata f; /* Borrows the version of the instance */

                r = transfer_compute_temporary_paths(t, *i, &f);
                if (r >= 0 && RESOURCE_IS_FILESYSTEM(t->target.type)) {
                        check_target_path(t, t->final_path);
                        check_target_path(t, t->temporary_partial_path);
                        check_target_path(t, t->temporary_pending_path);
                }

                t->final_path = mfree(t->final_path);
                t->temporary_partial_path = mfree(t->temporary_partial_path);
                t->temporary_pending_path = mfree(t->temporary_pending_path);
                t->final_partition_label = mfree(t->final_partition_label);
        }

        return 0;
}
