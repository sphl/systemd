/* SPDX-License-Identifier: LGPL-2.1-or-later */

/* Fuzz target for tar_x(), with which systemd-importd unpacks the tar images and OCI layers it pulls, as
 * root and before they are verified.
 *
 * The tree is unpacked into a directory next to a canary directory and file. Nothing outside the tree may
 * be created, removed, changed or hardlinked. If device nodes are skipped or UIDs squashed, as for pulls
 * into a user namespace, the tree may hold no device nodes or no UIDs/GIDs above 64K. Only runs as root can
 * create either.
 *
 * Input: byte 0 holds the TarFlags, the rest is the tar or cpio archive. */

#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>

#include "alloc-util.h"
#include "fd-util.h"
#include "fuzz.h"
#include "memfd-util.h"
#include "nsresource.h"
#include "recurse-dir.h"
#include "rm-rf.h"
#include "tar-util.h"
#include "tests.h"
#include "time-util.h"
#include "tmpfile-util.h"

#define TAR_FLAGS_ALL (TAR_SELINUX|TAR_SQUASH_UIDS_ABOVE_64K|TAR_OCI_WHITEOUTS|TAR_SKIP_DEVICE_NODES)

typedef struct Outside {
        struct stat dir, outside, canary;
} Outside;

static void outside_stat(int dir_fd, Outside *ret) {
        ASSERT_OK_ERRNO(fstatat(dir_fd, "", &ret->dir, AT_EMPTY_PATH));
        ASSERT_OK_ERRNO(fstatat(dir_fd, "outside", &ret->outside, AT_SYMLINK_NOFOLLOW));
        ASSERT_OK_ERRNO(fstatat(dir_fd, "outside/canary", &ret->canary, AT_SYMLINK_NOFOLLOW));
}

static void assert_stat_unchanged(const struct stat *a, const struct stat *b) {
        ASSERT_EQ(a->st_ino, b->st_ino);
        ASSERT_EQ(a->st_mode, b->st_mode);
        ASSERT_EQ(a->st_uid, b->st_uid);
        ASSERT_EQ(a->st_gid, b->st_gid);
        ASSERT_EQ(a->st_nlink, b->st_nlink);
        ASSERT_EQ(a->st_size, b->st_size);
        ASSERT_EQ(timespec_load_nsec(&a->st_mtim), timespec_load_nsec(&b->st_mtim));
        ASSERT_EQ(timespec_load_nsec(&a->st_ctim), timespec_load_nsec(&b->st_ctim));
}

static void check_mode_owner(mode_t mode, uid_t uid, gid_t gid, TarFlags flags) {
        if (FLAGS_SET(flags, TAR_SKIP_DEVICE_NODES))
                ASSERT_FALSE(S_ISCHR(mode) || S_ISBLK(mode));

        if (FLAGS_SET(flags, TAR_SQUASH_UIDS_ABOVE_64K)) {
                ASSERT_LT(uid, NSRESOURCE_UIDS_64K);
                ASSERT_LT(gid, NSRESOURCE_UIDS_64K);
        }
}

static int check_inode(
                RecurseDirEvent event,
                const char *path,
                int dir_fd,
                int inode_fd,
                const struct dirent *de,
                const struct statx *sx,
                void *userdata) {

        if (IN_SET(event, RECURSE_DIR_ENTER, RECURSE_DIR_ENTRY) && sx)
                check_mode_owner(sx->stx_mode, sx->stx_uid, sx->stx_gid, PTR_TO_INT(userdata));

        return RECURSE_DIR_CONTINUE;
}

/* libarchive skips tar headers with a wrong checksum, which hardly any mutation leaves intact. Hence fix up
 * the checksum of every block that carries the ustar magic. */
static void fix_tar_checksums(uint8_t *buf, size_t size) {
        for (size_t o = 0; o + 512 <= size; o += 512) {
                uint8_t *h = buf + o;
                unsigned sum = 0;

                if (memcmp(h + 257, "ustar", 5) != 0)
                        continue;

                /* The checksum field counts as spaces */
                for (size_t i = 0; i < 512; i++)
                        sum += i >= 148 && i < 156 ? ' ' : h[i];

                /* Six octal digits, NUL, space. 512 * 255 needs no more than six digits. */
                for (size_t i = 154; i > 148; i--, sum >>= 3)
                        h[i - 1] = '0' + (sum & 7);
                h[154] = 0;
                h[155] = ' ';
        }
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
        _cleanup_(rm_rf_physical_and_freep) char *dir = NULL;
        _cleanup_free_ uint8_t *archive = NULL;
        _cleanup_close_ int dir_fd = -EBADF, tree_fd = -EBADF, canary_fd = -EBADF, input_fd = -EBADF;
        TarFlags flags;
        Outside before, after;
        struct stat st;

        if (outside_size_range(size, /* lower= */ 1, 64 * 1024))
                return 0;

        fuzz_setup_logging();

        flags = data[0] & TAR_FLAGS_ALL;

        ASSERT_OK(mkdtemp_malloc("/tmp/fuzz-tar-extract-XXXXXX", &dir));
        dir_fd = ASSERT_OK_ERRNO(open(dir, O_DIRECTORY|O_CLOEXEC));

        ASSERT_OK_ERRNO(mkdirat(dir_fd, "tree", 0755));
        ASSERT_OK_ERRNO(mkdirat(dir_fd, "outside", 0755));
        canary_fd = ASSERT_OK_ERRNO(openat(dir_fd, "outside/canary",
                                           O_WRONLY|O_CREAT|O_EXCL|O_CLOEXEC, 0644));
        ASSERT_OK_EQ_ERRNO(write(canary_fd, "canary", 6), 6);

        /* A fixed old mtime, so that a change shows even within the timestamp granularity */
        static const struct timespec ts[2] = { { .tv_nsec = UTIME_OMIT }, { .tv_sec = 1 } };
        ASSERT_OK_ERRNO(utimensat(dir_fd, "outside/canary", ts, AT_SYMLINK_NOFOLLOW));
        ASSERT_OK_ERRNO(utimensat(dir_fd, "outside", ts, AT_SYMLINK_NOFOLLOW));
        ASSERT_OK_ERRNO(utimensat(dir_fd, "", ts, AT_EMPTY_PATH));

        tree_fd = ASSERT_OK_ERRNO(openat(dir_fd, "tree", O_DIRECTORY|O_CLOEXEC));
        archive = ASSERT_NOT_NULL(memdup(data + 1, size - 1));
        fix_tar_checksums(archive, size - 1);
        input_fd = ASSERT_OK(memfd_new_and_seal("fuzz-tar-extract", archive, size - 1));

        outside_stat(dir_fd, &before);

        (void) tar_x(input_fd, tree_fd, flags);

        outside_stat(dir_fd, &after);
        assert_stat_unchanged(&before.dir, &after.dir);
        assert_stat_unchanged(&before.outside, &after.outside);
        assert_stat_unchanged(&before.canary, &after.canary);

        /* The walk fails on directories without access, which only unprivileged runs have */
        ASSERT_OK_ERRNO(fstat(tree_fd, &st));
        check_mode_owner(st.st_mode, st.st_uid, st.st_gid, flags);
        (void) recurse_dir_at(tree_fd, /* path= */ NULL, STATX_TYPE|STATX_UID|STATX_GID,
                              /* n_depth_max= */ 256, RECURSE_DIR_SAME_MOUNT,
                              check_inode, INT_TO_PTR(flags));

        return 0;
}
