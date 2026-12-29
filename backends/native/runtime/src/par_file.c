/*
 * Scoped POSIX file I/O (`File.node_open`, `node_read_handle`, `node_read_file`, `node_write_file`).
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_native_ext.h"
#include "flick_par_internal.h"

#ifndef __wasm__
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef struct flick_file_handle {
    flick_header_t header;
    int fd;
} flick_file_handle_t;

static void close_fd_handle(flick_file_handle_t *fh) {
    if (fh != NULL && fh->fd >= 0) {
        (void)close(fh->fd);
        fh->fd = -1;
    }
}

static void drop_file_handle(flick_header_t *hdr) {
    close_fd_handle((flick_file_handle_t *)hdr);
}

static void scope_close_file(void *cl_ptr, void *exit_ptr) {
    (void)exit_ptr;
    close_fd_handle((flick_file_handle_t *)cl_ptr);
}

static char *utf16_to_cstr(const flick_utf16_t *u) {
    if (u == NULL) {
        char *empty = (char *)malloc(1u);
        if (empty == NULL) abort();
        empty[0] = '\0';
        return empty;
    }
    flick_bytes_t *b = flick_bytes_encode_utf8(u);
    uint32_t len = b != NULL ? flick_bytes_len(b) : 0u;
    char *s = (char *)malloc((size_t)len + 1u);
    if (s == NULL) abort();
    if (len > 0u) memcpy(s, flick_bytes_data(b), (size_t)len);
    s[len] = '\0';
    if (b != NULL) flick_rc_release(&b->header);
    return s;
}

static void set_errno_msg(void **err_out, const char *op, const char *path) {
    if (err_out == NULL) return;
    int e = errno;
    const char *code = NULL;
    const char *desc = NULL;
    switch (e) {
        case ENOENT: code = "ENOENT"; desc = "no such file or directory"; break;
        case EACCES: code = "EACCES"; desc = "permission denied"; break;
        case EISDIR: code = "EISDIR"; desc = "illegal operation on a directory"; break;
        case ENOTDIR: code = "ENOTDIR"; desc = "not a directory"; break;
        case EEXIST: code = "EEXIST"; desc = "file already exists"; break;
        default: desc = strerror(e); break;
    }
    if (desc == NULL) desc = "I/O error";
    char buf[512];
    int n = (code != NULL && op != NULL && path != NULL)
        ? snprintf(buf, sizeof(buf), "%s: %s, %s '%s'", code, desc, op, path)
        : ((code != NULL && op != NULL)
            ? snprintf(buf, sizeof(buf), "%s: %s, %s", code, desc, op)
            : snprintf(buf, sizeof(buf), "%s", desc));
    if (n < 0) n = 0;
    if ((size_t)n >= sizeof(buf)) n = (int)(sizeof(buf) - 1u);
    flick_bytes_t *b = flick_bytes_new((const uint8_t *)buf, (uint32_t)n);
    *err_out = flick_bytes_decode_utf8(b);
    flick_rc_release(&b->header);
}

static void *read_all_fd(int fd, void **err_out, const char *path) {
    size_t cap = 4096u;
    size_t len = 0u;
    uint8_t *buf = (uint8_t *)malloc(cap);
    if (buf == NULL) abort();
    for (;;) {
        if (len + 4096u > cap) {
            cap *= 2u;
            uint8_t *next = (uint8_t *)realloc(buf, cap);
            if (next == NULL) { free(buf); abort(); }
            buf = next;
        }
        ssize_t got = read(fd, buf + len, cap - len);
        if (got < 0) {
            if (errno == EINTR) continue;
            set_errno_msg(err_out, "read", path);
            free(buf);
            return NULL;
        }
        if (got == 0) break;
        len += (size_t)got;
    }
    flick_bytes_t *bytes = flick_bytes_new(buf, (uint32_t)len);
    free(buf);
    flick_utf16_t *txt = flick_bytes_decode_utf8(bytes);
    flick_rc_release(&bytes->header);
    return txt;
}

void *flick_file_open(const void *path_utf16, void **err_out) {
    char *path = utf16_to_cstr((const flick_utf16_t *)path_utf16);
    int fd = open(path, O_RDONLY);
    if (fd < 0) {
        set_errno_msg(err_out, "open", path);
        free(path);
        return NULL;
    }
    free(path);
    flick_file_handle_t *fh = (flick_file_handle_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_file_handle_t), (uint16_t)FLICK_TAG_FOREIGN, drop_file_handle);
    if (fh == NULL) { (void)close(fd); abort(); }
    fh->fd = fd;
    (void)flick_rc_retain(&fh->header);
    flick_par_scope_add_close(NULL, scope_close_file, fh);
    return fh;
}

void *flick_file_read_handle(void *file_ptr, void **err_out) {
    flick_file_handle_t *fh = (flick_file_handle_t *)file_ptr;
    if (fh == NULL || fh->fd < 0) {
        if (err_out != NULL) *err_out = flick_utf16_from_ascii("file handle is closed", 21u);
        return NULL;
    }
    return read_all_fd(fh->fd, err_out, NULL);
}

void *flick_file_read(const void *path_utf16, void **err_out) {
    char *path = utf16_to_cstr((const flick_utf16_t *)path_utf16);
    int fd = open(path, O_RDONLY);
    if (fd < 0) {
        set_errno_msg(err_out, "open", path);
        free(path);
        return NULL;
    }
    void *txt = read_all_fd(fd, err_out, path);
    free(path);
    (void)close(fd);
    return txt;
}

int32_t flick_file_write(const void *path_utf16, const void *content_utf16, void **err_out) {
    char *path = utf16_to_cstr((const flick_utf16_t *)path_utf16);
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) {
        set_errno_msg(err_out, "open", path);
        free(path);
        return 0;
    }
    flick_bytes_t *bytes = flick_bytes_encode_utf8((const flick_utf16_t *)content_utf16);
    const uint8_t *data = bytes != NULL ? flick_bytes_data(bytes) : NULL;
    size_t left = bytes != NULL ? (size_t)flick_bytes_len(bytes) : 0u;
    size_t off = 0u;
    int32_t ok = 1;
    while (off < left) {
        ssize_t n = write(fd, data + off, left - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            set_errno_msg(err_out, "write", path);
            ok = 0;
            break;
        }
        off += (size_t)n;
    }
    free(path);
    if (bytes != NULL) flick_rc_release(&bytes->header);
    (void)close(fd);
    return ok;
}

#endif /* !__wasm__ */
