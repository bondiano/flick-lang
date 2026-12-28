/* Internal shared definitions between `host_http.c` and `host_http_router.c`. */
#ifndef FLICK_HTTP_INTERNAL_H
#define FLICK_HTTP_INTERNAL_H

#include "flick_native_http.h"

enum {
    HTTP_MAX_WORKERS = 8,
    HTTP_MAX_SEGS = 24,
    HTTP_MAX_PARAMS = 16,
    HTTP_RBUF_CAP = 8192,
    HTTP_WBUF_CAP = 65536,
    HTTP_INLINE_BODY = 512,
    HTTP_MAX_EVENTS = 128
};

struct flick_http_request {
    flick_header_t header;
    int32_t method;
    const char *path;
    uint32_t path_len;
    const char *query;
    uint32_t query_len;
    const char *body;
    uint32_t body_len;
};

struct flick_http_response {
    flick_header_t header;
    int32_t status;
    uint32_t body_len;
    uint32_t ct_len;
    char *heap_body;
    char content_type[64];
    char inline_body[HTTP_INLINE_BODY];
};

flick_utf16_t *flick_http_ascii_to_utf16(const char *s, uint32_t len);

#endif /* FLICK_HTTP_INTERNAL_H */
