/* Compiled segment router, TLS `RouteContext`, and `ServerResponse` for `flick/native`. */
#include "flick_http_internal.h"

#ifndef __wasm__
#include <stdlib.h>
#include <string.h>

typedef struct http_seg {
    uint8_t is_param;
    uint8_t is_wild;
    uint16_t len;
    char *text;
    flick_utf16_t *key_utf16;
} http_seg_t;

struct flick_http_route {
    flick_header_t header;
    int32_t method;
    uint32_t n_segs;
    http_seg_t segs[HTTP_MAX_SEGS];
    flick_http_handler_fn fn;
    void *cl;
};

/* Compatible with Perceus closure layout: `{ flick_header_t, i32 tag, ptr entry_fn, ... }`. */
typedef struct flick_http_router {
    flick_header_t header;
    int32_t tag;
    void *entry_fn;
    uint32_t n_routes;
    flick_http_route_t **routes;
} flick_http_router_t;

typedef struct tls_param {
    const char *name;
    uint32_t name_len;
    flick_utf16_t *name_utf16;
    const char *val;
    uint32_t val_len;
} tls_param_t;

static __thread uint32_t g_tls_param_count = 0u;
static __thread tls_param_t g_tls_params[HTTP_MAX_PARAMS];

flick_utf16_t *flick_http_ascii_to_utf16(const char *s, uint32_t len) {
    uint16_t stack_buf[256];
    uint16_t *buf = len <= 256u ? stack_buf : (uint16_t *)malloc((size_t)len * sizeof(uint16_t));
    if (buf == NULL) { abort(); }
    for (uint32_t i = 0u; i < len; ++i) { buf[i] = (uint16_t)(unsigned char)s[i]; }
    flick_utf16_t *out = flick_utf16_from_units(buf, len);
    if (buf != stack_buf) { free(buf); }
    return out;
}

static void drop_http_response(flick_header_t *hdr) {
    flick_http_response_t *r = (flick_http_response_t *)hdr;
    if (r->heap_body != NULL) { free(r->heap_body); r->heap_body = NULL; }
}

static void set_resp_ct(flick_http_response_t *r, flick_utf16_t *ct, const char *fallback) {
    if (ct != NULL && ct->len > 0u) {
        uint32_t n = ct->len < 63u ? ct->len : 63u;
        for (uint32_t i = 0u; i < n; ++i) { r->content_type[i] = (char)(ct->units[i] & 0x7Fu); }
        r->content_type[n] = '\0';
        r->ct_len = n;
        flick_rc_release(&ct->header);
    } else {
        if (ct != NULL) { flick_rc_release(&ct->header); }
        size_t n = strlen(fallback);
        if (n > 63u) { n = 63u; }
        memcpy(r->content_type, fallback, n);
        r->content_type[n] = '\0';
        r->ct_len = (uint32_t)n;
    }
}

static size_t utf16_to_utf8_len(const uint16_t *u, uint32_t len) {
    size_t out = 0u;
    for (uint32_t i = 0u; i < len; ++i) {
        uint16_t c = u[i];
        if (c < 0x80u) { out += 1u; }
        else if (c < 0x800u) { out += 2u; }
        else if (c >= 0xD800u && c <= 0xDBFFu && i + 1u < len
                 && u[i + 1u] >= 0xDC00u && u[i + 1u] <= 0xDFFFu) { out += 4u; ++i; }
        else { out += 3u; }
    }
    return out;
}

static size_t utf16_to_utf8_encode(const uint16_t *u, uint32_t len, char *dst) {
    size_t o = 0u;
    for (uint32_t i = 0u; i < len; ++i) {
        uint16_t c = u[i];
        if (c < 0x80u) { dst[o++] = (char)c; }
        else if (c < 0x800u) {
            dst[o++] = (char)(0xC0u | (c >> 6));
            dst[o++] = (char)(0x80u | (c & 0x3Fu));
        } else if (c >= 0xD800u && c <= 0xDBFFu && i + 1u < len
                   && u[i + 1u] >= 0xDC00u && u[i + 1u] <= 0xDFFFu) {
            uint32_t cp = 0x10000u + (((uint32_t)(c - 0xD800u) << 10) | (uint32_t)(u[++i] - 0xDC00u));
            dst[o++] = (char)(0xF0u | (cp >> 18));
            dst[o++] = (char)(0x80u | ((cp >> 12) & 0x3Fu));
            dst[o++] = (char)(0x80u | ((cp >> 6) & 0x3Fu));
            dst[o++] = (char)(0x80u | (cp & 0x3Fu));
        } else {
            dst[o++] = (char)(0xE0u | (c >> 12));
            dst[o++] = (char)(0x80u | ((c >> 6) & 0x3Fu));
            dst[o++] = (char)(0x80u | (c & 0x3Fu));
        }
    }
    return o;
}

static flick_http_response_t *resp_from_u16(
    const uint16_t *units, uint32_t len, int32_t status, flick_utf16_t *ct, const char *def_ct
) {
    flick_http_response_t *r = (flick_http_response_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_http_response_t), (uint16_t)FLICK_TAG_FOREIGN, drop_http_response);
    if (r == NULL) { abort(); }
    r->status = status > 0 ? status : 200;
    r->heap_body = NULL;
    set_resp_ct(r, ct, def_ct);
    if (len <= (uint32_t)HTTP_INLINE_BODY) {
        uint32_t i = 0u;
        for (; i < len; ++i) {
            uint16_t c = units[i];
            if (c >= 0x80u) { break; }
            r->inline_body[i] = (char)c;
        }
        if (i == len) { r->body_len = len; return r; }
    }
    size_t u8len = utf16_to_utf8_len(units, len);
    char *dst = u8len <= (size_t)HTTP_INLINE_BODY ? r->inline_body : (char *)malloc(u8len + 1u);
    if (dst == NULL) { abort(); }
    if (dst != r->inline_body) { r->heap_body = dst; }
    r->body_len = (uint32_t)utf16_to_utf8_encode(units, len, dst);
    return r;
}

flick_http_response_t *flick_http_response_from_jbuf(
    flick_json_buf_t *jbuf, int32_t status, flick_utf16_t *content_type
) {
    flick_http_response_t *r = resp_from_u16(
        jbuf != NULL ? jbuf->data : NULL, jbuf != NULL ? jbuf->len : 0u,
        status, content_type, "application/json");
    if (jbuf != NULL) { flick_jbuf_dispose(jbuf); }
    return r;
}

flick_http_response_t *flick_http_response_text(
    flick_utf16_t *body, int32_t status, flick_utf16_t *content_type
) {
    flick_http_response_t *r = resp_from_u16(
        body != NULL ? body->units : NULL, body != NULL ? body->len : 0u,
        status, content_type, "text/plain; charset=utf-8");
    if (body != NULL) { flick_rc_release(&body->header); }
    return r;
}

flick_http_response_t *flick_http_response_empty(int32_t status) {
    flick_http_response_t *r = (flick_http_response_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_http_response_t), (uint16_t)FLICK_TAG_FOREIGN, drop_http_response);
    if (r == NULL) { abort(); }
    r->status = status > 0 ? status : 204;
    r->body_len = 0u; r->ct_len = 0u; r->heap_body = NULL; r->content_type[0] = '\0';
    return r;
}

flick_http_response_t *flick_http_response_json_doc(
    flick_json_doc_t *doc, int32_t status, flick_utf16_t *content_type
) {
    flick_utf16_t *s = flick_json_stringify(doc);
    if (doc != NULL) { flick_rc_release(&doc->header); }
    flick_http_response_t *r = resp_from_u16(
        s != NULL ? s->units : NULL, s != NULL ? s->len : 0u,
        status, content_type, "application/json");
    if (s != NULL) { flick_rc_release(&s->header); }
    return r;
}

int32_t flick_http_response_status(const flick_http_response_t *resp) {
    return resp != NULL ? resp->status : 500;
}

static void drop_http_route(flick_header_t *hdr) {
    flick_http_route_t *rt = (flick_http_route_t *)hdr;
    for (uint32_t i = 0u; i < rt->n_segs; ++i) {
        free(rt->segs[i].text);
        if (rt->segs[i].key_utf16 != NULL) { flick_rc_release(&rt->segs[i].key_utf16->header); }
    }
    if (rt->cl != NULL) { flick_rc_release((flick_header_t *)rt->cl); }
}

flick_http_route_t *flick_http_route_new(
    int32_t method_tag, flick_utf16_t *pattern, flick_http_handler_fn handler_fn, void *handler_cl
) {
    flick_http_route_t *rt = (flick_http_route_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_http_route_t), (uint16_t)FLICK_TAG_FOREIGN, drop_http_route);
    if (rt == NULL) { abort(); }
    rt->method = method_tag; rt->n_segs = 0u; rt->fn = handler_fn; rt->cl = handler_cl;
    if (pattern != NULL) {
        uint32_t len = pattern->len, i = 0u;
        while (i < len && rt->n_segs < (uint32_t)HTTP_MAX_SEGS) {
            while (i < len && pattern->units[i] == (uint16_t)'/') { ++i; }
            if (i >= len) { break; }
            uint32_t start = i;
            while (i < len && pattern->units[i] != (uint16_t)'/') { ++i; }
            uint32_t slen = i - start;
            http_seg_t *seg = &rt->segs[rt->n_segs++];
            seg->is_param = 0u; seg->is_wild = 0u; seg->key_utf16 = NULL;
            if (slen > 1u && pattern->units[start] == (uint16_t)':') {
                seg->is_param = 1u;
                start += 1u; slen -= 1u;
                seg->key_utf16 = flick_utf16_from_units(pattern->units + start, slen);
            } else if (slen == 1u && pattern->units[start] == (uint16_t)'*') {
                seg->is_wild = 1u;
            }
            seg->len = (uint16_t)slen;
            seg->text = (char *)malloc((size_t)slen + 1u);
            if (seg->text == NULL) { abort(); }
            for (uint32_t k = 0u; k < slen; ++k) { seg->text[k] = (char)(pattern->units[start + k] & 0x7Fu); }
            seg->text[slen] = '\0';
        }
        flick_rc_release(&pattern->header);
    }
    return rt;
}

static bool match_route_path(const flick_http_route_t *rt, const char *path, uint32_t path_len) {
    uint32_t p = 0u, s = 0u, np = 0u;
    while (p < path_len && path[p] == '/') { ++p; }
    while (s < rt->n_segs) {
        const http_seg_t *seg = &rt->segs[s];
        if (seg->is_wild) { return true; }
        if (p >= path_len) { return false; }
        uint32_t start = p;
        while (p < path_len && path[p] != '/') { ++p; }
        uint32_t slen = p - start;
        if (seg->is_param) {
            if (slen == 0u || np >= (uint32_t)HTTP_MAX_PARAMS) { return false; }
            g_tls_params[np].name = seg->text;
            g_tls_params[np].name_len = seg->len;
            g_tls_params[np].name_utf16 = seg->key_utf16;
            g_tls_params[np].val = path + start;
            g_tls_params[np].val_len = slen;
            ++np;
        } else {
            if (slen != (uint32_t)seg->len || memcmp(path + start, seg->text, slen) != 0) { return false; }
        }
        while (p < path_len && path[p] == '/') { ++p; }
        ++s;
    }
    if (p < path_len) { return false; }
    g_tls_param_count = np;
    return true;
}

static flick_http_response_t *flick_http_router_dispatch(void *cl_raw, flick_http_request_t *req) {
    flick_http_router_t *rtr = (flick_http_router_t *)cl_raw;
    for (uint32_t i = 0u; i < rtr->n_routes; ++i) {
        flick_http_route_t *rt = rtr->routes[i];
        if (rt == NULL) { continue; }
        if (rt->method >= 0 && rt->method != req->method) { continue; }
        g_tls_param_count = 0u;
        if (match_route_path(rt, req->path, req->path_len)) {
            flick_http_response_t *resp = rt->fn(rt->cl, req);
            g_tls_param_count = 0u;
            return resp;
        }
    }
    g_tls_param_count = 0u;
    flick_http_response_t *nf = flick_http_response_empty(404);
    memcpy(nf->inline_body, "Not Found", 9u);
    nf->body_len = 9u;
    memcpy(nf->content_type, "text/plain", 11u);
    nf->ct_len = 10u;
    return nf;
}

static void drop_http_router(flick_header_t *hdr) {
    flick_http_router_t *rtr = (flick_http_router_t *)hdr;
    if (rtr->routes != NULL) {
        for (uint32_t i = 0u; i < rtr->n_routes; ++i) {
            if (rtr->routes[i] != NULL) { flick_rc_release(&rtr->routes[i]->header); }
        }
        free(rtr->routes);
        rtr->routes = NULL;
    }
}

void *flick_http_router_new(flick_array_t *routes_arr) {
    flick_http_router_t *rtr = (flick_http_router_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_http_router_t), (uint16_t)FLICK_TAG_CLOSURE, drop_http_router);
    if (rtr == NULL) { abort(); }
    rtr->tag = 0;
    rtr->entry_fn = (void *)(uintptr_t)flick_http_router_dispatch;
    uint32_t n = routes_arr != NULL ? routes_arr->len : 0u;
    rtr->n_routes = n;
    rtr->routes = n > 0u ? (flick_http_route_t **)malloc((size_t)n * sizeof(flick_http_route_t *)) : NULL;
    if (n > 0u && rtr->routes == NULL) { abort(); }
    flick_header_t *const *src = routes_arr != NULL ? (flick_header_t *const *)routes_arr->data : NULL;
    for (uint32_t i = 0u; i < n; ++i) {
        flick_http_route_t *rt = (flick_http_route_t *)src[i];
        if (rt != NULL) { (void)flick_rc_retain(&rt->header); }
        rtr->routes[i] = rt;
    }
    if (routes_arr != NULL) { flick_rc_release(&routes_arr->header); }
    return rtr;
}

flick_utf16_t *flick_http_route_param_utf16(const flick_utf16_t *name) {
    if (name == NULL) { return NULL; }
    uint32_t nlen = name->len;
    for (uint32_t i = 0u; i < g_tls_param_count; ++i) {
        if (g_tls_params[i].name_len != nlen) { continue; }
        bool eq = true;
        for (uint32_t k = 0u; k < nlen; ++k) {
            if (name->units[k] != (uint16_t)(unsigned char)g_tls_params[i].name[k]) { eq = false; break; }
        }
        if (eq) { return flick_http_ascii_to_utf16(g_tls_params[i].val, g_tls_params[i].val_len); }
    }
    return NULL;
}

int32_t flick_http_route_params_count(void) { return (int32_t)g_tls_param_count; }

flick_utf16_t *flick_http_route_param_key_at(int32_t idx) {
    if (idx < 0 || (uint32_t)idx >= g_tls_param_count) { return flick_utf16_from_units(NULL, 0u); }
    if (g_tls_params[idx].name_utf16 != NULL) {
        (void)flick_rc_retain(&g_tls_params[idx].name_utf16->header);
        return g_tls_params[idx].name_utf16;
    }
    return flick_http_ascii_to_utf16(g_tls_params[idx].name, g_tls_params[idx].name_len);
}

flick_utf16_t *flick_http_route_param_val_at(int32_t idx) {
    if (idx < 0 || (uint32_t)idx >= g_tls_param_count) { return flick_utf16_from_units(NULL, 0u); }
    return flick_http_ascii_to_utf16(g_tls_params[idx].val, g_tls_params[idx].val_len);
}
#endif
