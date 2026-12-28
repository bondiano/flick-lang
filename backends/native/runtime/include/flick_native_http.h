/* Native POSIX multi-worker SO_REUSEPORT epoll HTTP/1.1 server & router for `flick/native`. */
#ifndef FLICK_NATIVE_HTTP_H
#define FLICK_NATIVE_HTTP_H

#include "flick_native.h"
#include "flick_native_json.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct flick_http_request flick_http_request_t;
typedef struct flick_http_response flick_http_response_t;
typedef struct flick_http_route flick_http_route_t;
typedef struct flick_http_server flick_http_server_t;

/* Handler trampoline ABI: takes `(closure_ptr, request_ptr) -> response_ptr`. */
typedef flick_http_response_t *(*flick_http_handler_fn)(void *closure_ptr, flick_http_request_t *req);

/* Route & router construction (`Http.Router`). */
/* `method_tag < 0` matches any method; otherwise 0=GET..8=QUERY. Consumes `pattern` & `handler_cl`. */
flick_http_route_t *flick_http_route_new(
    int32_t method_tag,
    flick_utf16_t *pattern,
    flick_http_handler_fn handler_fn,
    void *handler_cl
);
/* Consumes `routes_arr` (`List Route`). Returns a Perceus closure `(ServerRequest -> ServerResponse)`. */
void *flick_http_router_new(flick_array_t *routes_arr);

/* Thread-local matched route parameters (`Http.Router.RouteContext`). */
/* Borrows `name`; returns newly allocated `flick_utf16_t *` or `NULL` if absent. */
flick_utf16_t *flick_http_route_param_utf16(const flick_utf16_t *name);
int32_t flick_http_route_params_count(void);
flick_utf16_t *flick_http_route_param_key_at(int32_t idx);
flick_utf16_t *flick_http_route_param_val_at(int32_t idx);

/* Server lifecycle (`Http.Server`). */
/* Consumes `host` and `handler_cl`; registers graceful shutdown on `scope_ptr`.
 * Returns `NULL` on bind/listen failure (caller throws `ServeError`). */
flick_http_server_t *flick_http_serve(
    flick_utf16_t *host,
    double port,
    flick_http_handler_fn handler_fn,
    void *handler_cl,
    void *scope_ptr
);
/* Returns retained `flick_utf16_t *` host string. */
flick_utf16_t *flick_http_server_host(const flick_http_server_t *srv);
double flick_http_server_port(const flick_http_server_t *srv);

/* Server responses (`Http.ServerResponse`). */
/* Consumes `jbuf` (disposes any heap buffer) and `content_type` (nullable). */
flick_http_response_t *flick_http_response_from_jbuf(
    flick_json_buf_t *jbuf,
    int32_t status,
    flick_utf16_t *content_type
);
flick_http_response_t *flick_http_response_text(
    flick_utf16_t *body,
    int32_t status,
    flick_utf16_t *content_type
);
flick_http_response_t *flick_http_response_empty(int32_t status);
flick_http_response_t *flick_http_response_json_doc(
    flick_json_doc_t *doc,
    int32_t status,
    flick_utf16_t *content_type
);
int32_t flick_http_response_status(const flick_http_response_t *resp);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_HTTP_H */
