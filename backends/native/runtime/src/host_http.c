/* Native POSIX multi-worker SO_REUSEPORT + epoll HTTP/1.1 server for `flick/native`. */
#define _POSIX_C_SOURCE 200809L
#define _GNU_SOURCE
#include "flick_http_internal.h"
#include "flick_native_par.h"

#ifndef __wasm__
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/epoll.h>
#endif

typedef struct http_worker {
    struct flick_http_server *srv;
    int listen_fd;
    int wake_pipe[2];
    pthread_t tid;
    int started;
} http_worker_t;

struct flick_http_server {
    flick_header_t header;
    flick_utf16_t *host_utf16;
    struct in_addr bind_addr;
    int32_t port;
    int32_t stop;
    int32_t num_workers;
    flick_http_handler_fn handler_fn;
    void *handler_cl;
    http_worker_t workers[HTTP_MAX_WORKERS];
};

typedef struct http_conn {
    int fd;
    size_t rlen;
    struct http_conn *prev;
    struct http_conn *next;
    char rbuf[HTTP_RBUF_CAP];
} http_conn_t;

static int32_t parse_method_tag(const char *m, size_t len) {
    if (len == 3u && memcmp(m, "GET", 3u) == 0) { return 0; }
    if (len == 4u && memcmp(m, "POST", 4u) == 0) { return 1; }
    if (len == 3u && memcmp(m, "PUT", 3u) == 0) { return 2; }
    if (len == 6u && memcmp(m, "DELETE", 6u) == 0) { return 3; }
    if (len == 5u && memcmp(m, "PATCH", 5u) == 0) { return 4; }
    if (len == 4u && memcmp(m, "HEAD", 4u) == 0) { return 5; }
    if (len == 7u && memcmp(m, "OPTIONS", 7u) == 0) { return 6; }
    if (len == 5u && memcmp(m, "TRACE", 5u) == 0) { return 7; }
    if (len == 5u && memcmp(m, "QUERY", 5u) == 0) { return 8; }
    return -1;
}

static size_t fmt_u32(char *dst, uint32_t v) {
    char tmp[12];
    size_t n = 0u;
    do {
        tmp[n++] = (char)('0' + (v % 10u));
        v /= 10u;
    } while (v != 0u);
    for (size_t i = 0u; i < n; ++i) { dst[i] = tmp[n - 1u - i]; }
    return n;
}

static size_t format_response_headers(char *dst, const flick_http_response_t *resp) {
    size_t o = 0u;
    if (resp->status == 200) {
        memcpy(dst, "HTTP/1.1 200 OK\r\nContent-Type: ", 31u);
        o = 31u;
    } else {
        const char *st = "HTTP/1.1 500 Internal Server Error\r\nContent-Type: ";
        switch (resp->status) {
            case 201: st = "HTTP/1.1 201 Created\r\nContent-Type: "; break;
            case 204: st = "HTTP/1.1 204 No Content\r\nContent-Type: "; break;
            case 302: st = "HTTP/1.1 302 Found\r\nContent-Type: "; break;
            case 400: st = "HTTP/1.1 400 Bad Request\r\nContent-Type: "; break;
            case 404: st = "HTTP/1.1 404 Not Found\r\nContent-Type: "; break;
            default: break;
        }
        size_t slen = strlen(st);
        memcpy(dst, st, slen);
        o = slen;
    }
    if (resp->ct_len > 0u) {
        memcpy(dst + o, resp->content_type, resp->ct_len);
        o += resp->ct_len;
    } else {
        memcpy(dst + o, "application/octet-stream", 24u);
        o += 24u;
    }
    memcpy(dst + o, "\r\nContent-Length: ", 18u);
    o += 18u;
    o += fmt_u32(dst + o, resp->body_len);
    memcpy(dst + o, "\r\nConnection: keep-alive\r\n\r\n", 28u);
    o += 28u;
    return o;
}

typedef struct http_call_ctx {
    flick_http_handler_fn fn;
    void *cl;
    flick_http_request_t *req;
    flick_http_response_t *resp;
} http_call_ctx_t;

static void http_call_tramp(void *raw) {
    http_call_ctx_t *c = (http_call_ctx_t *)raw;
    c->resp = c->fn(c->cl, c->req);
}

static int send_all_nonblock(int fd, const char *buf, size_t len) {
    size_t sent = 0u;
    while (sent < len) {
        ssize_t n = send(fd, buf + sent, len - sent, MSG_NOSIGNAL);
        if (n > 0) { sent += (size_t)n; continue; }
        if (n < 0 && errno == EINTR) { continue; }
        if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
            struct pollfd pfd = { fd, POLLOUT, 0 };
            if (poll(&pfd, 1, 5000) <= 0) { return -1; }
            continue;
        }
        return -1;
    }
    return 0;
}

static int handle_conn_readable(flick_http_server_t *srv, http_conn_t *c, char *wbuf) {
    for (;;) {
        if (c->rlen >= (size_t)HTTP_RBUF_CAP - 1u) { return -1; }
        ssize_t n = recv(c->fd, c->rbuf + c->rlen, (size_t)HTTP_RBUF_CAP - 1u - c->rlen, 0);
        if (n > 0) {
            c->rlen += (size_t)n;
            c->rbuf[c->rlen] = '\0';
        } else if (n == 0) {
            return -1;
        } else {
            if (errno == EINTR) { continue; }
            if (errno == EAGAIN || errno == EWOULDBLOCK) { break; }
            return -1;
        }

        size_t pos = 0u;
        while (pos < c->rlen) {
            const char *base = c->rbuf + pos;
            size_t rem = c->rlen - pos;
            const char *hdr_end = NULL;
            for (size_t i = 0u; i + 3u < rem; ++i) {
                if (base[i] == '\r' && base[i + 1u] == '\n'
                    && base[i + 2u] == '\r' && base[i + 3u] == '\n') {
                    hdr_end = base + i + 4u;
                    break;
                }
            }
            if (hdr_end == NULL) { break; }
            const char *sp1 = (const char *)memchr(base, ' ', (size_t)(hdr_end - base));
            if (sp1 == NULL) { return -1; }
            const char *sp2 = (const char *)memchr(sp1 + 1, ' ', (size_t)(hdr_end - (sp1 + 1)));
            if (sp2 == NULL) { return -1; }
            const char *url = sp1 + 1;
            size_t url_len = (size_t)(sp2 - url);
            const char *qm = (const char *)memchr(url, '?', url_len);
            size_t path_len = qm != NULL ? (size_t)(qm - url) : url_len;
            const char *query = qm != NULL ? qm + 1 : "";
            size_t query_len = qm != NULL ? url_len - path_len - 1u : 0u;

            flick_http_request_t req;
            req.header.rc = 1u;
            req.header.tag = (uint16_t)FLICK_TAG_FOREIGN;
            req.header.flags = (uint16_t)FLICK_FLAG_STATIC;
            req.header.size = (uint32_t)sizeof(flick_http_request_t);
            req.header.arena_gen = 0u;
            req.header.drop = NULL;
            req.method = parse_method_tag(base, (size_t)(sp1 - base));
            req.path = url; req.path_len = (uint32_t)path_len;
            req.query = query; req.query_len = (uint32_t)query_len;
            req.body = hdr_end; req.body_len = 0u;

            http_call_ctx_t hctx = { srv->handler_fn, srv->handler_cl, &req, NULL };
            uint64_t eb = 0u; uint32_t ep = 0u;
            flick_http_response_t *resp = NULL;
            if (flick_err_try_call(http_call_tramp, &hctx, &eb, &ep) != 0) {
                if (ep != 0u && eb != 0u) { flick_rc_release((flick_header_t *)(uintptr_t)eb); }
                resp = flick_http_response_empty(500);
            } else {
                resp = hctx.resp != NULL ? hctx.resp : flick_http_response_empty(500);
            }

            const char *bptr = resp->heap_body != NULL ? resp->heap_body : resp->inline_body;
            size_t hlen = format_response_headers(wbuf, resp);
            int send_rc = 0;
            if (hlen + (size_t)resp->body_len <= (size_t)HTTP_WBUF_CAP) {
                if (resp->body_len > 0u) { memcpy(wbuf + hlen, bptr, resp->body_len); }
                send_rc = send_all_nonblock(c->fd, wbuf, hlen + (size_t)resp->body_len);
            } else {
                send_rc = send_all_nonblock(c->fd, wbuf, hlen);
                if (send_rc == 0 && resp->body_len > 0u) {
                    send_rc = send_all_nonblock(c->fd, bptr, resp->body_len);
                }
            }
            flick_rc_release(&resp->header);
            if (send_rc != 0) { return -1; }
            pos = (size_t)(hdr_end - c->rbuf);
        }
        if (pos > 0u) {
            size_t left = c->rlen - pos;
            if (left > 0u) { memmove(c->rbuf, c->rbuf + pos, left); }
            c->rlen = left;
        }
    }
    return 0;
}

static int bind_reuseport_socket(struct in_addr addr, int32_t port, int32_t *actual_port_out) {
    int fd = socket(AF_INET, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
    if (fd < 0) { return -1; }
    int one = 1;
    (void)setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
#ifdef SO_REUSEPORT
    (void)setsockopt(fd, SOL_SOCKET, SO_REUSEPORT, &one, sizeof(one));
#endif
    struct sockaddr_in sa;
    memset(&sa, 0, sizeof(sa));
    sa.sin_family = AF_INET;
    sa.sin_addr = addr;
    sa.sin_port = htons((uint16_t)port);
    if (bind(fd, (struct sockaddr *)&sa, sizeof(sa)) != 0) { close(fd); return -1; }
    if (listen(fd, 4096) != 0) { close(fd); return -1; }
    if (actual_port_out != NULL) {
        socklen_t sl = sizeof(sa);
        if (getsockname(fd, (struct sockaddr *)&sa, &sl) == 0) {
            *actual_port_out = (int32_t)ntohs(sa.sin_port);
        }
    }
    return fd;
}

static void conn_list_add(http_conn_t **head, http_conn_t *c) {
    c->prev = NULL;
    c->next = *head;
    if (*head != NULL) { (*head)->prev = c; }
    *head = c;
}

static void conn_list_remove(http_conn_t **head, http_conn_t *c) {
    if (c->prev != NULL) { c->prev->next = c->next; } else { *head = c->next; }
    if (c->next != NULL) { c->next->prev = c->prev; }
    c->prev = NULL;
    c->next = NULL;
}

static void *http_worker_main(void *raw) {
    http_worker_t *w = (http_worker_t *)raw;
    flick_http_server_t *srv = w->srv;
    char *wbuf = (char *)malloc((size_t)HTTP_WBUF_CAP);
    if (wbuf == NULL) { abort(); }

#ifdef __linux__
    int ep = epoll_create1(EPOLL_CLOEXEC);
    if (ep < 0) { free(wbuf); return NULL; }
    struct epoll_event ev;
    memset(&ev, 0, sizeof(ev));
    ev.events = EPOLLIN;
    ev.data.ptr = NULL;
    (void)epoll_ctl(ep, EPOLL_CTL_ADD, w->listen_fd, &ev);
    ev.data.ptr = (void *)(uintptr_t)1;
    (void)epoll_ctl(ep, EPOLL_CTL_ADD, w->wake_pipe[0], &ev);

    http_conn_t *conns = NULL;
    struct epoll_event events[HTTP_MAX_EVENTS];
    while (__atomic_load_n(&srv->stop, __ATOMIC_ACQUIRE) == 0) {
        int n = epoll_wait(ep, events, HTTP_MAX_EVENTS, 100);
        if (n < 0) {
            if (errno == EINTR) { continue; }
            break;
        }
        for (int i = 0; i < n; ++i) {
            void *tag = events[i].data.ptr;
            if (tag == (void *)(uintptr_t)1) { goto shutdown_worker; }
            if (tag == NULL) {
                for (;;) {
                    int cfd = accept4(w->listen_fd, NULL, NULL, SOCK_NONBLOCK | SOCK_CLOEXEC);
                    if (cfd < 0) { break; }
                    int one = 1;
                    (void)setsockopt(cfd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
                    http_conn_t *c = (http_conn_t *)malloc(sizeof(http_conn_t));
                    if (c == NULL) { close(cfd); continue; }
                    c->fd = cfd; c->rlen = 0u;
                    struct epoll_event cev;
                    cev.events = EPOLLIN | EPOLLRDHUP;
                    cev.data.ptr = c;
                    if (epoll_ctl(ep, EPOLL_CTL_ADD, cfd, &cev) != 0) { close(cfd); free(c); }
                    else { conn_list_add(&conns, c); }
                }
            } else {
                http_conn_t *c = (http_conn_t *)tag;
                if ((events[i].events & (EPOLLERR | EPOLLHUP)) != 0u
                    || handle_conn_readable(srv, c, wbuf) != 0) {
                    (void)epoll_ctl(ep, EPOLL_CTL_DEL, c->fd, NULL);
                    conn_list_remove(&conns, c);
                    close(c->fd);
                    free(c);
                }
            }
        }
    }
shutdown_worker:
    for (http_conn_t *c = conns; c != NULL; ) {
        http_conn_t *next = c->next;
        close(c->fd);
        free(c);
        c = next;
    }
    close(ep);
#endif
    flick_rc_pool_drain();
    free(wbuf);
    return NULL;
}

static void http_server_stop_workers(flick_http_server_t *srv) {
    if (srv == NULL) { return; }
    if (__atomic_exchange_n(&srv->stop, 1, __ATOMIC_SEQ_CST) != 0) { return; }
    for (int i = 0; i < srv->num_workers; ++i) {
        if (srv->workers[i].wake_pipe[1] >= 0) {
            char b = 1;
            ssize_t ignored = write(srv->workers[i].wake_pipe[1], &b, 1u);
            (void)ignored;
        }
    }
    for (int i = 0; i < srv->num_workers; ++i) {
        if (srv->workers[i].started) {
            (void)pthread_join(srv->workers[i].tid, NULL);
            srv->workers[i].started = 0;
        }
        if (srv->workers[i].listen_fd >= 0) { close(srv->workers[i].listen_fd); srv->workers[i].listen_fd = -1; }
        if (srv->workers[i].wake_pipe[0] >= 0) { close(srv->workers[i].wake_pipe[0]); srv->workers[i].wake_pipe[0] = -1; }
        if (srv->workers[i].wake_pipe[1] >= 0) { close(srv->workers[i].wake_pipe[1]); srv->workers[i].wake_pipe[1] = -1; }
    }
}

static void http_server_scope_close(void *cl_ptr, void *exit_ptr) {
    (void)exit_ptr;
    http_server_stop_workers((flick_http_server_t *)cl_ptr);
}

static void drop_http_server(flick_header_t *hdr) {
    flick_http_server_t *srv = (flick_http_server_t *)hdr;
    http_server_stop_workers(srv);
    if (srv->host_utf16 != NULL) { flick_rc_release(&srv->host_utf16->header); srv->host_utf16 = NULL; }
    if (srv->handler_cl != NULL) { flick_rc_release((flick_header_t *)srv->handler_cl); srv->handler_cl = NULL; }
}

flick_http_server_t *flick_http_serve(
    flick_utf16_t *host, double port_f, flick_http_handler_fn handler_fn, void *handler_cl, void *scope_ptr
) {
    (void)signal(SIGPIPE, SIG_IGN);
    flick_rc_enable_mt();

    char host_buf[128];
    uint32_t hlen = host != NULL ? host->len : 0u;
    if (hlen > 127u) { hlen = 127u; }
    for (uint32_t i = 0u; i < hlen; ++i) { host_buf[i] = (char)(host->units[i] & 0x7Fu); }
    host_buf[hlen] = '\0';
    struct in_addr addr;
    if (hlen == 0u || strcmp(host_buf, "0.0.0.0") == 0) { addr.s_addr = htonl(INADDR_ANY); }
    else if (strcmp(host_buf, "localhost") == 0) { addr.s_addr = htonl(INADDR_LOOPBACK); }
    else if (inet_pton(AF_INET, host_buf, &addr) != 1) { addr.s_addr = htonl(INADDR_LOOPBACK); }

    int32_t actual_port = (int32_t)port_f;
    int fd0 = bind_reuseport_socket(addr, actual_port, &actual_port);
    if (fd0 < 0) {
        if (host != NULL) { flick_rc_release(&host->header); }
        if (handler_cl != NULL) { flick_rc_release((flick_header_t *)handler_cl); }
        return NULL;
    }

    flick_http_server_t *srv = (flick_http_server_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_http_server_t), (uint16_t)FLICK_TAG_FOREIGN, drop_http_server);
    if (srv == NULL) { close(fd0); abort(); }
    srv->host_utf16 = host != NULL ? host : flick_http_ascii_to_utf16("127.0.0.1", 9u);
    srv->bind_addr = addr;
    srv->port = actual_port;
    srv->stop = 0;
    srv->handler_fn = handler_fn;
    srv->handler_cl = handler_cl;

    long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
    int nw = ncpu > 1 ? (int)ncpu : 1;
    if (nw > HTTP_MAX_WORKERS) { nw = HTTP_MAX_WORKERS; }
    srv->num_workers = nw;
    for (int i = 0; i < nw; ++i) {
        srv->workers[i].srv = srv;
        srv->workers[i].listen_fd = (i == 0) ? fd0 : bind_reuseport_socket(addr, actual_port, NULL);
        srv->workers[i].wake_pipe[0] = -1;
        srv->workers[i].wake_pipe[1] = -1;
        srv->workers[i].started = 0;
        if (srv->workers[i].listen_fd < 0) {
            srv->num_workers = i;
            break;
        }
        if (pipe(srv->workers[i].wake_pipe) != 0) {
            close(srv->workers[i].listen_fd);
            srv->workers[i].listen_fd = -1;
            srv->num_workers = i;
            break;
        }
        pthread_attr_t pattr;
        pthread_attr_init(&pattr);
        (void)pthread_attr_setstacksize(&pattr, (size_t)(256u * 1024u));
        if (pthread_create(&srv->workers[i].tid, &pattr, http_worker_main, &srv->workers[i]) == 0) {
            srv->workers[i].started = 1;
        }
        pthread_attr_destroy(&pattr);
    }

    (void)flick_rc_retain(&srv->header);
    flick_par_scope_add_close(scope_ptr, http_server_scope_close, srv);
    return srv;
}

flick_utf16_t *flick_http_server_host(const flick_http_server_t *srv) {
    if (srv == NULL || srv->host_utf16 == NULL) {
        return flick_http_ascii_to_utf16("127.0.0.1", 9u);
    }
    (void)flick_rc_retain(&srv->host_utf16->header);
    return srv->host_utf16;
}

double flick_http_server_port(const flick_http_server_t *srv) {
    return srv != NULL ? (double)srv->port : 0.0;
}
#endif
