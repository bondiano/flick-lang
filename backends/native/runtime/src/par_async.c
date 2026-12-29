/* Non-blocking epoll + timerfd reactor & bounded blocking-FFI pool (`#2571`). */
#define _POSIX_C_SOURCE 200809L
#include "flick_native.h"
#include "flick_par_async.h"
#include "flick_par_pool.h"

#ifndef __wasm__
#include <errno.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/timerfd.h>
#endif

enum {
    WAIT_ST_ARMED = 0,
    WAIT_ST_FIRED = 1,
    WAIT_ST_CANCELLED = 2
};

void flick_async_fill_blocking_stats(flick_async_stats_t *out);
void flick_async_shutdown_blocking(void);

typedef struct timer_node {
    uint64_t token;
    uint64_t deadline_ns;
    int32_t state;
    flick_wake_cb cb;
    void *ctx;
} timer_node_t;

typedef struct fd_waiter {
    uint64_t token;
    int fd;
    uint32_t events;
    uint64_t deadline_ns;
    int32_t state;
    flick_wake_cb cb;
    void *ctx;
    struct fd_waiter *next;
} fd_waiter_t;

typedef struct async_reactor {
    pthread_mutex_t mu;
    int started, stop;
    int ep_fd, ev_fd, tm_fd;
    pthread_t tid;
    uint64_t next_gen;
    timer_node_t **heap;
    size_t heap_len, heap_cap;
    fd_waiter_t *fds;
    flick_async_stats_t stats;
} async_reactor_t;

static async_reactor_t g_rx = {
    .mu = PTHREAD_MUTEX_INITIALIZER,
    .ep_fd = -1, .ev_fd = -1, .tm_fd = -1,
    .next_gen = 1u
};

uint64_t flick_async_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

static void heap_swap(size_t a, size_t b) {
    timer_node_t *tmp = g_rx.heap[a];
    g_rx.heap[a] = g_rx.heap[b];
    g_rx.heap[b] = tmp;
}

static void heap_push_locked(timer_node_t *n) {
    if (g_rx.heap_len == g_rx.heap_cap) {
        size_t nc = g_rx.heap_cap == 0u ? 64u : g_rx.heap_cap * 2u;
        timer_node_t **nh = (timer_node_t **)realloc(g_rx.heap, nc * sizeof(timer_node_t *));
        if (nh == NULL) abort();
        g_rx.heap = nh;
        g_rx.heap_cap = nc;
    }
    size_t i = g_rx.heap_len++;
    g_rx.heap[i] = n;
    while (i > 0u) {
        size_t p = (i - 1u) / 2u;
        if (g_rx.heap[p]->deadline_ns <= g_rx.heap[i]->deadline_ns) break;
        heap_swap(p, i);
        i = p;
    }
}

static timer_node_t *heap_pop_locked(void) {
    if (g_rx.heap_len == 0u) return NULL;
    timer_node_t *top = g_rx.heap[0];
    g_rx.heap_len -= 1u;
    if (g_rx.heap_len > 0u) {
        g_rx.heap[0] = g_rx.heap[g_rx.heap_len];
        size_t i = 0u;
        for (;;) {
            size_t l = i * 2u + 1u, r = l + 1u, best = i;
            if (l < g_rx.heap_len && g_rx.heap[l]->deadline_ns < g_rx.heap[best]->deadline_ns) best = l;
            if (r < g_rx.heap_len && g_rx.heap[r]->deadline_ns < g_rx.heap[best]->deadline_ns) best = r;
            if (best == i) break;
            heap_swap(i, best);
            i = best;
        }
    }
    return top;
}

static void reactor_arm_timerfd_locked(void) {
#ifdef __linux__
    if (g_rx.tm_fd < 0) return;
    struct itimerspec its;
    memset(&its, 0, sizeof(its));
    uint64_t earliest = UINT64_MAX;
    if (g_rx.heap_len > 0u) earliest = g_rx.heap[0]->deadline_ns;
    for (fd_waiter_t *w = g_rx.fds; w != NULL; w = w->next) {
        if (w->deadline_ns > 0u && w->deadline_ns < earliest) earliest = w->deadline_ns;
    }
    if (earliest != UINT64_MAX) {
        uint64_t now = flick_async_now_ns();
        uint64_t diff = earliest > now ? earliest - now : 1000u;
        its.it_value.tv_sec = (time_t)(diff / 1000000000ull);
        its.it_value.tv_nsec = (long)(diff % 1000000000ull);
        if (its.it_value.tv_sec == 0 && its.it_value.tv_nsec == 0) its.it_value.tv_nsec = 1;
    }
    (void)timerfd_settime(g_rx.tm_fd, 0, &its, NULL);
#endif
}

static void reactor_kick(void) {
#ifdef __linux__
    if (g_rx.ev_fd >= 0) {
        uint64_t one = 1u;
        ssize_t ignored = write(g_rx.ev_fd, &one, sizeof(one));
        (void)ignored;
    }
#endif
}

static void reactor_drain_due(void) {
    uint64_t now = flick_async_now_ns();
    timer_node_t *fired[64];
    fd_waiter_t *fd_to[32];
    for (;;) {
        size_t nf = 0u, nto = 0u;
        pthread_mutex_lock(&g_rx.mu);
        while (g_rx.heap_len > 0u && nf < 64u) {
            timer_node_t *top = g_rx.heap[0];
            if (__atomic_load_n(&top->state, __ATOMIC_ACQUIRE) == WAIT_ST_CANCELLED) {
                (void)heap_pop_locked();
                free(top);
                continue;
            }
            if (top->deadline_ns > now) break;
            (void)heap_pop_locked();
            int32_t expected = WAIT_ST_ARMED;
            if (__atomic_compare_exchange_n(&top->state, &expected, WAIT_ST_FIRED, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
                uint64_t drift = now >= top->deadline_ns ? now - top->deadline_ns : 0u;
                if (drift > g_rx.stats.max_timer_drift_ns) g_rx.stats.max_timer_drift_ns = drift;
                g_rx.stats.last_wake_latency_ns = drift;
                if (g_rx.stats.active_timers > 0u) g_rx.stats.active_timers -= 1u;
                g_rx.stats.timers_fired += 1u;
                fired[nf++] = top;
            } else {
                free(top);
            }
        }
        fd_waiter_t **pp = &g_rx.fds;
        while (*pp != NULL && nto < 32u) {
            fd_waiter_t *w = *pp;
            if (__atomic_load_n(&w->state, __ATOMIC_ACQUIRE) != WAIT_ST_ARMED) {
                *pp = w->next;
#ifdef __linux__
                if (g_rx.ep_fd >= 0) (void)epoll_ctl(g_rx.ep_fd, EPOLL_CTL_DEL, w->fd, NULL);
#endif
                free(w);
                continue;
            }
            if (w->deadline_ns > 0u && w->deadline_ns <= now) {
                int32_t expected = WAIT_ST_ARMED;
                if (__atomic_compare_exchange_n(&w->state, &expected, WAIT_ST_FIRED, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
                    *pp = w->next;
#ifdef __linux__
                    if (g_rx.ep_fd >= 0) (void)epoll_ctl(g_rx.ep_fd, EPOLL_CTL_DEL, w->fd, NULL);
#endif
                    if (g_rx.stats.active_fd_waiters > 0u) g_rx.stats.active_fd_waiters -= 1u;
                    fd_to[nto++] = w;
                    continue;
                }
            }
            pp = &w->next;
        }
        reactor_arm_timerfd_locked();
        pthread_mutex_unlock(&g_rx.mu);

        for (size_t i = 0u; i < nf; ++i) {
            if (fired[i]->cb != NULL) fired[i]->cb(fired[i]->ctx, FLICK_WAIT_OK, 0u);
            free(fired[i]);
        }
        for (size_t i = 0u; i < nto; ++i) {
            if (fd_to[i]->cb != NULL) fd_to[i]->cb(fd_to[i]->ctx, FLICK_WAIT_TIMEOUT, 0u);
            free(fd_to[i]);
        }
        if (nf < 64u && nto < 32u) break;
        now = flick_async_now_ns();
    }
}

static void *reactor_thread_main(void *raw) {
    (void)raw;
#ifdef __linux__
    struct epoll_event evs[64];
    for (;;) {
        int n = epoll_wait(g_rx.ep_fd, evs, 64, -1);
        if (n < 0) {
            if (errno == EINTR) continue;
            break;
        }
        for (int i = 0; i < n; ++i) {
            void *ptr = evs[i].data.ptr;
            if (ptr == (void *)(uintptr_t)1) {
                uint64_t v = 0u;
                ssize_t ignored = read(g_rx.ev_fd, &v, sizeof(v));
                (void)ignored;
            } else if (ptr == (void *)(uintptr_t)2) {
                uint64_t exp = 0u;
                ssize_t ignored = read(g_rx.tm_fd, &exp, sizeof(exp));
                (void)ignored;
            } else if (ptr != NULL) {
                fd_waiter_t *w = (fd_waiter_t *)ptr;
                uint32_t rev = 0u;
                if ((evs[i].events & EPOLLIN) != 0u) rev |= FLICK_IO_READ;
                if ((evs[i].events & EPOLLOUT) != 0u) rev |= FLICK_IO_WRITE;
                if ((evs[i].events & EPOLLERR) != 0u) rev |= FLICK_IO_ERR;
                if ((evs[i].events & EPOLLHUP) != 0u) rev |= FLICK_IO_HUP;
                int32_t expected = WAIT_ST_ARMED;
                if (__atomic_compare_exchange_n(&w->state, &expected, WAIT_ST_FIRED, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
                    pthread_mutex_lock(&g_rx.mu);
                    fd_waiter_t **pp = &g_rx.fds;
                    while (*pp != NULL) {
                        if (*pp == w) { *pp = w->next; break; }
                        pp = &(*pp)->next;
                    }
                    (void)epoll_ctl(g_rx.ep_fd, EPOLL_CTL_DEL, w->fd, NULL);
                    if (g_rx.stats.active_fd_waiters > 0u) g_rx.stats.active_fd_waiters -= 1u;
                    g_rx.stats.fds_woken += 1u;
                    pthread_mutex_unlock(&g_rx.mu);
                    if (w->cb != NULL) w->cb(w->ctx, FLICK_WAIT_OK, rev);
                    free(w);
                }
            }
        }
        reactor_drain_due();
        pthread_mutex_lock(&g_rx.mu);
        int stopping = g_rx.stop;
        pthread_mutex_unlock(&g_rx.mu);
        if (stopping) break;
    }
#endif
    flick_rc_pool_drain();
    return NULL;
}

static void async_atexit(void) { flick_async_shutdown(); }

static void reactor_ensure_started(void) {
    if (__builtin_expect(__atomic_load_n(&g_rx.started, __ATOMIC_ACQUIRE) != 0, 1)) return;
    pthread_mutex_lock(&g_rx.mu);
    if (!g_rx.started) {
#ifdef __linux__
        g_rx.ep_fd = epoll_create1(EPOLL_CLOEXEC);
        g_rx.ev_fd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
        g_rx.tm_fd = timerfd_create(CLOCK_MONOTONIC, TFD_NONBLOCK | TFD_CLOEXEC);
        if (g_rx.ep_fd >= 0 && g_rx.ev_fd >= 0 && g_rx.tm_fd >= 0) {
            struct epoll_event ev;
            memset(&ev, 0, sizeof(ev));
            ev.events = EPOLLIN;
            ev.data.ptr = (void *)(uintptr_t)1;
            (void)epoll_ctl(g_rx.ep_fd, EPOLL_CTL_ADD, g_rx.ev_fd, &ev);
            ev.data.ptr = (void *)(uintptr_t)2;
            (void)epoll_ctl(g_rx.ep_fd, EPOLL_CTL_ADD, g_rx.tm_fd, &ev);
            g_rx.stop = 0;
            pthread_attr_t attr;
            pthread_attr_init(&attr);
            (void)pthread_attr_setstacksize(&attr, (size_t)(128u * 1024u));
            if (pthread_create(&g_rx.tid, &attr, reactor_thread_main, NULL) == 0) {
                g_rx.stats.reactor_started = 1u;
                (void)atexit(async_atexit);
                __atomic_store_n(&g_rx.started, 1, __ATOMIC_RELEASE);
            }
            pthread_attr_destroy(&attr);
        }
#endif
    }
    pthread_mutex_unlock(&g_rx.mu);
}

uint64_t flick_async_timer_add(uint64_t delay_ns, flick_wake_cb cb, void *ctx) {
    reactor_ensure_started();
    if (__atomic_load_n(&g_rx.started, __ATOMIC_ACQUIRE) == 0) return 0u;
    timer_node_t *n = (timer_node_t *)calloc(1u, sizeof(timer_node_t));
    if (n == NULL) abort();
    uint64_t now = flick_async_now_ns();
    n->deadline_ns = (UINT64_MAX - now < delay_ns) ? UINT64_MAX : now + delay_ns;
    n->state = WAIT_ST_ARMED;
    n->cb = cb;
    n->ctx = ctx;
    pthread_mutex_lock(&g_rx.mu);
    uint64_t tok = g_rx.next_gen++;
    if (tok == 0u) tok = g_rx.next_gen++;
    n->token = tok;
    heap_push_locked(n);
    g_rx.stats.active_timers += 1u;
    reactor_arm_timerfd_locked();
    pthread_mutex_unlock(&g_rx.mu);
    reactor_kick();
    return tok;
}

int flick_async_timer_cancel(uint64_t token) {
    if (token == 0u || __atomic_load_n(&g_rx.started, __ATOMIC_ACQUIRE) == 0) return 0;
    int cancelled = 0;
    pthread_mutex_lock(&g_rx.mu);
    for (size_t i = 0u; i < g_rx.heap_len; ++i) {
        timer_node_t *n = g_rx.heap[i];
        if (n->token == token) {
            int32_t expected = WAIT_ST_ARMED;
            if (__atomic_compare_exchange_n(&n->state, &expected, WAIT_ST_CANCELLED, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
                cancelled = 1;
                if (g_rx.stats.active_timers > 0u) g_rx.stats.active_timers -= 1u;
                g_rx.stats.timers_cancelled += 1u;
            }
            break;
        }
    }
    pthread_mutex_unlock(&g_rx.mu);
    return cancelled;
}

typedef struct sleep_waiter {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int32_t fired;
} sleep_waiter_t;

static void sleep_timer_cb(void *raw, int32_t status, uint32_t revents) {
    (void)status; (void)revents;
    sleep_waiter_t *sw = (sleep_waiter_t *)raw;
    pthread_mutex_lock(&sw->mu);
    sw->fired = 1;
    pthread_cond_signal(&sw->cv);
    pthread_mutex_unlock(&sw->mu);
}

int32_t flick_async_sleep_ms_interruptible(double ms, volatile int32_t *cancel_flag) {
    if (ms <= 0.0) return (cancel_flag != NULL && __atomic_load_n(cancel_flag, __ATOMIC_ACQUIRE) != 0) ? 1 : 0;
    uint64_t delay_ns = (uint64_t)(ms * 1e6);
    if (delay_ns == 0u) delay_ns = 1u;
    sleep_waiter_t sw;
    pthread_mutex_init(&sw.mu, NULL);
    pthread_cond_init(&sw.cv, NULL);
    sw.fired = 0;
    uint64_t tok = flick_async_timer_add(delay_ns, sleep_timer_cb, &sw);
    if (tok == 0u) {
        pthread_cond_destroy(&sw.cv); pthread_mutex_destroy(&sw.mu);
        struct timespec req = { (time_t)(delay_ns / 1000000000ull), (long)(delay_ns % 1000000000ull) };
        (void)nanosleep(&req, NULL);
        return (cancel_flag != NULL && __atomic_load_n(cancel_flag, __ATOMIC_ACQUIRE) != 0) ? 1 : 0;
    }
    flick_par_pool_enter_blocking();
    int32_t intr = 0;
    pthread_mutex_lock(&sw.mu);
    while (!sw.fired) {
        if (cancel_flag != NULL && __atomic_load_n(cancel_flag, __ATOMIC_ACQUIRE) != 0) {
            if (flick_async_timer_cancel(tok)) {
                intr = 1;
                break;
            }
            /* Timer already racing to fire callback -> wait for callback to finish touching `sw`! */
            while (!sw.fired) pthread_cond_wait(&sw.cv, &sw.mu);
            intr = 1;
            break;
        }
        struct timespec dl;
        clock_gettime(CLOCK_REALTIME, &dl);
        dl.tv_nsec += 5000000L;
        if (dl.tv_nsec >= 1000000000L) { dl.tv_sec += 1; dl.tv_nsec -= 1000000000L; }
        (void)pthread_cond_timedwait(&sw.cv, &sw.mu, &dl);
    }
    pthread_mutex_unlock(&sw.mu);
    flick_par_pool_leave_blocking();
    pthread_cond_destroy(&sw.cv);
    pthread_mutex_destroy(&sw.mu);
    return intr;
}

uint64_t flick_async_fd_wait(int fd, uint32_t events, uint64_t timeout_ns, flick_wake_cb cb, void *ctx) {
    reactor_ensure_started();
    if (__atomic_load_n(&g_rx.started, __ATOMIC_ACQUIRE) == 0 || fd < 0) return 0u;
    fd_waiter_t *w = (fd_waiter_t *)calloc(1u, sizeof(fd_waiter_t));
    if (w == NULL) abort();
    w->fd = fd;
    w->events = events;
    w->state = WAIT_ST_ARMED;
    w->cb = cb;
    w->ctx = ctx;
    if (timeout_ns > 0u) {
        uint64_t now = flick_async_now_ns();
        w->deadline_ns = (UINT64_MAX - now < timeout_ns) ? UINT64_MAX : now + timeout_ns;
    }
    pthread_mutex_lock(&g_rx.mu);
    uint64_t tok = g_rx.next_gen++;
    if (tok == 0u) tok = g_rx.next_gen++;
    w->token = tok;
    w->next = g_rx.fds;
    g_rx.fds = w;
    g_rx.stats.active_fd_waiters += 1u;
#ifdef __linux__
    struct epoll_event ev;
    memset(&ev, 0, sizeof(ev));
    ev.events = EPOLLONESHOT;
    if ((events & FLICK_IO_READ) != 0u) ev.events |= EPOLLIN;
    if ((events & FLICK_IO_WRITE) != 0u) ev.events |= EPOLLOUT;
    ev.data.ptr = w;
    if (epoll_ctl(g_rx.ep_fd, EPOLL_CTL_ADD, fd, &ev) != 0) {
        g_rx.fds = w->next;
        g_rx.stats.active_fd_waiters -= 1u;
        pthread_mutex_unlock(&g_rx.mu);
        free(w);
        return 0u;
    }
#endif
    if (w->deadline_ns > 0u) reactor_arm_timerfd_locked();
    pthread_mutex_unlock(&g_rx.mu);
    reactor_kick();
    return tok;
}

int flick_async_fd_cancel(uint64_t token) {
    if (token == 0u || __atomic_load_n(&g_rx.started, __ATOMIC_ACQUIRE) == 0) return 0;
    int cancelled = 0;
    pthread_mutex_lock(&g_rx.mu);
    for (fd_waiter_t *w = g_rx.fds; w != NULL; w = w->next) {
        if (w->token == token) {
            int32_t expected = WAIT_ST_ARMED;
            if (__atomic_compare_exchange_n(&w->state, &expected, WAIT_ST_CANCELLED, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
                cancelled = 1;
                if (g_rx.stats.active_fd_waiters > 0u) g_rx.stats.active_fd_waiters -= 1u;
                g_rx.stats.fds_cancelled += 1u;
            }
            break;
        }
    }
    pthread_mutex_unlock(&g_rx.mu);
    if (cancelled) reactor_kick();
    return cancelled;
}

void flick_async_get_stats(flick_async_stats_t *out) {
    if (out == NULL) return;
    pthread_mutex_lock(&g_rx.mu);
    *out = g_rx.stats;
    pthread_mutex_unlock(&g_rx.mu);
    flick_async_fill_blocking_stats(out);
}

void flick_async_shutdown(void) {
    if (__atomic_load_n(&g_rx.started, __ATOMIC_ACQUIRE) != 0) {
        pthread_mutex_lock(&g_rx.mu);
        int was_stop = g_rx.stop;
        g_rx.stop = 1;
        pthread_mutex_unlock(&g_rx.mu);
        if (!was_stop) {
            reactor_kick();
            (void)pthread_join(g_rx.tid, NULL);
            pthread_mutex_lock(&g_rx.mu);
            for (size_t i = 0u; i < g_rx.heap_len; ++i) free(g_rx.heap[i]);
            free(g_rx.heap); g_rx.heap = NULL; g_rx.heap_len = 0u; g_rx.heap_cap = 0u;
            while (g_rx.fds != NULL) { fd_waiter_t *n = g_rx.fds->next; free(g_rx.fds); g_rx.fds = n; }
            if (g_rx.tm_fd >= 0) { close(g_rx.tm_fd); g_rx.tm_fd = -1; }
            if (g_rx.ev_fd >= 0) { close(g_rx.ev_fd); g_rx.ev_fd = -1; }
            if (g_rx.ep_fd >= 0) { close(g_rx.ep_fd); g_rx.ep_fd = -1; }
            __atomic_store_n(&g_rx.started, 0, __ATOMIC_RELEASE);
            pthread_mutex_unlock(&g_rx.mu);
        }
    }
    flick_async_shutdown_blocking();
}
#endif
