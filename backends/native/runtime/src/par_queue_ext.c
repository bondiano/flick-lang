/* Extended POSIX Queue operations: owned handoff, cancel, strategies, drain, poll, peek. */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_native_posix.h"
#include "flick_par_internal.h"

#ifndef __wasm__
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

void flick_par_queue_pump_waiters_locked(flick_par_queue_t *q) {
    int woke = 0;
    while (!q->ended && !q->shutdown_flag && q->count < q->cap && q->offer_head != NULL) {
        flick_queue_offer_waiter_t *w = q->offer_head;
        q->offer_head = w->next;
        if (q->offer_head != NULL) q->offer_head->prev = NULL;
        else q->offer_tail = NULL;
        w->prev = NULL;
        w->next = NULL;
        w->linked = 0;
        w->accepted = 1;
        q->ring[q->tail] = w->val_bits;
        q->tail = (q->tail + 1u == q->cap) ? 0u : (q->tail + 1u);
        q->count += 1u;
        woke = 1;
    }
    if (woke) {
        pthread_cond_broadcast(&q->cv_not_full);
        if (q->waiters_empty > 0) pthread_cond_broadcast(&q->cv_not_empty);
    }
}

static void queue_push_locked(flick_par_queue_t *q, uint64_t val_bits) {
    if (!q->bounded && q->count >= q->cap) flick_par_queue_grow_locked(q, q->count + 1u);
    if (q->bounded && q->strategy == 2 && q->count >= q->cap && q->count > 0u) {
        uint64_t dropped = q->ring[q->head];
        q->head = (q->head + 1u == q->cap) ? 0u : (q->head + 1u);
        q->count -= 1u;
        if (q->elem_is_ptr != 0u && dropped != 0u) {
            flick_rc_release((flick_header_t *)(uintptr_t)dropped);
        }
    }
    q->ring[q->tail] = val_bits;
    q->tail = (q->tail + 1u == q->cap) ? 0u : (q->tail + 1u);
    q->count += 1u;
    if (q->waiters_empty > 0) pthread_cond_broadcast(&q->cv_not_empty);
}

typedef struct cancel_ctx {
    void (*fn)(void *, uint64_t);
    void *cl;
    uint64_t val;
} cancel_ctx_t;

static void run_cancel_tramp(void *raw) {
    cancel_ctx_t *c = (cancel_ctx_t *)raw;
    c->fn(c->cl, c->val);
}

int32_t flick_par_queue_offer_owned_or_cancel(
    flick_par_queue_t *q,
    uint64_t val_bits,
    void (*cancel_fn)(void *, uint64_t),
    void *cancel_cl
) {
    if (q == NULL) {
        if (cancel_cl != NULL) flick_rc_release((flick_header_t *)cancel_cl);
        return 0;
    }
    pthread_mutex_lock(&q->mu);
    if (q->ended || q->shutdown_flag || (q->bounded && q->strategy == 1 && q->count >= q->cap)) {
        pthread_mutex_unlock(&q->mu);
        if (cancel_cl != NULL) flick_rc_release((flick_header_t *)cancel_cl);
        return 0;
    }
    if (q->bounded && q->strategy == 0 && !q->ended && !q->shutdown_flag && q->count >= q->cap) {
        flick_queue_offer_waiter_t w = { val_bits, 0, 1, q->offer_tail, NULL };
        if (q->offer_tail != NULL) q->offer_tail->next = &w;
        else q->offer_head = &w;
        q->offer_tail = &w;
        q->waiters_full += 1;
        int32_t intr = 0;
        while (!w.accepted && !q->ended && !q->shutdown_flag) {
            intr = flick_par_fiber_wait_cond_interruptible(&q->cv_not_full, &q->mu);
            if (intr != 0) break;
        }
        q->waiters_full -= 1;
        if (w.linked) {
            if (w.prev != NULL) w.prev->next = w.next;
            else q->offer_head = w.next;
            if (w.next != NULL) w.next->prev = w.prev;
            else q->offer_tail = w.prev;
            w.linked = 0;
        }
        if (w.accepted) {
            pthread_mutex_unlock(&q->mu);
            if (cancel_cl != NULL) flick_rc_release((flick_header_t *)cancel_cl);
            return 1;
        }
        if (intr != 0) {
            pthread_mutex_unlock(&q->mu);
            if (cancel_fn != NULL) {
                (void)flick_par_unint_delta(1);
                cancel_ctx_t cctx = { cancel_fn, cancel_cl, val_bits };
                uint64_t eb = 0u; uint32_t ef = 0u;
                (void)flick_err_try_call(run_cancel_tramp, &cctx, &eb, &ef);
                (void)flick_par_unint_delta(-1);
            } else if (q->elem_is_ptr != 0u && val_bits != 0u) {
                flick_rc_release((flick_header_t *)(uintptr_t)val_bits);
            }
            if (cancel_cl != NULL) flick_rc_release((flick_header_t *)cancel_cl);
            flick_err_throw(0u, FLICK_ERR_INT_BIT);
        }
        pthread_mutex_unlock(&q->mu);
        if (cancel_cl != NULL) flick_rc_release((flick_header_t *)cancel_cl);
        return 0;
    }
    if (q->ended || q->shutdown_flag) {
        pthread_mutex_unlock(&q->mu);
        if (cancel_cl != NULL) flick_rc_release((flick_header_t *)cancel_cl);
        return 0;
    }
    queue_push_locked(q, val_bits);
    pthread_mutex_unlock(&q->mu);
    if (cancel_cl != NULL) flick_rc_release((flick_header_t *)cancel_cl);
    return 1;
}

int32_t flick_par_queue_offer_owned(flick_par_queue_t *q, uint64_t val_bits) {
    return flick_par_queue_offer_owned_or_cancel(q, val_bits, NULL, NULL);
}

static bool queue_fail_locked(flick_par_queue_t *q, uint64_t eb, uint32_t ef) {
    if (q->ended || q->shutdown_flag) {
        if ((ef & FLICK_ERR_PTR_BIT) != 0u && eb != 0u) {
            flick_rc_release((flick_header_t *)(uintptr_t)eb);
        }
        return false;
    }
    q->ended = 1;
    q->failed = 1;
    q->err_bits = eb;
    q->err_flags = ef;
    pthread_cond_broadcast(&q->cv_not_empty);
    pthread_cond_broadcast(&q->cv_not_full);
    return true;
}

bool flick_par_queue_fail(flick_par_queue_t *q, uint64_t err_bits, uint32_t err_is_ptr) {
    if (q == NULL) return false;
    pthread_mutex_lock(&q->mu);
    bool ok = queue_fail_locked(q, err_bits, err_is_ptr & 1u);
    pthread_mutex_unlock(&q->mu);
    return ok;
}

bool flick_par_queue_fail_cause(flick_par_queue_t *q, void *cause_ptr) {
    if (q == NULL) {
        if (cause_ptr != NULL) flick_rc_release((flick_header_t *)cause_ptr);
        return false;
    }
    pthread_mutex_lock(&q->mu);
    bool ok = queue_fail_locked(q, (uint64_t)(uintptr_t)cause_ptr, FLICK_ERR_PTR_BIT | FLICK_ERR_CAUSE_BIT);
    pthread_mutex_unlock(&q->mu);
    return ok;
}

bool flick_par_queue_interrupt(flick_par_queue_t *q) {
    if (q == NULL) return false;
    pthread_mutex_lock(&q->mu);
    bool ok = queue_fail_locked(q, 0u, FLICK_ERR_INT_BIT);
    pthread_mutex_unlock(&q->mu);
    return ok;
}

static void queue_throw_failed_locked(flick_par_queue_t *q) {
    uint64_t eb = q->err_bits;
    uint32_t ef = q->err_flags;
    if ((ef & FLICK_ERR_PTR_BIT) != 0u && eb != 0u) {
        (void)flick_rc_retain((flick_header_t *)(uintptr_t)eb);
    }
    pthread_mutex_unlock(&q->mu);
    flick_err_throw(eb, ef);
}

int32_t flick_par_queue_take_opt(flick_par_queue_t *q, uint64_t *val_out) {
    if (q == NULL) return 0;
    pthread_mutex_lock(&q->mu);
    while (q->count == 0u && !q->ended && !q->shutdown_flag) {
        q->waiters_empty += 1;
        int32_t intr = flick_par_fiber_wait_cond_interruptible(&q->cv_not_empty, &q->mu);
        q->waiters_empty -= 1;
        if (intr != 0) { pthread_mutex_unlock(&q->mu); flick_err_throw(0u, FLICK_ERR_INT_BIT); }
    }
    if (q->count == 0u) {
        if (q->failed) queue_throw_failed_locked(q);
        pthread_mutex_unlock(&q->mu);
        return 0;
    }
    uint64_t v = q->ring[q->head];
    q->head = (q->head + 1u == q->cap) ? 0u : (q->head + 1u);
    q->count -= 1u;
    flick_par_queue_pump_waiters_locked(q);
    if (q->waiters_full > 0) pthread_cond_signal(&q->cv_not_full);
    pthread_mutex_unlock(&q->mu);
    if (val_out != NULL) *val_out = v;
    return 1;
}

int32_t flick_par_queue_poll(flick_par_queue_t *q, uint64_t *val_out) {
    if (q == NULL) return 0;
    pthread_mutex_lock(&q->mu);
    if (q->count == 0u) { pthread_mutex_unlock(&q->mu); return 0; }
    uint64_t v = q->ring[q->head];
    q->head = (q->head + 1u == q->cap) ? 0u : (q->head + 1u);
    q->count -= 1u;
    flick_par_queue_pump_waiters_locked(q);
    if (q->waiters_full > 0) pthread_cond_signal(&q->cv_not_full);
    pthread_mutex_unlock(&q->mu);
    if (val_out != NULL) *val_out = v;
    return 1;
}

int32_t flick_par_queue_peek(flick_par_queue_t *q, uint64_t *val_out) {
    if (q == NULL) return 0;
    pthread_mutex_lock(&q->mu);
    while (q->count == 0u && !q->ended && !q->shutdown_flag) {
        q->waiters_empty += 1;
        int32_t intr = flick_par_fiber_wait_cond_interruptible(&q->cv_not_empty, &q->mu);
        q->waiters_empty -= 1;
        if (intr != 0) { pthread_mutex_unlock(&q->mu); flick_err_throw(0u, FLICK_ERR_INT_BIT); }
    }
    if (q->count == 0u) {
        if (q->failed) queue_throw_failed_locked(q);
        pthread_mutex_unlock(&q->mu);
        return 0;
    }
    uint64_t v = q->ring[q->head];
    if (q->elem_is_ptr != 0u && v != 0u) (void)flick_rc_retain((flick_header_t *)(uintptr_t)v);
    pthread_mutex_unlock(&q->mu);
    if (val_out != NULL) *val_out = v;
    return 1;
}

static void drain_n_locked(flick_par_queue_t *q, uint64_t *dst, size_t n) {
    size_t first = q->cap - q->head;
    if (first > n) first = n;
    memcpy(dst, q->ring + q->head, first * sizeof(uint64_t));
    if (n > first) memcpy(dst + first, q->ring, (n - first) * sizeof(uint64_t));
    q->head = (q->head + n) % q->cap;
    q->count -= n;
    flick_par_queue_pump_waiters_locked(q);
    if (q->waiters_full > 0) pthread_cond_broadcast(&q->cv_not_full);
}

void *flick_par_queue_clear(
    flick_par_queue_t *q, uint32_t elem_size, uint32_t elem_kind,
    void *elem_drop, void *elem_ret, void *elem_box, void *elem_unbox
) {
    if (q == NULL) return flick_par_array_from_bits(NULL, 0u, elem_size, elem_kind, (flick_elem_fn)elem_drop, (flick_elem_fn)elem_ret, (flick_elem_box_fn)elem_box, (flick_elem_unbox_fn)elem_unbox);
    pthread_mutex_lock(&q->mu);
    if (q->count == 0u) {
        if (q->failed) queue_throw_failed_locked(q);
        pthread_mutex_unlock(&q->mu);
        return flick_par_array_from_bits(NULL, 0u, elem_size, elem_kind, (flick_elem_fn)elem_drop, (flick_elem_fn)elem_ret, (flick_elem_box_fn)elem_box, (flick_elem_unbox_fn)elem_unbox);
    }
    size_t n = q->count;
    uint64_t *buf = (uint64_t *)malloc(n * sizeof(uint64_t));
    if (buf == NULL) abort();
    drain_n_locked(q, buf, n);
    pthread_mutex_unlock(&q->mu);
    void *arr = flick_par_array_from_bits(buf, (uint32_t)n, elem_size, elem_kind, (flick_elem_fn)elem_drop, (flick_elem_fn)elem_ret, (flick_elem_box_fn)elem_box, (flick_elem_unbox_fn)elem_unbox);
    free(buf);
    return arr;
}

void *flick_par_queue_take_all(
    flick_par_queue_t *q, uint32_t elem_size, uint32_t elem_kind,
    void *elem_drop, void *elem_ret, void *elem_box, void *elem_unbox
) {
    if (q == NULL) return NULL;
    pthread_mutex_lock(&q->mu);
    while (q->count == 0u && !q->ended && !q->shutdown_flag) {
        q->waiters_empty += 1;
        int32_t intr = flick_par_fiber_wait_cond_interruptible(&q->cv_not_empty, &q->mu);
        q->waiters_empty -= 1;
        if (intr != 0) { pthread_mutex_unlock(&q->mu); flick_err_throw(0u, FLICK_ERR_INT_BIT); }
    }
    if (q->count == 0u) {
        if (q->failed) queue_throw_failed_locked(q);
        pthread_mutex_unlock(&q->mu);
        return NULL;
    }
    size_t n = q->count;
    uint64_t *buf = (uint64_t *)malloc(n * sizeof(uint64_t));
    if (buf == NULL) abort();
    drain_n_locked(q, buf, n);
    pthread_mutex_unlock(&q->mu);
    void *arr = flick_par_array_from_bits(buf, (uint32_t)n, elem_size, elem_kind, (flick_elem_fn)elem_drop, (flick_elem_fn)elem_ret, (flick_elem_box_fn)elem_box, (flick_elem_unbox_fn)elem_unbox);
    free(buf);
    return arr;
}

void *flick_par_queue_collect(
    flick_par_queue_t *q, uint32_t elem_size, uint32_t elem_kind,
    void *elem_drop, void *elem_ret, void *elem_box, void *elem_unbox
) {
    size_t cap = 64u, len = 0u;
    uint64_t *buf = (uint64_t *)malloc(cap * sizeof(uint64_t));
    if (buf == NULL) abort();
    for (;;) {
        uint64_t v = 0u;
        pthread_mutex_lock(&q->mu);
        while (q->count == 0u && !q->ended && !q->shutdown_flag) {
            q->waiters_empty += 1;
            int32_t intr = flick_par_fiber_wait_cond_interruptible(&q->cv_not_empty, &q->mu);
            q->waiters_empty -= 1;
            if (intr != 0) {
                pthread_mutex_unlock(&q->mu);
                if (q->elem_is_ptr != 0u) for (size_t i = 0u; i < len; ++i) if (buf[i] != 0u) flick_rc_release((flick_header_t *)(uintptr_t)buf[i]);
                free(buf);
                flick_err_throw(0u, FLICK_ERR_INT_BIT);
            }
        }
        if (q->count == 0u) {
            if (q->failed) {
                if (q->elem_is_ptr != 0u) for (size_t i = 0u; i < len; ++i) if (buf[i] != 0u) flick_rc_release((flick_header_t *)(uintptr_t)buf[i]);
                free(buf);
                queue_throw_failed_locked(q);
            }
            pthread_mutex_unlock(&q->mu);
            break;
        }
        size_t take = q->count;
        if (len + take > cap) {
            while (len + take > cap) cap *= 2u;
            uint64_t *nb = (uint64_t *)realloc(buf, cap * sizeof(uint64_t));
            if (nb == NULL) abort();
            buf = nb;
        }
        drain_n_locked(q, buf + len, take);
        len += take;
        (void)v;
        pthread_mutex_unlock(&q->mu);
    }
    void *arr = flick_par_array_from_bits(buf, (uint32_t)len, elem_size, elem_kind, (flick_elem_fn)elem_drop, (flick_elem_fn)elem_ret, (flick_elem_box_fn)elem_box, (flick_elem_unbox_fn)elem_unbox);
    free(buf);
    return arr;
}

void *flick_par_queue_take_between(
    flick_par_queue_t *q, int32_t min_n, int32_t max_n,
    uint32_t elem_size, uint32_t elem_kind, void *elem_drop, void *elem_ret, void *elem_box, void *elem_unbox
) {
    if (q == NULL) return NULL;
    if (max_n <= 0 || max_n < min_n) return flick_par_array_from_bits(NULL, 0u, elem_size, elem_kind, (flick_elem_fn)elem_drop, (flick_elem_fn)elem_ret, (flick_elem_box_fn)elem_box, (flick_elem_unbox_fn)elem_unbox);
    size_t want_min = min_n > 0 ? (size_t)min_n : 0u;
    size_t want_max = (size_t)max_n;
    uint64_t *buf = (uint64_t *)malloc(want_max * sizeof(uint64_t));
    if (buf == NULL) abort();
    size_t len = 0u;
    pthread_mutex_lock(&q->mu);
    while (len < want_min) {
        while (q->count == 0u && !q->ended && !q->shutdown_flag) {
            q->waiters_empty += 1;
            int32_t intr = flick_par_fiber_wait_cond_interruptible(&q->cv_not_empty, &q->mu);
            q->waiters_empty -= 1;
            if (intr != 0) {
                pthread_mutex_unlock(&q->mu);
                if (q->elem_is_ptr != 0u) for (size_t i = 0u; i < len; ++i) if (buf[i] != 0u) flick_rc_release((flick_header_t *)(uintptr_t)buf[i]);
                free(buf);
                flick_err_throw(0u, FLICK_ERR_INT_BIT);
            }
        }
        if (q->count == 0u) {
            if (len == 0u) {
                if (q->failed) { free(buf); queue_throw_failed_locked(q); }
                pthread_mutex_unlock(&q->mu);
                free(buf);
                return NULL;
            }
            break;
        }
        size_t take = q->count;
        if (len + take > want_max) take = want_max - len;
        drain_n_locked(q, buf + len, take);
        len += take;
    }
    if (len < want_max && q->count > 0u) {
        size_t take = q->count;
        if (len + take > want_max) take = want_max - len;
        drain_n_locked(q, buf + len, take);
        len += take;
    }
    pthread_mutex_unlock(&q->mu);
    void *arr = flick_par_array_from_bits(buf, (uint32_t)len, elem_size, elem_kind, (flick_elem_fn)elem_drop, (flick_elem_fn)elem_ret, (flick_elem_box_fn)elem_box, (flick_elem_unbox_fn)elem_unbox);
    free(buf);
    return arr;
}

void flick_par_queue_flush(flick_par_queue_t *q) {
    if (q == NULL) return;
    pthread_mutex_lock(&q->mu);
    pthread_cond_broadcast(&q->cv_not_empty);
    pthread_mutex_unlock(&q->mu);
}

void flick_par_queue_await(flick_par_queue_t *q) {
    if (q == NULL) return;
    pthread_mutex_lock(&q->mu);
    while (!q->shutdown_flag && !(q->ended && q->count == 0u)) {
        q->waiters_empty += 1;
        int32_t intr = flick_par_fiber_wait_cond_interruptible(&q->cv_not_empty, &q->mu);
        q->waiters_empty -= 1;
        if (intr != 0) { pthread_mutex_unlock(&q->mu); flick_err_throw(0u, FLICK_ERR_INT_BIT); }
    }
    if (q->failed) queue_throw_failed_locked(q);
    pthread_mutex_unlock(&q->mu);
}

int32_t flick_par_queue_size(const flick_par_queue_t *q) {
    if (q == NULL) return 0;
    flick_par_queue_t *mq = (flick_par_queue_t *)q;
    pthread_mutex_lock(&mq->mu);
    int32_t sz = (int32_t)mq->count;
    pthread_mutex_unlock(&mq->mu);
    return sz;
}

bool flick_par_queue_is_full(const flick_par_queue_t *q) {
    if (q == NULL) return false;
    flick_par_queue_t *mq = (flick_par_queue_t *)q;
    pthread_mutex_lock(&mq->mu);
    bool full = mq->bounded != 0 && mq->count >= mq->cap;
    pthread_mutex_unlock(&mq->mu);
    return full;
}

typedef struct qinto_ctx { flick_eff_thunk_fn fn; void *cl; uint64_t out; } qinto_ctx_t;
static void qinto_tramp(void *raw) { qinto_ctx_t *c = (qinto_ctx_t *)raw; c->out = c->fn(c->cl); }

bool flick_par_queue_into(flick_par_queue_t *q, flick_eff_thunk_fn task_fn, void *task_cl, uint32_t val_is_ptr) {
    qinto_ctx_t ctx = { task_fn, task_cl, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(qinto_tramp, &ctx, &eb, &ef);
    if (task_cl != NULL) flick_rc_release((flick_header_t *)task_cl);
    if (failed == 0) {
        if ((val_is_ptr & 1u) != 0u && ctx.out != 0u) flick_rc_release((flick_header_t *)(uintptr_t)ctx.out);
        return flick_par_queue_end(q);
    }
    void *cause = flick_par_cause_from_thrown(eb, ef);
    return flick_par_queue_fail_cause(q, cause);
}
#endif
