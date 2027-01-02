/* POSIX bounded/unbounded MPMC queue, scoped async fibers, and one-shot Deferred. */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_native_posix.h"
#include "flick_par_internal.h"
#include "flick_par_pool.h"

#ifndef __wasm__
#include <errno.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ---------------- MPMC Ring Queue (`Queue.*`) ---------------- */

static void drop_par_queue(flick_header_t *hdr) {
    flick_par_queue_t *q = (flick_par_queue_t *)hdr;
    if (q->ring != NULL) {
        if (q->elem_is_ptr != 0u) {
            for (size_t i = 0u; i < q->count; ++i) {
                uint64_t v = q->ring[(q->head + i) % q->cap];
                if (v != 0u) { flick_rc_release((flick_header_t *)(uintptr_t)v); }
            }
        }
        free(q->ring);
        q->ring = NULL;
    }
    if (q->failed && (q->err_flags & FLICK_ERR_PTR_BIT) != 0u && q->err_bits != 0u) {
        flick_rc_release((flick_header_t *)(uintptr_t)q->err_bits);
    }
    pthread_cond_destroy(&q->cv_not_full);
    pthread_cond_destroy(&q->cv_not_empty);
    pthread_mutex_destroy(&q->mu);
}

static flick_par_queue_t *alloc_queue(size_t cap, int32_t bounded, int32_t strategy, uint32_t elem_is_ptr) {
    flick_rc_enable_mt();
    if (cap == 0u) { cap = 16u; }
    flick_par_queue_t *q = (flick_par_queue_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_queue_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_queue);
    if (q == NULL) { abort(); }
    q->ring = (uint64_t *)malloc(cap * sizeof(uint64_t));
    if (q->ring == NULL) { abort(); }
    q->cap = cap; q->head = 0u; q->tail = 0u; q->count = 0u;
    q->elem_is_ptr = elem_is_ptr; q->bounded = bounded; q->strategy = strategy;
    q->ended = 0; q->failed = 0; q->shutdown_flag = 0;
    q->waiters_empty = 0; q->waiters_full = 0;
    q->err_bits = 0u; q->err_flags = 0u;
    q->offer_head = NULL; q->offer_tail = NULL;
    pthread_mutex_init(&q->mu, NULL);
    pthread_cond_init(&q->cv_not_empty, NULL);
    pthread_cond_init(&q->cv_not_full, NULL);
    return q;
}

flick_par_queue_t *flick_par_queue_make(int32_t has_cap, int32_t cap, int32_t strategy, uint32_t elem_is_ptr) {
    if (!has_cap) return alloc_queue(256u, 0, strategy, elem_is_ptr);
    size_t c = cap > 0 ? (size_t)cap : 1u;
    return alloc_queue(c, 1, strategy, elem_is_ptr);
}

flick_par_queue_t *flick_par_queue_bounded(int32_t cap, uint32_t elem_is_ptr) {
    return flick_par_queue_make(1, cap, 0, elem_is_ptr);
}

flick_par_queue_t *flick_par_queue_unbounded(uint32_t elem_is_ptr) {
    return flick_par_queue_make(0, 256, 0, elem_is_ptr);
}

uint32_t flick_par_queue_elem_is_ptr(const flick_par_queue_t *q) {
    return q != NULL ? q->elem_is_ptr : 0u;
}

void flick_par_queue_grow_locked(flick_par_queue_t *q, size_t need) {
    size_t new_cap = q->cap * 2u;
    while (new_cap < need) { new_cap *= 2u; }
    uint64_t *next = (uint64_t *)malloc(new_cap * sizeof(uint64_t));
    if (next == NULL) { abort(); }
    size_t first = q->cap - q->head;
    if (first > q->count) { first = q->count; }
    if (first > 0u) { memcpy(next, q->ring + q->head, first * sizeof(uint64_t)); }
    if (q->count > first) { memcpy(next + first, q->ring, (q->count - first) * sizeof(uint64_t)); }
    free(q->ring);
    q->ring = next; q->cap = new_cap; q->head = 0u; q->tail = q->count;
}

bool flick_par_queue_offer(flick_par_queue_t *q, uint64_t val_bits) {
    if (q == NULL) { return false; }
    int32_t ok = flick_par_queue_offer_owned(q, val_bits);
    if (ok == 0 && q->elem_is_ptr != 0u && val_bits != 0u) {
        flick_rc_release((flick_header_t *)(uintptr_t)val_bits);
    }
    return ok != 0;
}

static uint64_t read_array_elem_bits(const flick_array_t *arr, uint32_t idx, uint32_t elem_is_ptr) {
    if (arr->elem_kind == (uint32_t)FLICK_ELEM_PTR) {
        flick_header_t *p = ((flick_header_t *const *)arr->data)[idx];
        if (p != NULL && elem_is_ptr != 0u) { (void)flick_rc_retain(p); }
        return (uint64_t)(uintptr_t)p;
    }
    if (arr->elem_size == 4u) {
        uint32_t v = ((const uint32_t *)arr->data)[idx];
        return (uint64_t)v;
    }
    if (arr->elem_size == 8u) {
        return ((const uint64_t *)arr->data)[idx];
    }
    if (arr->elem_size == 2u) {
        return (uint64_t)((const uint16_t *)arr->data)[idx];
    }
    return (uint64_t)((const uint8_t *)arr->data)[idx];
}

static flick_array_t g_empty_queue_rem = {
    .header = { 1u, FLICK_TAG_LIST, (uint16_t)FLICK_FLAG_STATIC, (uint32_t)sizeof(flick_array_t), 0u, NULL },
    .len = 0u,
    .cap = 0u,
    .elem_size = 4u,
    .elem_kind = (uint32_t)FLICK_ELEM_SCALAR,
};

void *flick_par_queue_offer_all_array(flick_par_queue_t *q, void *arr_raw) {
    flick_array_t *arr = (flick_array_t *)arr_raw;
    uint32_t total = arr != NULL ? arr->len : 0u;
    uint32_t elem_size = arr != NULL ? arr->elem_size : 4u;
    uint32_t elem_kind = arr != NULL ? arr->elem_kind : (uint32_t)FLICK_ELEM_SCALAR;
    if (q == NULL || total == 0u) {
        if (arr != NULL) { flick_rc_release(&arr->header); }
        return &g_empty_queue_rem;
    }
    uint32_t pos = 0u;
    pthread_mutex_lock(&q->mu);
    while (pos < total) {
        while (q->bounded && !q->ended && !q->shutdown_flag && q->count >= q->cap) {
            q->waiters_full += 1;
            flick_par_pool_enter_blocking();
            pthread_cond_wait(&q->cv_not_full, &q->mu);
            flick_par_pool_leave_blocking();
            q->waiters_full -= 1;
        }
        if (q->ended || q->shutdown_flag) { break; }
        size_t rem = (size_t)(total - pos);
        if (!q->bounded && q->count + rem > q->cap) { flick_par_queue_grow_locked(q, q->count + rem); }
        size_t avail = q->cap - q->count;
        size_t take = rem < avail ? rem : avail;
        if (arr->elem_kind == (uint32_t)FLICK_ELEM_SCALAR && arr->elem_size == 4u) {
            const uint32_t *src = (const uint32_t *)arr->data + pos;
            size_t t = q->tail, cap = q->cap;
            for (size_t i = 0u; i < take; ++i) {
                q->ring[t] = (uint64_t)src[i];
                if (++t == cap) { t = 0u; }
            }
            q->tail = t;
        } else {
            size_t t = q->tail, cap = q->cap;
            for (size_t i = 0u; i < take; ++i) {
                q->ring[t] = read_array_elem_bits(arr, pos + (uint32_t)i, q->elem_is_ptr);
                if (++t == cap) { t = 0u; }
            }
            q->tail = t;
        }
        q->count += take;
        pos += (uint32_t)take;
        if (q->waiters_empty > 0) { pthread_cond_signal(&q->cv_not_empty); }
    }
    pthread_mutex_unlock(&q->mu);

    uint32_t leftover = total - pos;
    if (leftover == 0u) {
        flick_rc_release(&arr->header);
        return &g_empty_queue_rem;
    }
    flick_array_t *rem_arr = flick_array_new(leftover, leftover, elem_size, elem_kind, FLICK_TAG_LIST);
    if (leftover > 0u) {
        rem_arr->len = leftover;
        memcpy(rem_arr->data, (const uint8_t *)arr->data + (size_t)pos * elem_size, (size_t)leftover * elem_size);
        if (elem_kind == (uint32_t)FLICK_ELEM_PTR) {
            flick_header_t **ptrs = (flick_header_t **)rem_arr->data;
            for (uint32_t i = 0u; i < leftover; ++i) {
                if (ptrs[i] != NULL) { (void)flick_rc_retain(ptrs[i]); }
            }
        }
    }
    flick_rc_release(&arr->header);
    return rem_arr;
}

size_t flick_par_queue_take_batch(
    flick_par_queue_t *q,
    uint64_t *dst,
    size_t max_n,
    uint64_t *err_out,
    uint32_t *err_is_ptr_out
) {
    if (q == NULL || max_n == 0u) { return 0u; }
    pthread_mutex_lock(&q->mu);
    while (q->count == 0u && !q->ended && !q->shutdown_flag) {
        q->waiters_empty += 1;
        flick_par_pool_enter_blocking();
        pthread_cond_wait(&q->cv_not_empty, &q->mu);
        flick_par_pool_leave_blocking();
        q->waiters_empty -= 1;
    }
    if (q->count == 0u) {
        if (q->failed) {
            if (err_out != NULL) { *err_out = q->err_bits; }
            if (err_is_ptr_out != NULL) { *err_is_ptr_out = q->err_flags; }
            if ((q->err_flags & FLICK_ERR_PTR_BIT) != 0u && q->err_bits != 0u) {
                (void)flick_rc_retain((flick_header_t *)(uintptr_t)q->err_bits);
            }
            pthread_mutex_unlock(&q->mu);
            return (size_t)-1;
        }
        pthread_mutex_unlock(&q->mu);
        return 0u;
    }
    size_t take = q->count < max_n ? q->count : max_n;
    size_t first = q->cap - q->head;
    if (first > take) { first = take; }
    memcpy(dst, q->ring + q->head, first * sizeof(uint64_t));
    if (take > first) {
        memcpy(dst + first, q->ring, (take - first) * sizeof(uint64_t));
    }
    q->head = (q->head + take) % q->cap;
    q->count -= take;
    flick_par_queue_pump_waiters_locked(q);
    if (q->waiters_full > 0) {
        pthread_cond_signal(&q->cv_not_full);
    }
    pthread_mutex_unlock(&q->mu);
    return take;
}

bool flick_par_queue_take_one(
    flick_par_queue_t *q,
    uint64_t *val_out,
    uint64_t *err_out,
    uint32_t *err_is_ptr_out,
    int32_t *has_err_out
) {
    uint64_t v = 0u;
    size_t n = flick_par_queue_take_batch(q, &v, 1u, err_out, err_is_ptr_out);
    if (n == (size_t)-1) {
        if (has_err_out != NULL) { *has_err_out = 1; }
        return false;
    }
    if (has_err_out != NULL) { *has_err_out = 0; }
    if (n == 0u) { return false; }
    if (val_out != NULL) { *val_out = v; }
    return true;
}

bool flick_par_queue_end(flick_par_queue_t *q) {
    if (q == NULL) { return false; }
    pthread_mutex_lock(&q->mu);
    bool first = !q->ended;
    q->ended = 1;
    pthread_cond_broadcast(&q->cv_not_empty);
    pthread_cond_broadcast(&q->cv_not_full);
    pthread_mutex_unlock(&q->mu);
    return first;
}

bool flick_par_queue_shutdown(flick_par_queue_t *q) {
    if (q == NULL) { return false; }
    pthread_mutex_lock(&q->mu);
    bool first = !q->shutdown_flag;
    q->shutdown_flag = 1;
    q->ended = 1;
    if (q->elem_is_ptr != 0u) {
        for (size_t i = 0u; i < q->count; ++i) {
            uint64_t v = q->ring[(q->head + i) % q->cap];
            if (v != 0u) { flick_rc_release((flick_header_t *)(uintptr_t)v); }
        }
    }
    q->head = 0u; q->tail = 0u; q->count = 0u;
    pthread_cond_broadcast(&q->cv_not_empty);
    pthread_cond_broadcast(&q->cv_not_full);
    pthread_mutex_unlock(&q->mu);
    return first;
}
#endif
