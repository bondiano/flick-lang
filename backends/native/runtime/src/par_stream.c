/* POSIX bounded-concurrency parallel stream worker pool & caller-assisted ring (#2540). */
#define _POSIX_C_SOURCE 200809L
#include "flick_par_internal.h"

#ifndef __wasm__
#include <pthread.h>
#include <stdlib.h>

enum {
    SLOT_EMPTY = 0u, SLOT_CLAIMED = 1u, SLOT_READY_OK = 2u, SLOT_READY_ERR = 3u,
    RANGE_BATCH = 32u, SPIN_ITERS = 512
};
typedef struct par_slot { uint64_t seq, out_bits; uint32_t err_is_ptr, state; } par_slot_t;

struct flick_par_pool {
    flick_par_iter_t *up; flick_par_map_fn map_fn; void *map_cl;
    uint32_t out_is_ptr; int32_t unordered, is_range; int64_t range_lo; uint64_t range_total;
    size_t num_workers, max_workers, cap, mask, active_workers, unreaped, ready_ok, ready_err, extra_helpers;
    par_slot_t *slots;
    pthread_mutex_t mu, pull_mu; pthread_cond_t cv_space, cv_ready, cv_done;
    uint64_t next_seq, consume_seq, eof_seq, min_err_seq;
    int32_t upstream_eof, cancelled, stop, closed, waiting_done, waiters_ready, waiters_space;
};

static size_t pool_dispatch_workers(flick_par_pool_t *p, size_t want, int allow_spawn);

typedef struct map_call_ctx { flick_par_map_fn fn; void *cl; uint64_t in_bits, out_bits; } map_call_ctx_t;
static void map_call_tramp(void *raw) { map_call_ctx_t *c = (map_call_ctx_t *)raw; c->out_bits = c->fn(c->cl, c->in_bits); }

static void par_pause(void) {
#if defined(__x86_64__) || defined(__i386__)
    __builtin_ia32_pause();
#endif
}

static void pool_wake_ready(flick_par_pool_t *p) {
    if (__atomic_load_n(&p->waiters_ready, __ATOMIC_SEQ_CST) > 0) {
        pthread_mutex_lock(&p->mu); pthread_cond_signal(&p->cv_ready); pthread_mutex_unlock(&p->mu);
    }
}
static void pool_wake_space(flick_par_pool_t *p, int broadcast) {
    if (__atomic_load_n(&p->waiters_space, __ATOMIC_SEQ_CST) > 0) {
        pthread_mutex_lock(&p->mu);
        if (broadcast) { pthread_cond_broadcast(&p->cv_space); } else { pthread_cond_signal(&p->cv_space); }
        pthread_mutex_unlock(&p->mu);
    }
}
static void pool_record_err(flick_par_pool_t *p, size_t idx, uint64_t seq, uint64_t err, uint32_t is_ptr) {
    p->slots[idx].seq = seq; p->slots[idx].out_bits = err; p->slots[idx].err_is_ptr = is_ptr;
    __atomic_store_n(&p->slots[idx].state, SLOT_READY_ERR, __ATOMIC_SEQ_CST);
    p->ready_err += 1u; __atomic_store_n(&p->cancelled, 1, __ATOMIC_RELEASE);
    if (seq < __atomic_load_n(&p->min_err_seq, __ATOMIC_RELAXED)) { __atomic_store_n(&p->min_err_seq, seq, __ATOMIC_RELEASE); }
    pthread_cond_broadcast(&p->cv_ready); pthread_cond_broadcast(&p->cv_space);
}

static int try_claim_range_batch(flick_par_pool_t *p, uint64_t *start_out, uint64_t *end_out) {
    uint64_t max_b = (uint64_t)RANGE_BATCH;
    if (p->range_total < (uint64_t)p->max_workers * max_b) { max_b = 1u; }
    for (;;) {
        if (__atomic_load_n(&p->stop, __ATOMIC_ACQUIRE) != 0) { return -2; }
        uint64_t next = __atomic_load_n(&p->next_seq, __ATOMIC_RELAXED);
        if (next >= p->range_total) { return -1; }
        if (__atomic_load_n(&p->cancelled, __ATOMIC_ACQUIRE) != 0
            && next > __atomic_load_n(&p->min_err_seq, __ATOMIC_ACQUIRE)) { return -2; }
        uint64_t cons = __atomic_load_n(&p->consume_seq, __ATOMIC_ACQUIRE);
        if (next - cons >= (uint64_t)p->cap) { return 0; }
        uint64_t avail = (uint64_t)p->cap - (next - cons);
        uint64_t rem = p->range_total - next;
        uint64_t take = max_b;
        if (take > avail) { take = avail; }
        if (take > rem) { take = rem; }
        if (__atomic_compare_exchange_n(&p->next_seq, &next, next + take, 1, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
            *start_out = next; *end_out = next + take; return 1;
        }
    }
}

static void maybe_chain_helper(flick_par_pool_t *p) {
    if (__atomic_load_n(&p->stop, __ATOMIC_ACQUIRE) != 0 || __atomic_load_n(&p->cancelled, __ATOMIC_ACQUIRE) != 0) { return; }
    if (p->is_range && !p->unordered && __atomic_load_n(&p->next_seq, __ATOMIC_ACQUIRE) >= p->range_total) { return; }
    for (int k = 0; k < 2; ++k) {
        size_t cur = __atomic_load_n(&p->extra_helpers, __ATOMIC_RELAXED);
        while (cur > 0u) {
            if (__atomic_compare_exchange_n(&p->extra_helpers, &cur, cur - 1u, 1, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
                (void)pool_dispatch_workers(p, 1u, 1);
                break;
            }
        }
        if (cur == 0u) { break; }
    }
}

static void par_worker_run_job(void *raw) {
    flick_par_pool_t *p = (flick_par_pool_t *)raw;
    maybe_chain_helper(p);
    if (p->is_range && !p->unordered) {
        for (;;) {
            uint64_t seq0 = 0u, seq1 = 0u; int rc = 0;
            for (int s = 0; s < SPIN_ITERS && (rc = try_claim_range_batch(p, &seq0, &seq1)) == 0; ++s) { par_pause(); }
            if (rc == 0) {
                pthread_mutex_lock(&p->mu); (void)__atomic_add_fetch(&p->waiters_space, 1, __ATOMIC_SEQ_CST);
                while ((rc = try_claim_range_batch(p, &seq0, &seq1)) == 0) { pthread_cond_wait(&p->cv_space, &p->mu); }
                (void)__atomic_sub_fetch(&p->waiters_space, 1, __ATOMIC_SEQ_CST); pthread_mutex_unlock(&p->mu);
            }
            if (rc == -1) {
                __atomic_store_n(&p->eof_seq, p->range_total, __ATOMIC_RELEASE);
                __atomic_store_n(&p->upstream_eof, 1, __ATOMIC_SEQ_CST); break;
            }
            if (rc < 0) { break; }
            for (uint64_t seq = seq0; seq < seq1; ++seq) {
                if (__atomic_load_n(&p->stop, __ATOMIC_ACQUIRE) != 0) { goto range_done; }
                if (__atomic_load_n(&p->cancelled, __ATOMIC_ACQUIRE) != 0
                    && seq > __atomic_load_n(&p->min_err_seq, __ATOMIC_ACQUIRE)) { goto range_done; }
                uint64_t elem = (uint64_t)(uint32_t)(int32_t)(p->range_lo + (int64_t)seq);
                size_t idx = (size_t)(seq & p->mask);
                map_call_ctx_t mc = { p->map_fn, p->map_cl, elem, 0u };
                uint64_t err_bits = 0u; uint32_t err_is_ptr = 0u;
                if (flick_err_try_call(map_call_tramp, &mc, &err_bits, &err_is_ptr) != 0) {
                    pthread_mutex_lock(&p->mu); pool_record_err(p, idx, seq, err_bits, err_is_ptr); pthread_mutex_unlock(&p->mu);
                    goto range_done;
                }
                p->slots[idx].seq = seq; p->slots[idx].out_bits = mc.out_bits; p->slots[idx].err_is_ptr = 0u;
                __atomic_store_n(&p->slots[idx].state, SLOT_READY_OK, __ATOMIC_SEQ_CST);
                if (__atomic_load_n(&p->waiters_ready, __ATOMIC_SEQ_CST) > 0
                    && seq == __atomic_load_n(&p->consume_seq, __ATOMIC_ACQUIRE)) {
                    pool_wake_ready(p);
                }
            }
        }
range_done:
        (void)__atomic_sub_fetch(&p->active_workers, 1u, __ATOMIC_SEQ_CST);
        pool_wake_ready(p); pool_wake_space(p, 1);
    } else {
        for (;;) {
            size_t slot_idx = 0u; uint64_t seq = 0u;
            pthread_mutex_lock(&p->pull_mu); pthread_mutex_lock(&p->mu);
            for (;;) {
                if (p->stop || p->upstream_eof || (p->cancelled && (p->unordered || p->next_seq > p->min_err_seq))) {
                    (void)__atomic_sub_fetch(&p->active_workers, 1u, __ATOMIC_SEQ_CST);
                    pthread_cond_broadcast(&p->cv_ready);
                    pthread_mutex_unlock(&p->mu); pthread_mutex_unlock(&p->pull_mu); goto finish;
                }
                if (!p->unordered) {
                    if (p->next_seq - p->consume_seq < (uint64_t)p->cap) {
                        seq = p->next_seq++; slot_idx = (size_t)(seq & p->mask);
                        p->slots[slot_idx].seq = seq; p->slots[slot_idx].state = SLOT_CLAIMED; break;
                    }
                } else {
                    size_t found = p->cap;
                    for (size_t i = 0u; i < p->cap; ++i) { if (p->slots[i].state == SLOT_EMPTY) { found = i; break; } }
                    if (found < p->cap) {
                        seq = p->next_seq++; slot_idx = found;
                        p->slots[slot_idx].seq = seq; p->slots[slot_idx].state = SLOT_CLAIMED; break;
                    }
                }
                p->waiters_space += 1; pthread_cond_wait(&p->cv_space, &p->mu); p->waiters_space -= 1;
            }
            pthread_mutex_unlock(&p->mu);
            uint64_t elem = 0u, up_err = 0u; uint32_t up_err_ptr = 0u;
            int up_rc = flick_par_iter_next(p->up, &elem, &up_err, &up_err_ptr);
            pthread_mutex_unlock(&p->pull_mu);
            if (up_rc == 0) {
                pthread_mutex_lock(&p->mu); p->slots[slot_idx].state = SLOT_EMPTY;
                if (!p->upstream_eof || seq < p->eof_seq) { p->upstream_eof = 1; p->eof_seq = seq; }
                (void)__atomic_sub_fetch(&p->active_workers, 1u, __ATOMIC_SEQ_CST);
                pthread_cond_broadcast(&p->cv_ready); pthread_cond_broadcast(&p->cv_space);
                pthread_mutex_unlock(&p->mu); break;
            }
            if (up_rc < 0) { pthread_mutex_lock(&p->mu); pool_record_err(p, slot_idx, seq, up_err, up_err_ptr); pthread_mutex_unlock(&p->mu); continue; }
            map_call_ctx_t mc = { p->map_fn, p->map_cl, elem, 0u };
            uint64_t err_bits = 0u; uint32_t err_is_ptr = 0u;
            int32_t failed = flick_err_try_call(map_call_tramp, &mc, &err_bits, &err_is_ptr);
            pthread_mutex_lock(&p->mu);
            if (failed != 0) { pool_record_err(p, slot_idx, seq, err_bits, err_is_ptr); }
            else {
                p->slots[slot_idx].out_bits = mc.out_bits; p->slots[slot_idx].err_is_ptr = 0u;
                p->slots[slot_idx].state = SLOT_READY_OK; p->ready_ok += 1u;
                if (p->waiters_ready > 0) { pthread_cond_signal(&p->cv_ready); }
            }
            pthread_mutex_unlock(&p->mu);
        }
    }
finish:
    pthread_mutex_lock(&p->mu);
    p->unreaped -= 1u;
    if (p->unreaped == 0u && p->waiting_done) { pthread_cond_signal(&p->cv_done); }
    pthread_mutex_unlock(&p->mu);
}

static size_t pool_dispatch_workers(flick_par_pool_t *p, size_t want, int allow_spawn) {
    size_t got = 0u;
    for (size_t k = 0u; k < want; ++k) {
        if (__atomic_load_n(&p->stop, __ATOMIC_ACQUIRE) != 0) { break; }
        (void)__atomic_add_fetch(&p->active_workers, 1u, __ATOMIC_SEQ_CST);
        pthread_mutex_lock(&p->mu); p->unreaped += 1u; pthread_mutex_unlock(&p->mu);
        if (!flick_par_worker_spawn_one(par_worker_run_job, p, allow_spawn)) {
            (void)__atomic_sub_fetch(&p->active_workers, 1u, __ATOMIC_SEQ_CST);
            pthread_mutex_lock(&p->mu); p->unreaped -= 1u; pthread_mutex_unlock(&p->mu);
            break;
        }
        got += 1u;
    }
    return got;
}

flick_par_pool_t *flick_par_pool_open(flick_par_stream_t *node) {
    flick_rc_enable_mt();
    int32_t w = node->concurrency <= 0 ? 4
        : (node->concurrency > (int32_t)FLICK_PAR_MAX_WORKERS ? (int32_t)FLICK_PAR_MAX_WORKERS : node->concurrency);
    size_t cap = 256u;
    while (cap < (size_t)w * (size_t)RANGE_BATCH * 2u) { cap <<= 1u; }
    flick_par_pool_t *p = (flick_par_pool_t *)calloc(1u, sizeof(flick_par_pool_t));
    if (p == NULL) { abort(); }
    p->up = flick_par_iter_open(node->src); p->map_fn = node->map_fn; p->map_cl = node->closure_ptr;
    p->out_is_ptr = node->out_is_ptr; p->unordered = node->unordered;
    if (node->src != NULL && node->src->kind == FLICK_ST_RANGE) {
        p->is_range = 1; p->range_lo = (int64_t)node->src->lo;
        p->range_total = node->src->lo <= node->src->hi
            ? (uint64_t)((int64_t)node->src->hi - (int64_t)node->src->lo) + 1u : 0u;
        if (!p->unordered && p->range_total < (uint64_t)w) { w = (int32_t)p->range_total; }
    }
    p->max_workers = w > 0 ? (size_t)w : 1u;
    p->cap = cap; p->mask = cap - 1u; p->min_err_seq = UINT64_MAX; p->eof_seq = UINT64_MAX;
    p->slots = (par_slot_t *)calloc(p->cap, sizeof(par_slot_t));
    if (p->slots == NULL) { abort(); }
    pthread_mutex_init(&p->mu, NULL); pthread_mutex_init(&p->pull_mu, NULL);
    pthread_cond_init(&p->cv_space, NULL); pthread_cond_init(&p->cv_ready, NULL); pthread_cond_init(&p->cv_done, NULL);

    if (p->is_range && !p->unordered) {
        size_t helpers = w > 1 ? (size_t)(w - 1) : 0u;
        if (helpers > 0u) {
            p->extra_helpers = helpers - 1u;
            p->num_workers = pool_dispatch_workers(p, 1u, 1);
        }
    } else if (w > 0) {
        p->num_workers = pool_dispatch_workers(p, (size_t)w, 1);
    }
    return p;
}

void flick_par_pool_close(flick_par_pool_t *p) {
    if (p == NULL) { return; }
    if (!p->closed) {
        pthread_mutex_lock(&p->mu); __atomic_store_n(&p->stop, 1, __ATOMIC_SEQ_CST);
        if (p->waiters_space > 0) { pthread_cond_broadcast(&p->cv_space); }
        if (p->waiters_ready > 0) { pthread_cond_broadcast(&p->cv_ready); }
        while (p->unreaped > 0u) { p->waiting_done = 1; pthread_cond_wait(&p->cv_done, &p->mu); }
        pthread_mutex_unlock(&p->mu); p->closed = 1;
    }
    for (size_t i = 0u; i < p->cap; ++i) {
        if (p->slots[i].state == SLOT_READY_OK && p->out_is_ptr != 0u && p->slots[i].out_bits != 0u) {
            flick_rc_release((flick_header_t *)(uintptr_t)p->slots[i].out_bits);
        } else if (p->slots[i].state == SLOT_READY_ERR && p->slots[i].err_is_ptr != 0u && p->slots[i].out_bits != 0u) {
            flick_rc_release((flick_header_t *)(uintptr_t)p->slots[i].out_bits);
        }
        p->slots[i].state = SLOT_EMPTY;
    }
    flick_par_iter_close(p->up);
    pthread_cond_destroy(&p->cv_done); pthread_cond_destroy(&p->cv_ready); pthread_cond_destroy(&p->cv_space);
    pthread_mutex_destroy(&p->pull_mu); pthread_mutex_destroy(&p->mu);
    free(p->slots); free(p);
}

static int try_take_range_slot(flick_par_pool_t *p, uint64_t cseq, par_slot_t *s, uint64_t *val_out, uint64_t *err_out, uint32_t *err_is_ptr_out) {
    uint32_t st = __atomic_load_n(&s->state, __ATOMIC_ACQUIRE);
    if (st == SLOT_READY_OK && s->seq == cseq) {
        *val_out = s->out_bits; __atomic_store_n(&s->state, SLOT_EMPTY, __ATOMIC_RELEASE);
        __atomic_store_n(&p->consume_seq, cseq + 1u, __ATOMIC_RELEASE); return 1;
    }
    if (st == SLOT_READY_ERR && s->seq == cseq) {
        *err_out = s->out_bits; *err_is_ptr_out = s->err_is_ptr;
        __atomic_store_n(&s->state, SLOT_EMPTY, __ATOMIC_RELEASE);
        __atomic_store_n(&p->stop, 1, __ATOMIC_SEQ_CST); return -1;
    }
    if (__atomic_load_n(&p->active_workers, __ATOMIC_ACQUIRE) == 0u
        && cseq >= __atomic_load_n(&p->next_seq, __ATOMIC_ACQUIRE)) { return 2; }
    return 0;
}

int flick_par_pool_next(flick_par_pool_t *p, uint64_t *val_out, uint64_t *err_out, uint32_t *err_is_ptr_out) {
    if (p->is_range && !p->unordered) {
        uint64_t cseq = __atomic_load_n(&p->consume_seq, __ATOMIC_RELAXED);
        if (cseq >= p->range_total) { return 0; }
        uint64_t expected = cseq;
        if (__atomic_compare_exchange_n(&p->next_seq, &expected, cseq + 1u, 1, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
            uint64_t elem = (uint64_t)(uint32_t)(int32_t)(p->range_lo + (int64_t)cseq);
            map_call_ctx_t mc = { p->map_fn, p->map_cl, elem, 0u };
            if (flick_err_try_call(map_call_tramp, &mc, err_out, err_is_ptr_out) != 0) {
                __atomic_store_n(&p->stop, 1, __ATOMIC_SEQ_CST); pool_wake_space(p, 1); return -1;
            }
            *val_out = mc.out_bits;
            __atomic_store_n(&p->consume_seq, cseq + 1u, __ATOMIC_RELEASE);
            if (((cseq + 1u) & ((p->cap >> 2) - 1u)) == 0u) { __atomic_thread_fence(__ATOMIC_SEQ_CST); pool_wake_space(p, 1); }
            return 1;
        }
        par_slot_t *s = &p->slots[(size_t)(cseq & p->mask)]; int rc = 0;
        for (int sp = 0; sp < SPIN_ITERS && (rc = try_take_range_slot(p, cseq, s, val_out, err_out, err_is_ptr_out)) == 0; ++sp) { par_pause(); }
        if (rc == 0) {
            pthread_mutex_lock(&p->mu);
            if (p->waiters_space > 0) { pthread_cond_broadcast(&p->cv_space); }
            (void)__atomic_add_fetch(&p->waiters_ready, 1, __ATOMIC_SEQ_CST);
            while ((rc = try_take_range_slot(p, cseq, s, val_out, err_out, err_is_ptr_out)) == 0) { pthread_cond_wait(&p->cv_ready, &p->mu); }
            (void)__atomic_sub_fetch(&p->waiters_ready, 1, __ATOMIC_SEQ_CST); pthread_mutex_unlock(&p->mu);
        }
        if (rc == 1) {
            if (((cseq + 1u) & ((p->cap >> 2) - 1u)) == 0u) { __atomic_thread_fence(__ATOMIC_SEQ_CST); pool_wake_space(p, 1); }
            return 1;
        }
        if (rc == -1) { pool_wake_space(p, 1); return -1; }
        return 0;
    }
    if (p->num_workers == 0u) {
        uint64_t elem = 0u; int rc = flick_par_iter_next(p->up, &elem, err_out, err_is_ptr_out);
        if (rc <= 0) { return rc; }
        map_call_ctx_t mc = { p->map_fn, p->map_cl, elem, 0u };
        if (flick_err_try_call(map_call_tramp, &mc, err_out, err_is_ptr_out) != 0) { return -1; }
        *val_out = mc.out_bits; return 1;
    }
    pthread_mutex_lock(&p->mu);
    for (;;) {
        if (!p->unordered) {
            if (p->upstream_eof && p->consume_seq >= p->eof_seq) { pthread_mutex_unlock(&p->mu); return 0; }
            par_slot_t *s = &p->slots[(size_t)(p->consume_seq & p->mask)];
            if (s->state == SLOT_READY_OK && s->seq == p->consume_seq) {
                *val_out = s->out_bits; s->state = SLOT_EMPTY; p->ready_ok -= 1u; p->consume_seq += 1u;
                if (p->waiters_space > 0) { pthread_cond_signal(&p->cv_space); }
                pthread_mutex_unlock(&p->mu); return 1;
            }
            if (s->state == SLOT_READY_ERR && s->seq == p->consume_seq) {
                *err_out = s->out_bits; *err_is_ptr_out = s->err_is_ptr; s->state = SLOT_EMPTY;
                p->ready_err -= 1u; p->stop = 1; pthread_cond_broadcast(&p->cv_space);
                pthread_mutex_unlock(&p->mu); return -1;
            }
            if (__atomic_load_n(&p->active_workers, __ATOMIC_ACQUIRE) == 0u && p->consume_seq >= p->next_seq) { pthread_mutex_unlock(&p->mu); return 0; }
        } else {
            if (p->ready_err > 0u) {
                for (size_t i = 0u; i < p->cap; ++i) {
                    if (p->slots[i].state == SLOT_READY_ERR) {
                        *err_out = p->slots[i].out_bits; *err_is_ptr_out = p->slots[i].err_is_ptr;
                        p->slots[i].state = SLOT_EMPTY; p->ready_err -= 1u; p->stop = 1;
                        pthread_cond_broadcast(&p->cv_space); pthread_mutex_unlock(&p->mu); return -1;
                    }
                }
            }
            if (p->ready_ok > 0u) {
                for (size_t i = 0u; i < p->cap; ++i) {
                    if (p->slots[i].state == SLOT_READY_OK) {
                        *val_out = p->slots[i].out_bits; p->slots[i].state = SLOT_EMPTY;
                        p->ready_ok -= 1u; p->consume_seq += 1u;
                        if (p->waiters_space > 0) { pthread_cond_signal(&p->cv_space); }
                        pthread_mutex_unlock(&p->mu); return 1;
                    }
                }
            }
            if (__atomic_load_n(&p->active_workers, __ATOMIC_ACQUIRE) == 0u) { pthread_mutex_unlock(&p->mu); return 0; }
        }
        p->waiters_ready += 1; pthread_cond_wait(&p->cv_ready, &p->mu); p->waiters_ready -= 1;
    }
}
#endif
