/* POSIX bounded-concurrency parallel stream worker pool & caller-assisted ring (#2540, #2570). */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_par_internal.h"
#include "flick_par_pool.h"

#ifndef __wasm__
#include <pthread.h>
#include <stdlib.h>

#define ALOAD(p, m) __atomic_load_n((p), (m))
#define ASTORE(p, v, m) __atomic_store_n((p), (v), (m))
#define AADD(p, v, m) __atomic_add_fetch((p), (v), (m))
#define ASUB(p, v, m) __atomic_sub_fetch((p), (v), (m))
#define ACAS(p, e, d, w, s, f) __atomic_compare_exchange_n((p), (e), (d), (w), (s), (f))
#define LOCK(m) pthread_mutex_lock(m)
#define UNLOCK(m) pthread_mutex_unlock(m)

enum {
    SLOT_EMPTY = 0u, SLOT_CLAIMED = 1u, SLOT_READY_OK = 2u, SLOT_READY_ERR = 3u,
    RANGE_BATCH = 32u, SPIN_ITERS = 512
};
typedef struct par_slot { uint64_t seq, out_bits; uint32_t err_is_ptr, state; } par_slot_t;

struct flick_par_pool {
    flick_par_iter_t *up; flick_par_map_fn map_fn; void *map_cl;
    void *parent_dyn, *svc_ctx, *memo_map, *owner_scope;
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
    if (__atomic_load_n(&p->waiters_ready, __ATOMIC_SEQ_CST) > 0) { pthread_mutex_lock(&p->mu); pthread_cond_signal(&p->cv_ready); pthread_mutex_unlock(&p->mu); }
}
static void pool_wake_space(flick_par_pool_t *p, int bc) {
    if (__atomic_load_n(&p->waiters_space, __ATOMIC_SEQ_CST) > 0) {
        pthread_mutex_lock(&p->mu);
        if (bc) pthread_cond_broadcast(&p->cv_space); else pthread_cond_signal(&p->cv_space);
        pthread_mutex_unlock(&p->mu);
    }
}
static void pool_record_err(flick_par_pool_t *p, size_t idx, uint64_t seq, uint64_t err, uint32_t is_ptr) {
    p->slots[idx].seq = seq; p->slots[idx].out_bits = err; p->slots[idx].err_is_ptr = is_ptr;
    __atomic_store_n(&p->slots[idx].state, SLOT_READY_ERR, __ATOMIC_SEQ_CST);
    p->ready_err += 1u; __atomic_store_n(&p->cancelled, 1, __ATOMIC_RELEASE);
    if (seq < __atomic_load_n(&p->min_err_seq, __ATOMIC_RELAXED)) __atomic_store_n(&p->min_err_seq, seq, __ATOMIC_RELEASE);
    pthread_cond_broadcast(&p->cv_ready); pthread_cond_broadcast(&p->cv_space);
}
static int try_claim_range_batch(flick_par_pool_t *p, uint64_t *s0, uint64_t *s1) {
    uint64_t max_b = (p->range_total < (uint64_t)p->max_workers * (uint64_t)RANGE_BATCH) ? 1u : (uint64_t)RANGE_BATCH;
    for (;;) {
        if (__atomic_load_n(&p->stop, __ATOMIC_ACQUIRE) != 0) return -2;
        uint64_t next = __atomic_load_n(&p->next_seq, __ATOMIC_RELAXED);
        if (next >= p->range_total) return -1;
        if (__atomic_load_n(&p->cancelled, __ATOMIC_ACQUIRE) != 0 && next > __atomic_load_n(&p->min_err_seq, __ATOMIC_ACQUIRE)) return -2;
        uint64_t cons = __atomic_load_n(&p->consume_seq, __ATOMIC_ACQUIRE);
        if (next - cons >= (uint64_t)p->cap) return 0;
        uint64_t avail = (uint64_t)p->cap - (next - cons), rem = p->range_total - next, take = max_b;
        if (take > avail) take = avail;
        if (take > rem) take = rem;
        if (__atomic_compare_exchange_n(&p->next_seq, &next, next + take, 1, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) { *s0 = next; *s1 = next + take; return 1; }
    }
}
static void maybe_chain_helper(flick_par_pool_t *p) {
    if (__atomic_load_n(&p->stop, __ATOMIC_ACQUIRE) != 0 || __atomic_load_n(&p->cancelled, __ATOMIC_ACQUIRE) != 0) return;
    if (p->is_range && !p->unordered && __atomic_load_n(&p->next_seq, __ATOMIC_ACQUIRE) >= p->range_total) return;
    for (int k = 0; k < 2; ++k) {
        size_t cur = __atomic_load_n(&p->extra_helpers, __ATOMIC_RELAXED);
        while (cur > 0u) {
            if (__atomic_compare_exchange_n(&p->extra_helpers, &cur, cur - 1u, 1, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) { (void)pool_dispatch_workers(p, 1u, 1); break; }
        }
        if (cur == 0u) break;
    }
}

static void par_worker_run_job(void *raw) {
    flick_par_pool_t *p = (flick_par_pool_t *)raw;
    maybe_chain_helper(p);
    if (p->is_range && !p->unordered) {
        for (;;) {
            uint64_t seq0 = 0u, seq1 = 0u; int rc = 0;
            for (int s = 0; s < SPIN_ITERS && (rc = try_claim_range_batch(p, &seq0, &seq1)) == 0; ++s) par_pause();
            if (rc == 0) {
                LOCK(&p->mu); (void)AADD(&p->waiters_space, 1, __ATOMIC_SEQ_CST);
                flick_par_pool_enter_blocking();
                while ((rc = try_claim_range_batch(p, &seq0, &seq1)) == 0) pthread_cond_wait(&p->cv_space, &p->mu);
                flick_par_pool_leave_blocking();
                (void)ASUB(&p->waiters_space, 1, __ATOMIC_SEQ_CST); UNLOCK(&p->mu);
            }
            if (rc == -1) { ASTORE(&p->eof_seq, p->range_total, __ATOMIC_RELEASE); ASTORE(&p->upstream_eof, 1, __ATOMIC_SEQ_CST); break; }
            if (rc < 0) break;
            for (uint64_t seq = seq0; seq < seq1; ++seq) {
                if (ALOAD(&p->stop, __ATOMIC_ACQUIRE) != 0) goto range_done;
                if (ALOAD(&p->cancelled, __ATOMIC_ACQUIRE) != 0 && seq > ALOAD(&p->min_err_seq, __ATOMIC_ACQUIRE)) goto range_done;
                uint64_t elem = (uint64_t)(uint32_t)(int32_t)(p->range_lo + (int64_t)seq);
                size_t idx = (size_t)(seq & p->mask);
                map_call_ctx_t mc = { p->map_fn, p->map_cl, elem, 0u };
                uint64_t eb = 0u; uint32_t ep = 0u;
                if (flick_dyn_try_run_inherited(p->parent_dyn, p->svc_ctx, p->memo_map, map_call_tramp, &mc, &eb, &ep) != 0) {
                    LOCK(&p->mu); pool_record_err(p, idx, seq, eb, ep); UNLOCK(&p->mu); goto range_done;
                }
                p->slots[idx].seq = seq; p->slots[idx].out_bits = mc.out_bits; p->slots[idx].err_is_ptr = 0u;
                ASTORE(&p->slots[idx].state, SLOT_READY_OK, __ATOMIC_SEQ_CST);
                if (ALOAD(&p->waiters_ready, __ATOMIC_SEQ_CST) > 0 && seq == ALOAD(&p->consume_seq, __ATOMIC_ACQUIRE)) pool_wake_ready(p);
            }
        }
range_done:
        (void)ASUB(&p->active_workers, 1u, __ATOMIC_SEQ_CST);
        pool_wake_ready(p); pool_wake_space(p, 1);
    } else {
        for (;;) {
            size_t slot_idx = 0u; uint64_t seq = 0u;
            LOCK(&p->pull_mu); LOCK(&p->mu);
            for (;;) {
                if (p->stop || p->upstream_eof || (p->cancelled && (p->unordered || p->next_seq > p->min_err_seq))) {
                    (void)ASUB(&p->active_workers, 1u, __ATOMIC_SEQ_CST);
                    pthread_cond_broadcast(&p->cv_ready); UNLOCK(&p->mu); UNLOCK(&p->pull_mu); goto finish;
                }
                if (!p->unordered) {
                    if (p->next_seq - p->consume_seq < (uint64_t)p->cap) {
                        seq = p->next_seq++; slot_idx = (size_t)(seq & p->mask);
                        p->slots[slot_idx].seq = seq; p->slots[slot_idx].state = SLOT_CLAIMED; break;
                    }
                } else {
                    size_t found = p->cap;
                    for (size_t i = 0u; i < p->cap; ++i) if (p->slots[i].state == SLOT_EMPTY) { found = i; break; }
                    if (found < p->cap) { seq = p->next_seq++; slot_idx = found; p->slots[slot_idx].seq = seq; p->slots[slot_idx].state = SLOT_CLAIMED; break; }
                }
                p->waiters_space += 1;
                flick_par_pool_enter_blocking(); pthread_cond_wait(&p->cv_space, &p->mu); flick_par_pool_leave_blocking();
                p->waiters_space -= 1;
            }
            UNLOCK(&p->mu);
            uint64_t elem = 0u, up_err = 0u; uint32_t up_ep = 0u;
            int up_rc = flick_par_iter_next(p->up, &elem, &up_err, &up_ep);
            UNLOCK(&p->pull_mu);
            if (up_rc == 0) {
                LOCK(&p->mu); p->slots[slot_idx].state = SLOT_EMPTY;
                if (!p->upstream_eof || seq < p->eof_seq) { p->upstream_eof = 1; p->eof_seq = seq; }
                (void)ASUB(&p->active_workers, 1u, __ATOMIC_SEQ_CST);
                pthread_cond_broadcast(&p->cv_ready); pthread_cond_broadcast(&p->cv_space); UNLOCK(&p->mu); break;
            }
            if (up_rc < 0) { LOCK(&p->mu); pool_record_err(p, slot_idx, seq, up_err, up_ep); UNLOCK(&p->mu); continue; }
            map_call_ctx_t mc = { p->map_fn, p->map_cl, elem, 0u };
            uint64_t eb = 0u; uint32_t ep = 0u;
            int32_t failed = flick_dyn_try_run_inherited(p->parent_dyn, p->svc_ctx, p->memo_map, map_call_tramp, &mc, &eb, &ep);
            LOCK(&p->mu);
            if (failed != 0) pool_record_err(p, slot_idx, seq, eb, ep);
            else {
                p->slots[slot_idx].out_bits = mc.out_bits; p->slots[slot_idx].err_is_ptr = 0u;
                p->slots[slot_idx].state = SLOT_READY_OK; p->ready_ok += 1u;
                if (p->waiters_ready > 0) pthread_cond_signal(&p->cv_ready);
            }
            UNLOCK(&p->mu);
        }
    }
finish:
    flick_rc_flush_tls_stats();
    LOCK(&p->mu); p->unreaped -= 1u;
    if (p->unreaped == 0u && p->waiting_done) pthread_cond_signal(&p->cv_done);
    UNLOCK(&p->mu);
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
    uint32_t host_budget = flick_par_pool_worker_budget();
    int32_t req_w = node->concurrency <= 0 ? (int32_t)host_budget : node->concurrency;
    if (req_w > (int32_t)host_budget) req_w = (int32_t)host_budget;
    if (req_w < 1) req_w = 1;
    int32_t w = req_w;
    int is_range = (node->src != NULL && node->src->kind == FLICK_ST_RANGE);
    size_t cap = is_range ? 256u : 8u;
    size_t min_cap = is_range ? (size_t)w * (size_t)RANGE_BATCH * 2u : (size_t)w * 2u;
    while (cap < min_cap) { cap <<= 1u; }
    flick_par_pool_t *p = (flick_par_pool_t *)calloc(1u, sizeof(flick_par_pool_t));
    if (p == NULL) { abort(); }
    p->up = flick_par_iter_open(node->src); p->map_fn = node->map_fn; p->map_cl = node->closure_ptr;
    p->parent_dyn = flick_dyn_top_get();
    p->svc_ctx = flick_dyn_snapshot_services();
    p->memo_map = flick_dyn_current_memo();
    p->owner_scope = flick_par_scope_current();
    p->out_is_ptr = node->out_is_ptr; p->unordered = node->unordered;
    if (is_range) {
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

    if (w <= 1) {
        p->num_workers = 0u;
    } else if (p->is_range && !p->unordered) {
        p->extra_helpers = 0u;
        p->num_workers = pool_dispatch_workers(p, (size_t)w, 1);
    } else {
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
        while (p->unreaped > 0u) {
            p->waiting_done = 1;
            pthread_mutex_unlock(&p->mu);
            if (flick_par_pool_help_one()) { pthread_mutex_lock(&p->mu); continue; }
            pthread_mutex_lock(&p->mu);
            if (p->unreaped == 0u) break;
            flick_par_pool_enter_blocking();
            pthread_cond_wait(&p->cv_done, &p->mu);
            flick_par_pool_leave_blocking();
        }
        pthread_mutex_unlock(&p->mu); p->closed = 1;
    }
    if (p->svc_ctx != NULL) { flick_rc_release((flick_header_t *)p->svc_ctx); p->svc_ctx = NULL; }
    if (p->memo_map != NULL) { flick_rc_release((flick_header_t *)p->memo_map); p->memo_map = NULL; }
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
        uint64_t cseq = ALOAD(&p->consume_seq, __ATOMIC_RELAXED);
        if (cseq >= p->range_total) return 0;
        if (p->num_workers == 0u) {
            uint64_t elem = (uint64_t)(uint32_t)(int32_t)(p->range_lo + (int64_t)cseq);
            map_call_ctx_t mc = { p->map_fn, p->map_cl, elem, 0u };
            if (flick_err_try_call(map_call_tramp, &mc, err_out, err_is_ptr_out) != 0) { ASTORE(&p->stop, 1, __ATOMIC_SEQ_CST); return -1; }
            *val_out = mc.out_bits; ASTORE(&p->consume_seq, cseq + 1u, __ATOMIC_RELEASE); return 1;
        }
        par_slot_t *s = &p->slots[(size_t)(cseq & p->mask)]; int rc = 0;
        for (int sp = 0; sp < SPIN_ITERS && (rc = try_take_range_slot(p, cseq, s, val_out, err_out, err_is_ptr_out)) == 0; ++sp) par_pause();
        if (rc == 0) {
            LOCK(&p->mu); if (p->waiters_space > 0) pthread_cond_broadcast(&p->cv_space);
            (void)AADD(&p->waiters_ready, 1, __ATOMIC_SEQ_CST); flick_par_pool_enter_blocking();
            while ((rc = try_take_range_slot(p, cseq, s, val_out, err_out, err_is_ptr_out)) == 0) pthread_cond_wait(&p->cv_ready, &p->mu);
            flick_par_pool_leave_blocking(); (void)ASUB(&p->waiters_ready, 1, __ATOMIC_SEQ_CST); UNLOCK(&p->mu);
        }
        if (rc == 1) { if (((cseq + 1u) & ((p->cap >> 2) - 1u)) == 0u) { __atomic_thread_fence(__ATOMIC_SEQ_CST); pool_wake_space(p, 1); } return 1; }
        if (rc == -1) { pool_wake_space(p, 1); return -1; }
        return 0;
    }
    if (p->num_workers == 0u) {
        uint64_t elem = 0u; int rc = flick_par_iter_next(p->up, &elem, err_out, err_is_ptr_out);
        if (rc <= 0) return rc;
        map_call_ctx_t mc = { p->map_fn, p->map_cl, elem, 0u };
        if (flick_err_try_call(map_call_tramp, &mc, err_out, err_is_ptr_out) != 0) return -1;
        *val_out = mc.out_bits; return 1;
    }
    LOCK(&p->mu);
    for (;;) {
        if (!p->unordered) {
            if (p->upstream_eof && p->consume_seq >= p->eof_seq) { UNLOCK(&p->mu); return 0; }
            par_slot_t *s = &p->slots[(size_t)(p->consume_seq & p->mask)];
            if (s->state == SLOT_READY_OK && s->seq == p->consume_seq) {
                *val_out = s->out_bits; s->state = SLOT_EMPTY; p->ready_ok -= 1u; p->consume_seq += 1u;
                if (p->waiters_space > 0) pthread_cond_signal(&p->cv_space);
                UNLOCK(&p->mu); return 1;
            }
            if (s->state == SLOT_READY_ERR && s->seq == p->consume_seq) {
                *err_out = s->out_bits; *err_is_ptr_out = s->err_is_ptr; s->state = SLOT_EMPTY;
                p->ready_err -= 1u; p->stop = 1; pthread_cond_broadcast(&p->cv_space); UNLOCK(&p->mu); return -1;
            }
            if (ALOAD(&p->active_workers, __ATOMIC_ACQUIRE) == 0u && p->consume_seq >= p->next_seq) { UNLOCK(&p->mu); return 0; }
        } else {
            if (p->ready_err > 0u) {
                for (size_t i = 0u; i < p->cap; ++i) if (p->slots[i].state == SLOT_READY_ERR) {
                    *err_out = p->slots[i].out_bits; *err_is_ptr_out = p->slots[i].err_is_ptr;
                    p->slots[i].state = SLOT_EMPTY; p->ready_err -= 1u; p->stop = 1;
                    pthread_cond_broadcast(&p->cv_space); UNLOCK(&p->mu); return -1;
                }
            }
            if (p->ready_ok > 0u) {
                for (size_t i = 0u; i < p->cap; ++i) if (p->slots[i].state == SLOT_READY_OK) {
                    *val_out = p->slots[i].out_bits; p->slots[i].state = SLOT_EMPTY; p->ready_ok -= 1u; p->consume_seq += 1u;
                    if (p->waiters_space > 0) pthread_cond_signal(&p->cv_space);
                    UNLOCK(&p->mu); return 1;
                }
            }
            if (ALOAD(&p->active_workers, __ATOMIC_ACQUIRE) == 0u) { UNLOCK(&p->mu); return 0; }
        }
        p->waiters_ready += 1; flick_par_pool_enter_blocking(); pthread_cond_wait(&p->cv_ready, &p->mu); flick_par_pool_leave_blocking(); p->waiters_ready -= 1;
    }
}
#endif
