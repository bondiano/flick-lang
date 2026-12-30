/* POSIX bounded-concurrency parallel stream worker pool & caller-assisted ring (#2540, #2570). */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_par_internal.h"
#include "flick_par_pool.h"

#ifndef __wasm__
#include <errno.h>
#include <pthread.h>
#include <stdlib.h>
#include <time.h>

#define MA __ATOMIC_ACQUIRE
#define MR __ATOMIC_RELEASE
#define MS __ATOMIC_SEQ_CST
#define MX __ATOMIC_RELAXED
#define MAR __ATOMIC_ACQ_REL
#define ALOAD(p, m) __atomic_load_n((p), (m))
#define ASTORE(p, v, m) __atomic_store_n((p), (v), (m))
#define AADD(p, v, m) __atomic_add_fetch((p), (v), (m))
#define ASUB(p, v, m) __atomic_sub_fetch((p), (v), (m))
#define ACAS(p, e, d, w, s, f) __atomic_compare_exchange_n((p), (e), (d), (w), (s), (f))
#define LOCK(m) pthread_mutex_lock(m)
#define UNLOCK(m) pthread_mutex_unlock(m)
#define CSIG(c) pthread_cond_signal(c)
#define CBCAST(c) pthread_cond_broadcast(c)
#define CWAIT(c, m) pthread_cond_wait((c), (m))
#define BLK_IN() flick_par_pool_enter_blocking()
#define BLK_OUT() flick_par_pool_leave_blocking()
#define RCREL(b) flick_rc_release((flick_header_t *)(uintptr_t)(b))

enum { ST_EMPTY = 0u, ST_CLAIM = 1u, ST_OK = 2u, ST_ERR = 3u, RANGE_BATCH = 32u, SPIN_ITERS = 512 };
typedef struct par_slot { uint64_t seq, out_bits; uint32_t err_is_ptr, state; } par_slot_t;

struct flick_par_pool {
    flick_par_iter_t *up; flick_par_map_fn map_fn; void *map_cl;
    void *parent_dyn, *svc_ctx, *memo_map, *owner_scope;
    uint32_t out_is_ptr, seq_err_is_ptr; int32_t unordered, is_range; int64_t range_lo; uint64_t range_total;
    size_t num_workers, max_workers, cap, mask, active_workers, unreaped, ready_ok, ready_err, extra_helpers;
    par_slot_t *slots;
    pthread_mutex_t mu, pull_mu; pthread_cond_t cv_space, cv_ready, cv_done;
    char pad_n[64];
    uint64_t next_seq;
    char pad_c[64];
    uint64_t consume_seq, local_consume, eof_seq, min_err_seq, seq_err_bits;
    int32_t upstream_eof, cancelled, stop, closed, waiting_done, waiters_ready, waiters_space, seq_err_pending;
};

static size_t pool_dispatch_workers(flick_par_pool_t *p, size_t want, int allow_spawn);

typedef struct map_call_ctx { flick_par_map_fn fn; void *cl; uint64_t in_bits, out_bits; } map_call_ctx_t;
static void map_call_tramp(void *raw) { map_call_ctx_t *c = (map_call_ctx_t *)raw; c->out_bits = c->fn(c->cl, c->in_bits); }

typedef struct seq_batch_ctx { flick_par_pool_t *p; uint64_t *dst; size_t max_n, got; } seq_batch_ctx_t;
static void seq_batch_tramp(void *raw) {
    seq_batch_ctx_t *c = (seq_batch_ctx_t *)raw;
    flick_par_pool_t *p = c->p;
    uint64_t cseq = p->local_consume, end = p->range_total;
    while (c->got < c->max_n && cseq < end) {
        uint64_t elem = (uint64_t)(uint32_t)(int32_t)(p->range_lo + (int64_t)cseq);
        c->dst[c->got++] = p->map_fn(p->map_cl, elem);
        p->local_consume = ++cseq;
    }
}

static void par_pause(void) {
#if defined(__x86_64__) || defined(__i386__)
    __builtin_ia32_pause();
#endif
}
static void pool_wake_ready(flick_par_pool_t *p) {
    if (ALOAD(&p->waiters_ready, MS) > 0) { LOCK(&p->mu); CSIG(&p->cv_ready); UNLOCK(&p->mu); }
}
static void pool_wake_space(flick_par_pool_t *p, int bc) {
    if (ALOAD(&p->waiters_space, MS) > 0) { LOCK(&p->mu); if (bc) CBCAST(&p->cv_space); else CSIG(&p->cv_space); UNLOCK(&p->mu); }
}
static void pool_record_err(flick_par_pool_t *p, size_t idx, uint64_t seq, uint64_t err, uint32_t is_ptr) {
    p->slots[idx].seq = seq; p->slots[idx].out_bits = err; p->slots[idx].err_is_ptr = is_ptr;
    ASTORE(&p->slots[idx].state, ST_ERR, MS);
    p->ready_err += 1u; ASTORE(&p->cancelled, 1, MR);
    if (seq < ALOAD(&p->min_err_seq, MX)) ASTORE(&p->min_err_seq, seq, MR);
    CBCAST(&p->cv_ready); CBCAST(&p->cv_space);
}
static int try_claim_range_batch(flick_par_pool_t *p, uint64_t *s0, uint64_t *s1) {
    uint64_t max_b = (p->range_total < (uint64_t)p->max_workers * (uint64_t)RANGE_BATCH) ? 1u : (uint64_t)RANGE_BATCH;
    for (;;) {
        if (ALOAD(&p->stop, MA) != 0) return -2;
        uint64_t next = ALOAD(&p->next_seq, MX);
        if (next >= p->range_total) return -1;
        if (ALOAD(&p->cancelled, MA) != 0 && next > ALOAD(&p->min_err_seq, MA)) return -2;
        uint64_t cons = ALOAD(&p->consume_seq, MA);
        if (next - cons >= (uint64_t)p->cap) return 0;
        uint64_t avail = (uint64_t)p->cap - (next - cons), rem = p->range_total - next, take = max_b;
        if (take > avail) take = avail;
        if (take > rem) take = rem;
        if (ACAS(&p->next_seq, &next, next + take, 1, MAR, MX)) { *s0 = next; *s1 = next + take; return 1; }
    }
}

typedef struct range_worker_ctx {
    flick_par_pool_t *p; volatile uint64_t cur_seq; volatile size_t cur_idx; volatile int in_map;
} range_worker_ctx_t;

static void par_worker_range_body(void *raw) {
    range_worker_ctx_t *rcx = (range_worker_ctx_t *)raw;
    flick_par_pool_t *p = rcx->p;
    for (;;) {
        uint64_t seq0 = 0u, seq1 = 0u; int rc = 0;
        for (int s = 0; s < SPIN_ITERS && (rc = try_claim_range_batch(p, &seq0, &seq1)) == 0; ++s) par_pause();
        if (rc == 0) {
            LOCK(&p->mu); (void)AADD(&p->waiters_space, 1, MS); BLK_IN();
            while ((rc = try_claim_range_batch(p, &seq0, &seq1)) == 0) CWAIT(&p->cv_space, &p->mu);
            BLK_OUT(); (void)ASUB(&p->waiters_space, 1, MS); UNLOCK(&p->mu);
        }
        if (rc == -1) { ASTORE(&p->eof_seq, p->range_total, MR); ASTORE(&p->upstream_eof, 1, MS); break; }
        if (rc < 0) break;
        for (uint64_t seq = seq0; seq < seq1; ++seq) {
            if (ALOAD(&p->stop, MA) != 0) return;
            if (ALOAD(&p->cancelled, MA) != 0 && seq > ALOAD(&p->min_err_seq, MA)) return;
            uint64_t elem = (uint64_t)(uint32_t)(int32_t)(p->range_lo + (int64_t)seq);
            size_t idx = (size_t)(seq & p->mask);
            rcx->cur_seq = seq; rcx->cur_idx = idx; rcx->in_map = 1;
            uint64_t out_bits = p->map_fn(p->map_cl, elem);
            rcx->in_map = 0;
            p->slots[idx].seq = seq; p->slots[idx].out_bits = out_bits; p->slots[idx].err_is_ptr = 0u;
            ASTORE(&p->slots[idx].state, ST_OK, MR);
        }
        __atomic_thread_fence(MS);
        if (ALOAD(&p->waiters_ready, MX) > 0) pool_wake_ready(p);
    }
}

static void par_worker_run_job(void *raw) {
    flick_par_pool_t *p = (flick_par_pool_t *)raw;
    if (p->is_range && !p->unordered) {
        range_worker_ctx_t rcx = { p, 0u, 0u, 0 }; uint64_t eb = 0u; uint32_t ep = 0u;
        if (flick_dyn_try_run_inherited(p->parent_dyn, p->svc_ctx, p->memo_map, par_worker_range_body, &rcx, &eb, &ep) != 0) {
            if (rcx.in_map) { LOCK(&p->mu); pool_record_err(p, rcx.cur_idx, rcx.cur_seq, eb, ep); UNLOCK(&p->mu); }
        }
        (void)ASUB(&p->active_workers, 1u, MS); pool_wake_ready(p); pool_wake_space(p, 1);
    } else {
        for (;;) {
            size_t slot_idx = 0u; uint64_t seq = 0u;
            LOCK(&p->pull_mu); LOCK(&p->mu);
            for (;;) {
                if (p->stop || p->upstream_eof || (p->cancelled && (p->unordered || p->next_seq > p->min_err_seq))) {
                    (void)ASUB(&p->active_workers, 1u, MS); CBCAST(&p->cv_ready); UNLOCK(&p->mu); UNLOCK(&p->pull_mu); goto finish;
                }
                if (!p->unordered) {
                    if (p->next_seq - p->consume_seq < (uint64_t)p->cap) {
                        seq = p->next_seq++; slot_idx = (size_t)(seq & p->mask);
                        p->slots[slot_idx].seq = seq; p->slots[slot_idx].state = ST_CLAIM; break;
                    }
                } else {
                    size_t found = p->cap;
                    for (size_t i = 0u; i < p->cap; ++i) if (p->slots[i].state == ST_EMPTY) { found = i; break; }
                    if (found < p->cap) { seq = p->next_seq++; slot_idx = found; p->slots[slot_idx].seq = seq; p->slots[slot_idx].state = ST_CLAIM; break; }
                }
                p->waiters_space += 1; BLK_IN(); CWAIT(&p->cv_space, &p->mu); BLK_OUT(); p->waiters_space -= 1;
            }
            UNLOCK(&p->mu);
            uint64_t elem = 0u, up_err = 0u; uint32_t up_ep = 0u;
            int up_rc = flick_par_iter_next(p->up, &elem, &up_err, &up_ep);
            UNLOCK(&p->pull_mu);
            if (up_rc == 0) {
                LOCK(&p->mu); p->slots[slot_idx].state = ST_EMPTY;
                if (!p->upstream_eof || seq < p->eof_seq) { p->upstream_eof = 1; p->eof_seq = seq; }
                (void)ASUB(&p->active_workers, 1u, MS); CBCAST(&p->cv_ready); CBCAST(&p->cv_space); UNLOCK(&p->mu); break;
            }
            if (up_rc < 0) { LOCK(&p->mu); pool_record_err(p, slot_idx, seq, up_err, up_ep); UNLOCK(&p->mu); continue; }
            map_call_ctx_t mc = { p->map_fn, p->map_cl, elem, 0u }; uint64_t eb = 0u; uint32_t ep = 0u;
            int32_t failed = flick_dyn_try_run_inherited(p->parent_dyn, p->svc_ctx, p->memo_map, map_call_tramp, &mc, &eb, &ep);
            LOCK(&p->mu);
            if (failed != 0) pool_record_err(p, slot_idx, seq, eb, ep);
            else {
                p->slots[slot_idx].out_bits = mc.out_bits; p->slots[slot_idx].err_is_ptr = 0u;
                p->slots[slot_idx].state = ST_OK; p->ready_ok += 1u;
                if (p->waiters_ready > 0) CSIG(&p->cv_ready);
            }
            UNLOCK(&p->mu);
        }
    }
finish:
    flick_rc_flush_tls_stats();
    LOCK(&p->mu); p->unreaped -= 1u;
    if (p->unreaped == 0u && p->waiting_done) CSIG(&p->cv_done);
    UNLOCK(&p->mu);
}

static size_t pool_dispatch_workers(flick_par_pool_t *p, size_t want, int allow_spawn) {
    size_t got = 0u;
    for (size_t k = 0u; k < want; ++k) {
        if (ALOAD(&p->stop, MA) != 0) break;
        (void)AADD(&p->active_workers, 1u, MS);
        LOCK(&p->mu); p->unreaped += 1u; UNLOCK(&p->mu);
        if (!flick_par_worker_spawn_one(par_worker_run_job, p, allow_spawn)) {
            (void)ASUB(&p->active_workers, 1u, MS); LOCK(&p->mu); p->unreaped -= 1u; UNLOCK(&p->mu); break;
        }
        got += 1u;
    }
    return got;
}

flick_par_pool_t *flick_par_pool_open(flick_par_stream_t *node) {
    flick_rc_enable_mt();
    uint32_t host_budget = flick_par_pool_worker_budget();
    int32_t w = node->concurrency <= 0 ? (int32_t)host_budget : node->concurrency;
    if (w > (int32_t)host_budget) w = (int32_t)host_budget;
    if (w < 1) w = 1;
    int is_range = (node->src != NULL && node->src->kind == FLICK_ST_RANGE);
    size_t cap = is_range ? 512u : 8u, min_cap = is_range ? (size_t)w * (size_t)RANGE_BATCH : (size_t)w * 2u;
    while (cap < min_cap) cap <<= 1u;
    flick_par_pool_t *p = (flick_par_pool_t *)calloc(1u, sizeof(flick_par_pool_t));
    if (p == NULL) abort();
    p->up = flick_par_iter_open(node->src); p->map_fn = node->map_fn; p->map_cl = node->closure_ptr;
    p->parent_dyn = flick_dyn_top_get(); p->svc_ctx = flick_dyn_snapshot_services();
    p->memo_map = flick_dyn_current_memo(); p->owner_scope = flick_par_scope_current();
    p->out_is_ptr = node->out_is_ptr; p->unordered = node->unordered;
    if (is_range) {
        p->is_range = 1; p->range_lo = (int64_t)node->src->lo;
        p->range_total = node->src->lo <= node->src->hi ? (uint64_t)((int64_t)node->src->hi - (int64_t)node->src->lo) + 1u : 0u;
        if (!p->unordered && p->range_total < (uint64_t)w) w = (int32_t)p->range_total;
    }
    p->max_workers = w > 0 ? (size_t)w : 1u;
    p->cap = cap; p->mask = cap - 1u; p->min_err_seq = UINT64_MAX; p->eof_seq = UINT64_MAX;
    p->slots = (par_slot_t *)calloc(p->cap, sizeof(par_slot_t));
    if (p->slots == NULL) abort();
    pthread_mutex_init(&p->mu, NULL); pthread_mutex_init(&p->pull_mu, NULL);
    pthread_cond_init(&p->cv_space, NULL); pthread_cond_init(&p->cv_ready, NULL); pthread_cond_init(&p->cv_done, NULL);
    if (w <= 1) { p->num_workers = 0u; }
    else if (p->is_range && !p->unordered) {
        size_t w0 = (w > 2) ? 2u : (size_t)w;
        p->extra_helpers = (size_t)w - w0;
        p->num_workers = pool_dispatch_workers(p, w0, 1);
    } else { p->num_workers = pool_dispatch_workers(p, (size_t)w, 1); }
    return p;
}

void flick_par_pool_close(flick_par_pool_t *p) {
    if (p == NULL) return;
    if (!p->closed) {
        LOCK(&p->mu); ASTORE(&p->stop, 1, MS);
        if (p->waiters_space > 0) CBCAST(&p->cv_space);
        if (p->waiters_ready > 0) CBCAST(&p->cv_ready);
        while (p->unreaped > 0u) {
            p->waiting_done = 1; UNLOCK(&p->mu);
            if (flick_par_pool_help_one()) { LOCK(&p->mu); continue; }
            LOCK(&p->mu);
            if (p->unreaped == 0u) break;
            BLK_IN(); CWAIT(&p->cv_done, &p->mu); BLK_OUT();
        }
        UNLOCK(&p->mu); p->closed = 1;
    }
    if (p->svc_ctx != NULL) { flick_rc_release((flick_header_t *)p->svc_ctx); p->svc_ctx = NULL; }
    if (p->memo_map != NULL) { flick_rc_release((flick_header_t *)p->memo_map); p->memo_map = NULL; }
    for (size_t i = 0u; i < p->cap; ++i) {
        if (p->slots[i].state == ST_OK && p->out_is_ptr != 0u && p->slots[i].out_bits != 0u) RCREL(p->slots[i].out_bits);
        else if (p->slots[i].state == ST_ERR && p->slots[i].err_is_ptr != 0u && p->slots[i].out_bits != 0u) RCREL(p->slots[i].out_bits);
        p->slots[i].state = ST_EMPTY;
    }
    if (p->seq_err_pending && p->seq_err_is_ptr != 0u && p->seq_err_bits != 0u) { RCREL(p->seq_err_bits); p->seq_err_pending = 0; }
    flick_par_iter_close(p->up);
    pthread_cond_destroy(&p->cv_done); pthread_cond_destroy(&p->cv_ready); pthread_cond_destroy(&p->cv_space);
    pthread_mutex_destroy(&p->pull_mu); pthread_mutex_destroy(&p->mu);
    free(p->slots); free(p);
}

static int probe_range_slot(flick_par_pool_t *p, uint64_t cseq, par_slot_t *s) {
    uint32_t st = ALOAD(&s->state, MA);
    if (st == ST_OK && s->seq == cseq) return 1;
    if (st == ST_ERR && s->seq == cseq) return -1;
    if (ALOAD(&p->active_workers, MA) == 0u && cseq >= ALOAD(&p->next_seq, MA)) return 2;
    return 0;
}

static void dispatch_extra_helpers(flick_par_pool_t *p, size_t want) {
    if (want > p->extra_helpers) want = p->extra_helpers;
    if (want == 0u || ALOAD(&p->stop, MA) != 0 || ALOAD(&p->cancelled, MA) != 0) return;
    size_t added = pool_dispatch_workers(p, want, 1);
    p->extra_helpers -= added; p->num_workers += added;
}

size_t flick_par_pool_next_batch(
    flick_par_pool_t *p, uint64_t *dst, size_t max_n, uint64_t *err_out, uint32_t *ep_out
) {
    if (max_n == 0u) return 0u;
    if (p->is_range && !p->unordered) {
        uint64_t cseq = p->local_consume;
        if (cseq >= p->range_total) return 0u;
        if (p->num_workers == 0u) {
            if (p->seq_err_pending) {
                *err_out = p->seq_err_bits; *ep_out = p->seq_err_is_ptr;
                p->seq_err_pending = 0; ASTORE(&p->stop, 1, MS); return (size_t)-1;
            }
            seq_batch_ctx_t sc = { p, dst, max_n, 0u }; uint64_t eb = 0u; uint32_t ep = 0u;
            if (flick_err_try_call(seq_batch_tramp, &sc, &eb, &ep) != 0) {
                if (sc.got > 0u) { p->seq_err_pending = 1; p->seq_err_bits = eb; p->seq_err_is_ptr = ep; return sc.got; }
                *err_out = eb; *ep_out = ep; ASTORE(&p->stop, 1, MS); return (size_t)-1;
            }
            return sc.got;
        }
        par_slot_t *s0 = &p->slots[(size_t)(cseq & p->mask)]; int rc = 0;
        for (int sp = 0; sp < SPIN_ITERS && (rc = probe_range_slot(p, cseq, s0)) == 0; ++sp) par_pause();
        if (rc == 0) {
            ASTORE(&p->consume_seq, cseq, MR); __atomic_thread_fence(MS); pool_wake_space(p, 1);
            if (p->extra_helpers > 0u && cseq > 0u && (p->range_total - cseq) > 128u) dispatch_extra_helpers(p, p->num_workers);
            LOCK(&p->mu); (void)AADD(&p->waiters_ready, 1, MS); BLK_IN();
            while ((rc = probe_range_slot(p, cseq, s0)) == 0) {
                if (p->extra_helpers > 0u) {
                    struct timespec ts; clock_gettime(CLOCK_REALTIME, &ts); ts.tv_nsec += 10000000L;
                    if (ts.tv_nsec >= 1000000000L) { ts.tv_sec += 1; ts.tv_nsec -= 1000000000L; }
                    if (pthread_cond_timedwait(&p->cv_ready, &p->mu, &ts) == ETIMEDOUT) {
                        BLK_OUT(); (void)ASUB(&p->waiters_ready, 1, MS); UNLOCK(&p->mu);
                        dispatch_extra_helpers(p, p->extra_helpers);
                        LOCK(&p->mu); (void)AADD(&p->waiters_ready, 1, MS); BLK_IN();
                    }
                } else { CWAIT(&p->cv_ready, &p->mu); }
            }
            BLK_OUT(); (void)ASUB(&p->waiters_ready, 1, MS); UNLOCK(&p->mu);
        }
        if (rc == -1) {
            *err_out = s0->out_bits; *ep_out = s0->err_is_ptr; ASTORE(&s0->state, ST_EMPTY, MR);
            ASTORE(&p->stop, 1, MS); pool_wake_space(p, 1); return (size_t)-1;
        }
        if (rc != 1) return 0u;
        size_t got = 0u;
        while (got < max_n && cseq < p->range_total) {
            par_slot_t *s = &p->slots[(size_t)(cseq & p->mask)];
            if (ALOAD(&s->state, MA) != ST_OK || s->seq != cseq) break;
            dst[got++] = s->out_bits; ASTORE(&s->state, ST_EMPTY, MR); cseq += 1u;
        }
        p->local_consume = cseq; ASTORE(&p->consume_seq, cseq, MR); __atomic_thread_fence(MS);
        if (ALOAD(&p->waiters_space, MX) > 0) pool_wake_space(p, 1);
        return got;
    }
    uint64_t val = 0u; int rc = flick_par_pool_next(p, &val, err_out, ep_out);
    if (rc < 0) return (size_t)-1;
    if (rc == 0) return 0u;
    dst[0] = val; return 1u;
}

int flick_par_pool_next(flick_par_pool_t *p, uint64_t *val_out, uint64_t *err_out, uint32_t *ep_out) {
    if (p->is_range && !p->unordered) {
        size_t got = flick_par_pool_next_batch(p, val_out, 1u, err_out, ep_out);
        return got == (size_t)-1 ? -1 : (got > 0u ? 1 : 0);
    }
    if (p->num_workers == 0u) {
        uint64_t elem = 0u; int rc = flick_par_iter_next(p->up, &elem, err_out, ep_out);
        if (rc <= 0) return rc;
        map_call_ctx_t mc = { p->map_fn, p->map_cl, elem, 0u };
        if (flick_err_try_call(map_call_tramp, &mc, err_out, ep_out) != 0) return -1;
        *val_out = mc.out_bits; return 1;
    }
    LOCK(&p->mu);
    for (;;) {
        if (!p->unordered) {
            if (p->upstream_eof && p->consume_seq >= p->eof_seq) { UNLOCK(&p->mu); return 0; }
            par_slot_t *s = &p->slots[(size_t)(p->consume_seq & p->mask)];
            if (s->state == ST_OK && s->seq == p->consume_seq) {
                *val_out = s->out_bits; s->state = ST_EMPTY; p->ready_ok -= 1u; p->consume_seq += 1u;
                if (p->waiters_space > 0) CSIG(&p->cv_space);
                UNLOCK(&p->mu); return 1;
            }
            if (s->state == ST_ERR && s->seq == p->consume_seq) {
                *err_out = s->out_bits; *ep_out = s->err_is_ptr; s->state = ST_EMPTY;
                p->ready_err -= 1u; p->stop = 1; CBCAST(&p->cv_space); UNLOCK(&p->mu); return -1;
            }
            if (ALOAD(&p->active_workers, MA) == 0u && p->consume_seq >= p->next_seq) { UNLOCK(&p->mu); return 0; }
        } else {
            for (size_t i = 0u; p->ready_err > 0u && i < p->cap; ++i) if (p->slots[i].state == ST_ERR) {
                *err_out = p->slots[i].out_bits; *ep_out = p->slots[i].err_is_ptr;
                p->slots[i].state = ST_EMPTY; p->ready_err -= 1u; p->stop = 1; CBCAST(&p->cv_space); UNLOCK(&p->mu); return -1;
            }
            for (size_t i = 0u; p->ready_ok > 0u && i < p->cap; ++i) if (p->slots[i].state == ST_OK) {
                *val_out = p->slots[i].out_bits; p->slots[i].state = ST_EMPTY; p->ready_ok -= 1u; p->consume_seq += 1u;
                if (p->waiters_space > 0) CSIG(&p->cv_space);
                UNLOCK(&p->mu); return 1;
            }
            if (ALOAD(&p->active_workers, MA) == 0u) { UNLOCK(&p->mu); return 0; }
        }
        p->waiters_ready += 1; BLK_IN(); CWAIT(&p->cv_ready, &p->mu); BLK_OUT(); p->waiters_ready -= 1;
    }
}
#endif
