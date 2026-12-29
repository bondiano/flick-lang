/* Concurrent POSIX stream combinators: merge, race, flat_map_par, group_by_key (`par_stream_par.c`). */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_dict.h"
#include "flick_native_effect.h"
#include "flick_par_internal.h"

#ifndef __wasm__
#include <pthread.h>
#include <stdlib.h>

typedef flick_par_stream_t *(*st_fmap_fn)(void *cl, uint64_t elem);
typedef uint64_t (*st_key_fn)(void *cl, uint64_t elem);
typedef uint64_t (*st_pair_fn)(uint64_t a, uint64_t b);

static void par_rel(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) flick_rc_release((flick_header_t *)(uintptr_t)bits);
}
static uint64_t par_ret(uint64_t bits, uint32_t is_ptr) {
    if ((is_ptr & 1u) != 0u && bits != 0u) (void)flick_rc_retain((flick_header_t *)(uintptr_t)bits);
    return bits;
}

typedef struct dyn_env { void *top, *svc, *memo; } dyn_env_t;

static dyn_env_t capture_env(void) {
    dyn_env_t e = { flick_dyn_top_get(), flick_dyn_snapshot_services(), flick_dyn_current_memo() };
    if (e.svc != NULL) (void)flick_rc_retain((flick_header_t *)e.svc);
    if (e.memo != NULL) (void)flick_rc_retain((flick_header_t *)e.memo);
    return e;
}
static void release_env(dyn_env_t *e) {
    if (e->svc != NULL) { flick_rc_release((flick_header_t *)e->svc); e->svc = NULL; }
    if (e->memo != NULL) { flick_rc_release((flick_header_t *)e->memo); e->memo = NULL; }
}

void flick_par_cancel_init(flick_par_cancel_t *c) {
    pthread_mutex_init(&c->mu, NULL); pthread_cond_init(&c->cv, NULL); c->cancelled = 0;
}
void flick_par_cancel_fire(flick_par_cancel_t *c) {
    pthread_mutex_lock(&c->mu); c->cancelled = 1; pthread_cond_broadcast(&c->cv); pthread_mutex_unlock(&c->mu);
}
void flick_par_cancel_destroy(flick_par_cancel_t *c) {
    pthread_cond_destroy(&c->cv); pthread_mutex_destroy(&c->mu);
}

flick_par_stream_t *flick_par_stream_merge(flick_par_stream_t *left, flick_par_stream_t *right) {
    flick_par_stream_t *s = flick_par_stream_alloc(FLICK_ST_MERGE);
    s->src = left; s->src2 = right;
    s->out_is_ptr = left != NULL ? left->out_is_ptr : (right != NULL ? right->out_is_ptr : 0u);
    return s;
}

flick_par_stream_t *flick_par_stream_race(flick_par_stream_t *left, flick_par_stream_t *right) {
    flick_par_stream_t *s = flick_par_stream_alloc(FLICK_ST_RACE);
    s->src = left; s->src2 = right;
    s->out_is_ptr = left != NULL ? left->out_is_ptr : (right != NULL ? right->out_is_ptr : 0u);
    return s;
}

flick_par_stream_t *flick_par_stream_flat_map_par(
    flick_par_stream_t *src, int32_t conc, int32_t buf_sz, void *fn, void *cl, uint32_t out_is_ptr
) {
    flick_par_stream_t *s = flick_par_stream_alloc(FLICK_ST_FLAT_MAP_PAR);
    s->src = src; s->concurrency = conc; s->count_n = buf_sz > 0 ? (int64_t)buf_sz : 16;
    s->fn1 = fn; s->closure_ptr = cl; s->out_is_ptr = out_is_ptr & 1u;
    return s;
}

flick_par_stream_t *flick_par_stream_group_by_key(
    flick_par_stream_t *src, void *key_fn, void *key_cl, uint32_t key_is_ptr, void *pair_fn, uint32_t pair_is_ptr
) {
    flick_par_stream_t *s = flick_par_stream_alloc(FLICK_ST_GROUP_BY_KEY);
    s->src = src; s->fn1 = key_fn; s->closure_ptr = key_cl; s->fn2 = pair_fn;
    s->extra_flags = key_is_ptr & 1u; s->out_is_ptr = pair_is_ptr & 1u;
    return s;
}

typedef struct pump_arg {
    flick_par_stream_t *stream;
    flick_par_queue_t *q;
    flick_par_cancel_t *cancel;
    dyn_env_t env;
    pthread_mutex_t *mu;
    int32_t *remaining;
} pump_arg_t;

static void pump_body(void *raw) {
    pump_arg_t *a = (pump_arg_t *)raw;
    flick_par_iter_t *it = flick_par_iter_open_cancel(a->stream, a->cancel);
    uint64_t eb = 0u; uint32_t ef = 0u; int failed = 0;
    for (;;) {
        if (__atomic_load_n(&a->cancel->cancelled, __ATOMIC_ACQUIRE) != 0) break;
        uint64_t val = 0u;
        int rc = flick_par_stream_iter_next_safe(it, &val, &eb, &ef);
        if (rc == 0) break;
        if (rc < 0) { failed = 1; break; }
        if (!flick_par_queue_offer(a->q, val)) { par_rel(val, a->stream->out_is_ptr); break; }
    }
    flick_par_iter_close(it);
    if (failed) { (void)flick_par_queue_fail(a->q, eb, ef); }
    else {
        pthread_mutex_lock(a->mu); *(a->remaining) -= 1; int last = (*(a->remaining) == 0); pthread_mutex_unlock(a->mu);
        if (last) (void)flick_par_queue_end(a->q);
    }
}

static void *pump_thread(void *raw) {
    pump_arg_t *a = (pump_arg_t *)raw;
    uint64_t eb = 0u; uint32_t ef = 0u;
    if (flick_dyn_try_run_inherited(a->env.top, a->env.svc, a->env.memo, pump_body, a, &eb, &ef) != 0) {
        (void)flick_par_queue_fail(a->q, eb, ef);
    }
    release_env(&a->env);
    flick_rc_release(&a->stream->header);
    flick_rc_release(&a->q->header);
    return NULL;
}

typedef struct merge_st {
    flick_par_queue_t *q;
    flick_par_cancel_t cancel;
    pthread_mutex_t mu;
    int32_t remaining;
    pthread_t th[2];
    pump_arg_t args[2];
} merge_st_t;

typedef struct race_st {
    flick_par_cancel_t cancel;
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int32_t winner, finished, first_rc, first_consumed;
    uint64_t first_val, first_err;
    uint32_t first_ef;
    flick_par_iter_t *win_it;
    pthread_t th[2];
    flick_par_stream_t *streams[2];
    dyn_env_t envs[2];
} race_st_t;

typedef struct race_leg { race_st_t *st; int idx; } race_leg_t;

static void race_body(void *raw) {
    race_leg_t *leg = (race_leg_t *)raw;
    race_st_t *st = leg->st;
    flick_par_iter_t *it = flick_par_iter_open_cancel(st->streams[leg->idx], &st->cancel);
    uint64_t val = 0u, eb = 0u; uint32_t ef = 0u;
    int rc = flick_par_stream_iter_next_safe(it, &val, &eb, &ef);
    pthread_mutex_lock(&st->mu);
    if (st->winner < 0 && rc != 0) {
        st->winner = leg->idx; st->first_rc = rc; st->first_val = val;
        st->first_err = eb; st->first_ef = ef; st->win_it = (rc > 0) ? it : NULL;
        pthread_cond_broadcast(&st->cv); pthread_mutex_unlock(&st->mu);
        flick_par_cancel_fire(&st->cancel);
        if (rc <= 0) flick_par_iter_close(it);
    } else {
        st->finished += 1; pthread_cond_broadcast(&st->cv); pthread_mutex_unlock(&st->mu);
        if (rc > 0) par_rel(val, st->streams[leg->idx]->out_is_ptr);
        if (rc < 0) par_rel(eb, ef);
        flick_par_iter_close(it);
    }
}

static void *race_thread(void *raw) {
    race_leg_t *leg = (race_leg_t *)raw;
    race_st_t *st = leg->st;
    int idx = leg->idx;
    uint64_t eb = 0u; uint32_t ef = 0u;
    if (flick_dyn_try_run_inherited(st->envs[idx].top, st->envs[idx].svc, st->envs[idx].memo, race_body, leg, &eb, &ef) != 0) {
        par_rel(eb, ef);
    }
    release_env(&st->envs[idx]);
    free(leg);
    return NULL;
}

typedef struct fmp_st {
    flick_par_stream_t *node;
    flick_par_queue_t *q;
    flick_par_cancel_t cancel;
    dyn_env_t env;
    pthread_t coord;
    pthread_mutex_t mu;
    pthread_cond_t cv_slot;
    int32_t max_conc, active, failed;
} fmp_st_t;

typedef struct fmp_inner { fmp_st_t *st; flick_par_stream_t *inner; dyn_env_t env; } fmp_inner_t;

static void fmp_inner_body(void *raw) {
    fmp_inner_t *in = (fmp_inner_t *)raw;
    flick_par_iter_t *it = flick_par_iter_open_cancel(in->inner, &in->st->cancel);
    uint64_t eb = 0u; uint32_t ef = 0u;
    for (;;) {
        if (__atomic_load_n(&in->st->cancel.cancelled, __ATOMIC_ACQUIRE) != 0) break;
        uint64_t val = 0u;
        int rc = flick_par_stream_iter_next_safe(it, &val, &eb, &ef);
        if (rc == 0) break;
        if (rc < 0) {
            pthread_mutex_lock(&in->st->mu); in->st->failed = 1; pthread_mutex_unlock(&in->st->mu);
            flick_par_cancel_fire(&in->st->cancel);
            (void)flick_par_queue_fail(in->st->q, eb, ef);
            break;
        }
        if (!flick_par_queue_offer(in->st->q, val)) { par_rel(val, in->inner->out_is_ptr); break; }
    }
    flick_par_iter_close(it);
}

static void *fmp_inner_thread(void *raw) {
    fmp_inner_t *in = (fmp_inner_t *)raw;
    fmp_st_t *st = in->st;
    uint64_t eb = 0u; uint32_t ef = 0u;
    if (flick_dyn_try_run_inherited(in->env.top, in->env.svc, in->env.memo, fmp_inner_body, in, &eb, &ef) != 0) {
        (void)flick_par_queue_fail(st->q, eb, ef);
    }
    release_env(&in->env);
    flick_rc_release(&in->inner->header);
    free(in);
    pthread_mutex_lock(&st->mu); st->active -= 1; pthread_cond_broadcast(&st->cv_slot); pthread_mutex_unlock(&st->mu);
    return NULL;
}

typedef struct fmp_call_ctx { st_fmap_fn fn; void *cl; uint64_t elem; flick_par_stream_t *out; } fmp_call_ctx_t;
static void fmp_call_tramp(void *raw) { fmp_call_ctx_t *c = (fmp_call_ctx_t *)raw; c->out = c->fn(c->cl, c->elem); }

static void fmp_coord_body(void *raw) {
    fmp_st_t *st = (fmp_st_t *)raw;
    flick_par_iter_t *up = flick_par_iter_open_cancel(st->node->src, &st->cancel);
    uint64_t eb = 0u; uint32_t ef = 0u;
    for (;;) {
        if (__atomic_load_n(&st->cancel.cancelled, __ATOMIC_ACQUIRE) != 0) break;
        uint64_t elem = 0u;
        int rc = flick_par_stream_iter_next_safe(up, &elem, &eb, &ef);
        if (rc == 0) break;
        if (rc < 0) { flick_par_cancel_fire(&st->cancel); (void)flick_par_queue_fail(st->q, eb, ef); break; }
        pthread_mutex_lock(&st->mu);
        while (st->max_conc > 0 && st->active >= st->max_conc && !st->failed && !st->cancel.cancelled) {
            pthread_cond_wait(&st->cv_slot, &st->mu);
        }
        if (st->failed || st->cancel.cancelled) {
            pthread_mutex_unlock(&st->mu); par_rel(elem, st->node->src->out_is_ptr); break;
        }
        st->active += 1;
        pthread_mutex_unlock(&st->mu);
        fmp_call_ctx_t cc = { (st_fmap_fn)(uintptr_t)st->node->fn1, st->node->closure_ptr, elem, NULL };
        if (flick_err_try_call(fmp_call_tramp, &cc, &eb, &ef) != 0 || cc.out == NULL) {
            pthread_mutex_lock(&st->mu); st->active -= 1; st->failed = 1; pthread_cond_broadcast(&st->cv_slot); pthread_mutex_unlock(&st->mu);
            flick_par_cancel_fire(&st->cancel);
            if (eb != 0u || ef != 0u) (void)flick_par_queue_fail(st->q, eb, ef);
            break;
        }
        fmp_inner_t *in = (fmp_inner_t *)calloc(1u, sizeof(fmp_inner_t));
        if (in == NULL) abort();
        in->st = st; in->inner = cc.out; in->env = capture_env();
        pthread_t th;
        if (pthread_create(&th, NULL, fmp_inner_thread, in) == 0) pthread_detach(th);
        else fmp_inner_thread(in);
    }
    flick_par_iter_close(up);
    pthread_mutex_lock(&st->mu); while (st->active > 0) pthread_cond_wait(&st->cv_slot, &st->mu); pthread_mutex_unlock(&st->mu);
    (void)flick_par_queue_end(st->q);
}

static void *fmp_coord_thread(void *raw) {
    fmp_st_t *st = (fmp_st_t *)raw;
    uint64_t eb = 0u; uint32_t ef = 0u;
    if (flick_dyn_try_run_inherited(st->env.top, st->env.svc, st->env.memo, fmp_coord_body, st, &eb, &ef) != 0) {
        (void)flick_par_queue_fail(st->q, eb, ef);
    }
    release_env(&st->env);
    return NULL;
}

typedef struct gbk_entry { uint64_t key; flick_par_queue_t *q; } gbk_entry_t;
typedef struct gbk_st {
    flick_par_stream_t *node;
    flick_par_queue_t *outer_q;
    flick_par_cancel_t cancel;
    dyn_env_t env;
    pthread_t th;
} gbk_st_t;

typedef struct key_ctx { st_key_fn fn; void *cl; uint64_t elem, out; } key_ctx_t;
static void key_tramp(void *raw) { key_ctx_t *c = (key_ctx_t *)raw; c->out = c->fn(c->cl, c->elem); }

static int keys_equal(uint64_t a, uint64_t b, uint32_t is_ptr) {
    if ((is_ptr & 1u) == 0u) return a == b;
    if (a == b) return 1;
    if (a == 0u || b == 0u) return 0;
    return flick_val_deep_eq((const flick_header_t *)(uintptr_t)a, (const flick_header_t *)(uintptr_t)b) != 0;
}

static void gbk_body(void *raw) {
    gbk_st_t *st = (gbk_st_t *)raw;
    flick_par_stream_t *n = st->node;
    flick_par_iter_t *up = flick_par_iter_open_cancel(n->src, &st->cancel);
    gbk_entry_t *entries = NULL; size_t len = 0u, cap = 0u;
    uint64_t eb = 0u; uint32_t ef = 0u; int failed = 0;
    for (;;) {
        if (__atomic_load_n(&st->cancel.cancelled, __ATOMIC_ACQUIRE) != 0) break;
        uint64_t elem = 0u;
        int rc = flick_par_stream_iter_next_safe(up, &elem, &eb, &ef);
        if (rc == 0) break;
        if (rc < 0) { failed = 1; break; }
        key_ctx_t kc = { (st_key_fn)(uintptr_t)n->fn1, n->closure_ptr, par_ret(elem, n->src->out_is_ptr), 0u };
        if (flick_err_try_call(key_tramp, &kc, &eb, &ef) != 0) { par_rel(elem, n->src->out_is_ptr); failed = 1; break; }
        uint64_t key = kc.out;
        flick_par_queue_t *gq = NULL;
        for (size_t i = 0u; i < len; ++i) {
            if (keys_equal(entries[i].key, key, n->extra_flags)) { gq = entries[i].q; break; }
        }
        if (gq == NULL) {
            gq = flick_par_queue_unbounded(n->src->out_is_ptr);
            if (len >= cap) { cap = cap == 0u ? 8u : cap * 2u; entries = (gbk_entry_t *)realloc(entries, cap * sizeof(gbk_entry_t)); if (entries == NULL) abort(); }
            entries[len].key = par_ret(key, n->extra_flags);
            entries[len].q = (flick_par_queue_t *)flick_rc_retain(&gq->header);
            len += 1u;
            uint64_t pair = ((st_pair_fn)(uintptr_t)n->fn2)(key, (uint64_t)(uintptr_t)flick_par_stream_from_queue(gq));
            if (!flick_par_queue_offer(st->outer_q, pair)) par_rel(pair, n->out_is_ptr);
        } else { par_rel(key, n->extra_flags); }
        if (!flick_par_queue_offer(gq, elem)) par_rel(elem, n->src->out_is_ptr);
    }
    flick_par_iter_close(up);
    for (size_t i = 0u; i < len; ++i) {
        if (failed) (void)flick_par_queue_fail(entries[i].q, par_ret(eb, ef), ef);
        else (void)flick_par_queue_end(entries[i].q);
        par_rel(entries[i].key, n->extra_flags);
        flick_rc_release(&entries[i].q->header);
    }
    free(entries);
    if (failed) (void)flick_par_queue_fail(st->outer_q, eb, ef);
    else (void)flick_par_queue_end(st->outer_q);
}

static void *gbk_thread(void *raw) {
    gbk_st_t *st = (gbk_st_t *)raw;
    uint64_t eb = 0u; uint32_t ef = 0u;
    if (flick_dyn_try_run_inherited(st->env.top, st->env.svc, st->env.memo, gbk_body, st, &eb, &ef) != 0) {
        (void)flick_par_queue_fail(st->outer_q, eb, ef);
    }
    release_env(&st->env);
    return NULL;
}

void flick_par_stream_par_open(flick_par_iter_t *it) {
    flick_rc_enable_mt();
    flick_par_stream_t *n = it->node;
    if (n->kind == FLICK_ST_MERGE) {
        merge_st_t *m = (merge_st_t *)calloc(1u, sizeof(merge_st_t));
        if (m == NULL) abort();
        m->q = flick_par_queue_unbounded(n->out_is_ptr);
        flick_par_cancel_init(&m->cancel); pthread_mutex_init(&m->mu, NULL); m->remaining = 2;
        flick_par_stream_t *srcs[2] = { n->src, n->src2 };
        for (int i = 0; i < 2; ++i) {
            m->args[i].stream = (flick_par_stream_t *)flick_rc_retain(&srcs[i]->header);
            m->args[i].q = (flick_par_queue_t *)flick_rc_retain(&m->q->header);
            m->args[i].cancel = &m->cancel; m->args[i].env = capture_env();
            m->args[i].mu = &m->mu; m->args[i].remaining = &m->remaining;
            if (pthread_create(&m->th[i], NULL, pump_thread, &m->args[i]) != 0) abort();
        }
        it->ext = m;
    } else if (n->kind == FLICK_ST_RACE) {
        race_st_t *r = (race_st_t *)calloc(1u, sizeof(race_st_t));
        if (r == NULL) abort();
        flick_par_cancel_init(&r->cancel); pthread_mutex_init(&r->mu, NULL); pthread_cond_init(&r->cv, NULL);
        r->winner = -1; r->streams[0] = n->src; r->streams[1] = n->src2;
        for (int i = 0; i < 2; ++i) {
            r->envs[i] = capture_env();
            race_leg_t *leg = (race_leg_t *)malloc(sizeof(race_leg_t));
            if (leg == NULL) abort();
            leg->st = r; leg->idx = i;
            if (pthread_create(&r->th[i], NULL, race_thread, leg) != 0) abort();
        }
        it->ext = r;
    } else if (n->kind == FLICK_ST_FLAT_MAP_PAR) {
        fmp_st_t *f = (fmp_st_t *)calloc(1u, sizeof(fmp_st_t));
        if (f == NULL) abort();
        f->node = n; f->q = flick_par_queue_bounded((int32_t)(n->count_n > 0 ? n->count_n : 16), n->out_is_ptr);
        flick_par_cancel_init(&f->cancel); pthread_mutex_init(&f->mu, NULL); pthread_cond_init(&f->cv_slot, NULL);
        f->max_conc = n->concurrency; f->env = capture_env();
        if (pthread_create(&f->coord, NULL, fmp_coord_thread, f) != 0) abort();
        it->ext = f;
    } else if (n->kind == FLICK_ST_GROUP_BY_KEY) {
        gbk_st_t *g = (gbk_st_t *)calloc(1u, sizeof(gbk_st_t));
        if (g == NULL) abort();
        g->node = n; g->outer_q = flick_par_queue_unbounded(n->out_is_ptr);
        flick_par_cancel_init(&g->cancel); g->env = capture_env();
        if (pthread_create(&g->th, NULL, gbk_thread, g) != 0) abort();
        it->ext = g;
    }
}

static int take_q(flick_par_queue_t *q, uint64_t *v, uint64_t *e, uint32_t *ef) {
    size_t got = flick_par_queue_take_batch(q, v, 1u, e, ef);
    return got == 0u ? 0 : (got == (size_t)-1 ? -1 : 1);
}

int flick_par_stream_par_next(
    flick_par_iter_t *it, uint64_t *val_out, uint64_t *err_out, uint32_t *err_is_ptr_out
) {
    flick_par_stream_t *n = it->node;
    if (n->kind == FLICK_ST_MERGE) return take_q(((merge_st_t *)it->ext)->q, val_out, err_out, err_is_ptr_out);
    if (n->kind == FLICK_ST_FLAT_MAP_PAR) return take_q(((fmp_st_t *)it->ext)->q, val_out, err_out, err_is_ptr_out);
    if (n->kind == FLICK_ST_GROUP_BY_KEY) return take_q(((gbk_st_t *)it->ext)->outer_q, val_out, err_out, err_is_ptr_out);
    if (n->kind == FLICK_ST_RACE) {
        race_st_t *r = (race_st_t *)it->ext;
        if (!r->first_consumed) {
            pthread_mutex_lock(&r->mu);
            while (r->winner < 0 && r->finished < 2) pthread_cond_wait(&r->cv, &r->mu);
            int w = r->winner, rc = r->first_rc;
            uint64_t fv = r->first_val, fe = r->first_err; uint32_t fef = r->first_ef;
            pthread_mutex_unlock(&r->mu);
            r->first_consumed = 1;
            if (w < 0) return 0;
            if (rc < 0) { *err_out = fe; *err_is_ptr_out = fef; return -1; }
            *val_out = fv; return 1;
        }
        return r->win_it != NULL ? flick_par_stream_iter_next_safe(r->win_it, val_out, err_out, err_is_ptr_out) : 0;
    }
    return 0;
}

void flick_par_stream_par_close(flick_par_iter_t *it) {
    flick_par_stream_t *n = it->node;
    if (it->ext == NULL) return;
    if (n->kind == FLICK_ST_MERGE) {
        merge_st_t *m = (merge_st_t *)it->ext;
        flick_par_cancel_fire(&m->cancel); (void)flick_par_queue_shutdown(m->q);
        for (int i = 0; i < 2; ++i) (void)pthread_join(m->th[i], NULL);
        flick_rc_release(&m->q->header); pthread_mutex_destroy(&m->mu); flick_par_cancel_destroy(&m->cancel); free(m);
    } else if (n->kind == FLICK_ST_RACE) {
        race_st_t *r = (race_st_t *)it->ext;
        flick_par_cancel_fire(&r->cancel);
        for (int i = 0; i < 2; ++i) (void)pthread_join(r->th[i], NULL);
        if (r->win_it != NULL) { flick_par_iter_close(r->win_it); r->win_it = NULL; }
        pthread_cond_destroy(&r->cv); pthread_mutex_destroy(&r->mu); flick_par_cancel_destroy(&r->cancel); free(r);
    } else if (n->kind == FLICK_ST_FLAT_MAP_PAR) {
        fmp_st_t *f = (fmp_st_t *)it->ext;
        flick_par_cancel_fire(&f->cancel); (void)flick_par_queue_shutdown(f->q);
        pthread_mutex_lock(&f->mu); pthread_cond_broadcast(&f->cv_slot); pthread_mutex_unlock(&f->mu);
        (void)pthread_join(f->coord, NULL);
        flick_rc_release(&f->q->header); pthread_cond_destroy(&f->cv_slot); pthread_mutex_destroy(&f->mu);
        flick_par_cancel_destroy(&f->cancel); free(f);
    } else if (n->kind == FLICK_ST_GROUP_BY_KEY) {
        gbk_st_t *g = (gbk_st_t *)it->ext;
        flick_par_cancel_fire(&g->cancel); (void)flick_par_queue_shutdown(g->outer_q);
        (void)pthread_join(g->th, NULL);
        flick_rc_release(&g->outer_q->header); flick_par_cancel_destroy(&g->cancel); free(g);
    }
    it->ext = NULL;
}
#endif
