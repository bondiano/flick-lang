/*
 * POSIX `Layer`, `Context`, and `MemoMap` runtime (`par_layer.c`).
 *
 * Implements scoped memoized layer construction, parallel/sequential merges,
 * nested `provide` memo sharing, and LIFO scope release matching `runtime/src/rt/layer.ts`.
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_dict.h"
#include "flick_native_effect.h"
#include "flick_native_posix.h"
#include "flick_par_internal.h"
#include "flick_par_pool.h"

#ifndef __wasm__
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

/* ---------------- MemoMap ---------------- */

typedef struct memo_entry {
    void *layer_key;
    int32_t built;
    int32_t failed;
    void *ctx;
    uint64_t err_bits;
    uint32_t err_flags;
    pthread_cond_t cv;
    struct memo_entry *next;
} memo_entry_t;

typedef struct flick_memo_map {
    flick_header_t header;
    struct flick_memo_map *parent;
    pthread_mutex_t mu;
    memo_entry_t *head;
} flick_memo_map_t;

static void drop_memo_map(flick_header_t *hdr) {
    flick_memo_map_t *m = (flick_memo_map_t *)hdr;
    for (memo_entry_t *cur = m->head; cur != NULL; ) {
        memo_entry_t *next = cur->next;
        if (cur->ctx != NULL) flick_rc_release((flick_header_t *)cur->ctx);
        if (cur->failed && (cur->err_flags & FLICK_ERR_PTR_BIT) != 0u && cur->err_bits != 0u) {
            flick_rc_release((flick_header_t *)(uintptr_t)cur->err_bits);
        }
        pthread_cond_destroy(&cur->cv);
        free(cur);
        cur = next;
    }
    if (m->parent != NULL) flick_rc_release(&m->parent->header);
    pthread_mutex_destroy(&m->mu);
}

void *flick_memo_fork(void *parent_raw) {
    flick_rc_enable_mt();
    flick_memo_map_t *m = (flick_memo_map_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_memo_map_t), (uint16_t)FLICK_TAG_FOREIGN, drop_memo_map);
    if (m == NULL) abort();
    m->parent = (flick_memo_map_t *)parent_raw;
    if (m->parent != NULL) (void)flick_rc_retain(&m->parent->header);
    pthread_mutex_init(&m->mu, NULL);
    m->head = NULL;
    return m;
}

void *flick_memo_make(void) { return flick_memo_fork(NULL); }

void *flick_memo_current(void) {
    void *outer = flick_dyn_current_memo();
    void *forked = flick_memo_fork(outer);
    if (outer != NULL) flick_rc_release((flick_header_t *)outer);
    return forked;
}

/* ---------------- Layer AST & Builder ---------------- */

enum {
    FLICK_LYR_EMPTY = 0,
    FLICK_LYR_SUCCEED = 1,
    FLICK_LYR_SUCCEED_CTX = 2,
    FLICK_LYR_SYNC = 3,
    FLICK_LYR_SYNC_CTX = 4,
    FLICK_LYR_EFFECT = 5,
    FLICK_LYR_EFFECT_CTX = 6,
    FLICK_LYR_EFFECT_DISCARD = 7,
    FLICK_LYR_SUSPEND = 8,
    FLICK_LYR_UNWRAP = 9,
    FLICK_LYR_MERGE = 10,
    FLICK_LYR_PROVIDE = 11,
    FLICK_LYR_FRESH = 12,
    FLICK_LYR_FLAT_MAP = 13,
    FLICK_LYR_TAP = 14,
    FLICK_LYR_OR_DIE = 15,
    FLICK_LYR_CATCH = 16,
    FLICK_LYR_UPDATE = 17,
    FLICK_LYR_FROM_BUILD = 18
};

typedef struct flick_layer {
    flick_header_t header;
    int32_t kind;
    int32_t flag;
    flick_header_t *a;
    flick_header_t *b;
    flick_header_t *c;
} flick_layer_t;

static void drop_layer(flick_header_t *hdr) {
    flick_layer_t *l = (flick_layer_t *)hdr;
    if (l->a != NULL) flick_rc_release(l->a);
    if (l->b != NULL) flick_rc_release(l->b);
    if (l->c != NULL) flick_rc_release(l->c);
}

static flick_layer_t *alloc_layer(int32_t kind, int32_t flag, void *a, void *b, void *c) {
    flick_layer_t *l = (flick_layer_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_layer_t), (uint16_t)FLICK_TAG_FOREIGN, drop_layer);
    if (l == NULL) abort();
    l->kind = kind;
    l->flag = flag;
    l->a = (flick_header_t *)a;
    l->b = (flick_header_t *)b;
    l->c = (flick_header_t *)c;
    return l;
}

void *flick_layer_empty(void) { return alloc_layer(FLICK_LYR_EMPTY, 0, NULL, NULL, NULL); }
void *flick_layer_succeed(void *tag, void *impl) { return alloc_layer(FLICK_LYR_SUCCEED, 0, tag, impl, NULL); }
void *flick_layer_succeed_context(void *ctx) { return alloc_layer(FLICK_LYR_SUCCEED_CTX, 0, ctx, NULL, NULL); }
void *flick_layer_sync(void *tag, void *fn_cl) { return alloc_layer(FLICK_LYR_SYNC, 0, tag, fn_cl, NULL); }
void *flick_layer_sync_context(void *fn_cl) { return alloc_layer(FLICK_LYR_SYNC_CTX, 0, fn_cl, NULL, NULL); }
void *flick_layer_effect(void *tag, void *eff_cl) { return alloc_layer(FLICK_LYR_EFFECT, 0, tag, eff_cl, NULL); }
void *flick_layer_effect_context(void *eff_cl) { return alloc_layer(FLICK_LYR_EFFECT_CTX, 0, eff_cl, NULL, NULL); }
void *flick_layer_effect_discard(void *eff_cl) { return alloc_layer(FLICK_LYR_EFFECT_DISCARD, 0, eff_cl, NULL, NULL); }
void *flick_layer_suspend(void *fn_cl) { return alloc_layer(FLICK_LYR_SUSPEND, 0, fn_cl, NULL, NULL); }
void *flick_layer_unwrap(void *eff_cl) { return alloc_layer(FLICK_LYR_UNWRAP, 0, eff_cl, NULL, NULL); }
void *flick_layer_merge(void *a, void *b) { return alloc_layer(FLICK_LYR_MERGE, 0, a, b, NULL); }
void *flick_layer_provide(void *deps, void *inner, int32_t keep_deps) {
    return alloc_layer(FLICK_LYR_PROVIDE, keep_deps, deps, inner, NULL);
}
void *flick_layer_fresh(void *inner) { return alloc_layer(FLICK_LYR_FRESH, 0, inner, NULL, NULL); }
void *flick_layer_flat_map(void *fn_cl, void *inner) { return alloc_layer(FLICK_LYR_FLAT_MAP, 0, fn_cl, inner, NULL); }
void *flick_layer_tap(void *fn_cl, void *inner) { return alloc_layer(FLICK_LYR_TAP, 0, fn_cl, inner, NULL); }
void *flick_layer_or_die(void *inner) { return alloc_layer(FLICK_LYR_OR_DIE, 0, inner, NULL, NULL); }
void *flick_layer_catch(void *fn_cl, void *inner) { return alloc_layer(FLICK_LYR_CATCH, 0, fn_cl, inner, NULL); }
void *flick_layer_update_service(void *tag, void *fn_cl, void *inner) {
    return alloc_layer(FLICK_LYR_UPDATE, 0, tag, fn_cl, inner);
}
void *flick_layer_from_build(void *fn_cl, int32_t memoize) {
    return alloc_layer(FLICK_LYR_FROM_BUILD, memoize, fn_cl, NULL, NULL);
}

void *flick_layer_merge_all(void *first, void *rest_arr) {
    void *acc = first;
    flick_array_t *arr = (flick_array_t *)rest_arr;
    if (arr != NULL) {
        for (uint32_t i = 0u; i < arr->len; ++i) {
            void *el = flick_array_load_ptr_retained(arr, i);
            acc = flick_layer_merge(acc, el);
        }
        flick_rc_release(&arr->header);
    }
    return acc;
}

static struct {
    flick_header_t header;
    int32_t tag;
    int32_t val;
} g_layer_unit_box = {
    { 1u, (uint16_t)FLICK_TAG_BOX, (uint16_t)FLICK_FLAG_STATIC, 32u, 0u, NULL },
    0,
    0
};

static void *build_layer_raw(flick_layer_t *l, flick_memo_map_t *memo);
static void *build_layer_memoized(flick_layer_t *l, flick_memo_map_t *memo);

typedef struct layer_build_ctx {
    flick_layer_t *layer;
    flick_memo_map_t *memo;
    void *out;
} layer_build_ctx_t;

static void build_layer_raw_tramp(void *raw) {
    layer_build_ctx_t *c = (layer_build_ctx_t *)raw;
    c->out = build_layer_raw(c->layer, c->memo);
}

static void build_layer_memo_tramp(void *raw) {
    layer_build_ctx_t *c = (layer_build_ctx_t *)raw;
    c->out = build_layer_memoized(c->layer, c->memo);
}

static void *build_layer_memoized(flick_layer_t *l, flick_memo_map_t *memo) {
    if (l == NULL) return flick_svc_ctx_empty();
    if (l->kind == FLICK_LYR_EMPTY || l->kind == FLICK_LYR_SUCCEED
        || l->kind == FLICK_LYR_SUCCEED_CTX || l->kind == FLICK_LYR_FRESH
        || (l->kind == FLICK_LYR_FROM_BUILD && l->flag == 0)) {
        return build_layer_raw(l, memo);
    }
    for (flick_memo_map_t *m = memo; m != NULL; m = m->parent) {
        pthread_mutex_lock(&m->mu);
        for (memo_entry_t *e = m->head; e != NULL; e = e->next) {
            if (e->layer_key == (void *)l) {
                if (!e->built) {
                    flick_par_pool_enter_blocking();
                    while (!e->built) { pthread_cond_wait(&e->cv, &m->mu); }
                    flick_par_pool_leave_blocking();
                }
                int32_t failed = e->failed;
                void *ctx = e->ctx;
                uint64_t eb = e->err_bits;
                uint32_t ef = e->err_flags;
                if (!failed && ctx != NULL) (void)flick_rc_retain((flick_header_t *)ctx);
                if (failed && (ef & FLICK_ERR_PTR_BIT) != 0u && eb != 0u) {
                    (void)flick_rc_retain((flick_header_t *)(uintptr_t)eb);
                }
                pthread_mutex_unlock(&m->mu);
                if (failed) flick_err_throw(eb, ef);
                return ctx != NULL ? ctx : flick_svc_ctx_empty();
            }
        }
        pthread_mutex_unlock(&m->mu);
    }
    memo_entry_t *ent = (memo_entry_t *)calloc(1u, sizeof(memo_entry_t));
    if (ent == NULL) abort();
    ent->layer_key = (void *)l;
    pthread_cond_init(&ent->cv, NULL);
    pthread_mutex_lock(&memo->mu);
    ent->next = memo->head;
    memo->head = ent;
    pthread_mutex_unlock(&memo->mu);

    layer_build_ctx_t bctx = { l, memo, NULL };
    uint64_t eb = 0u;
    uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(build_layer_raw_tramp, &bctx, &eb, &ef);

    pthread_mutex_lock(&memo->mu);
    ent->built = 1;
    ent->failed = failed;
    if (failed == 0) {
        ent->ctx = bctx.out;
        if (ent->ctx != NULL) (void)flick_rc_retain((flick_header_t *)ent->ctx);
    } else {
        ent->err_bits = eb;
        ent->err_flags = ef;
        if ((ef & FLICK_ERR_PTR_BIT) != 0u && eb != 0u) {
            (void)flick_rc_retain((flick_header_t *)(uintptr_t)eb);
        }
    }
    pthread_cond_broadcast(&ent->cv);
    pthread_mutex_unlock(&memo->mu);

    if (failed != 0) flick_err_throw(eb, ef);
    return bctx.out != NULL ? bctx.out : flick_svc_ctx_empty();
}

static void *build_layer_raw(flick_layer_t *l, flick_memo_map_t *memo) {
    if (l == NULL) return flick_svc_ctx_empty();
    switch (l->kind) {
    case FLICK_LYR_EMPTY:
        return flick_svc_ctx_empty();
    case FLICK_LYR_SUCCEED:
        return flick_svc_ctx_single(l->a, l->b);
    case FLICK_LYR_SUCCEED_CTX:
        if (l->a != NULL) (void)flick_rc_retain(l->a);
        return l->a != NULL ? (void *)l->a : flick_svc_ctx_empty();
    case FLICK_LYR_SYNC: {
        void *impl = flick_dyn_call_unary1(l->b, &g_layer_unit_box);
        void *c = flick_svc_ctx_single(l->a, impl);
        if (impl != NULL) flick_rc_release((flick_header_t *)impl);
        return c;
    }
    case FLICK_LYR_SYNC_CTX:
        return flick_dyn_call_unary1(l->a, &g_layer_unit_box);
    case FLICK_LYR_EFFECT: {
        void *impl = flick_dyn_call_thunk0(l->b);
        void *c = flick_svc_ctx_single(l->a, impl);
        if (impl != NULL) flick_rc_release((flick_header_t *)impl);
        return c;
    }
    case FLICK_LYR_EFFECT_CTX:
        return flick_dyn_call_thunk0(l->a);
    case FLICK_LYR_EFFECT_DISCARD: {
        void *v = flick_dyn_call_thunk0(l->a);
        if (v != NULL) flick_rc_release((flick_header_t *)v);
        return flick_svc_ctx_empty();
    }
    case FLICK_LYR_SUSPEND: {
        flick_layer_t *sub = (flick_layer_t *)flick_dyn_call_unary1(l->a, &g_layer_unit_box);
        void *c = build_layer_memoized(sub, memo);
        if (sub != NULL) flick_rc_release(&sub->header);
        return c;
    }
    case FLICK_LYR_UNWRAP: {
        flick_layer_t *sub = (flick_layer_t *)flick_dyn_call_thunk0(l->a);
        void *c = build_layer_memoized(sub, memo);
        if (sub != NULL) flick_rc_release(&sub->header);
        return c;
    }
    case FLICK_LYR_MERGE: {
        void *ca = build_layer_memoized((flick_layer_t *)l->a, memo);
        void *cb = build_layer_memoized((flick_layer_t *)l->b, memo);
        void *m = flick_svc_ctx_merge(ca, cb);
        flick_rc_release((flick_header_t *)ca);
        flick_rc_release((flick_header_t *)cb);
        return m;
    }
    case FLICK_LYR_PROVIDE: {
        void *deps = build_layer_memoized((flick_layer_t *)l->a, memo);
        layer_build_ctx_t bctx = { (flick_layer_t *)l->b, memo, NULL };
        (void)flick_dyn_run_with_services(deps, memo, build_layer_memo_tramp, &bctx);
        if (l->flag != 0) {
            void *m = flick_svc_ctx_merge(deps, bctx.out);
            flick_rc_release((flick_header_t *)deps);
            if (bctx.out != NULL) flick_rc_release((flick_header_t *)bctx.out);
            return m;
        }
        flick_rc_release((flick_header_t *)deps);
        return bctx.out != NULL ? bctx.out : flick_svc_ctx_empty();
    }
    case FLICK_LYR_FRESH: {
        flick_memo_map_t *fresh_memo = (flick_memo_map_t *)flick_memo_make();
        void *c = build_layer_raw((flick_layer_t *)l->a, fresh_memo);
        flick_rc_release(&fresh_memo->header);
        return c;
    }
    case FLICK_LYR_FLAT_MAP: {
        void *c1 = build_layer_memoized((flick_layer_t *)l->b, memo);
        flick_layer_t *next = (flick_layer_t *)flick_dyn_call_unary1(l->a, c1);
        void *c2 = build_layer_memoized(next, memo);
        if (next != NULL) flick_rc_release(&next->header);
        return c2;
    }
    case FLICK_LYR_TAP: {
        void *c = build_layer_memoized((flick_layer_t *)l->b, memo);
        (void)flick_rc_retain((flick_header_t *)c);
        void *res = flick_dyn_call_unary1(l->a, c);
        if (res != NULL) flick_rc_release((flick_header_t *)res);
        return c;
    }
    case FLICK_LYR_OR_DIE: {
        layer_build_ctx_t bctx = { (flick_layer_t *)l->a, memo, NULL };
        uint64_t eb = 0u; uint32_t ef = 0u;
        int32_t failed = flick_err_try_call(build_layer_memo_tramp, &bctx, &eb, &ef);
        if (failed != 0) {
            if ((ef & (FLICK_ERR_DIE_BIT | FLICK_ERR_INT_BIT | FLICK_ERR_ABORT_BIT)) == 0u) {
                ef |= FLICK_ERR_DIE_BIT;
            }
            flick_err_throw(eb, ef);
        }
        return bctx.out != NULL ? bctx.out : flick_svc_ctx_empty();
    }
    case FLICK_LYR_CATCH: {
        layer_build_ctx_t bctx = { (flick_layer_t *)l->b, memo, NULL };
        uint64_t eb = 0u; uint32_t ef = 0u;
        int32_t failed = flick_err_try_call(build_layer_memo_tramp, &bctx, &eb, &ef);
        if (failed == 0) return bctx.out != NULL ? bctx.out : flick_svc_ctx_empty();
        if ((ef & FLICK_ERR_NON_TYPED_MASK) != 0u) flick_err_throw(eb, ef);
        flick_layer_t *fb = (flick_layer_t *)flick_dyn_call_unary1(l->a, (void *)(uintptr_t)eb);
        void *c = build_layer_memoized(fb, memo);
        if (fb != NULL) flick_rc_release(&fb->header);
        return c;
    }
    case FLICK_LYR_UPDATE: {
        void *snap = flick_dyn_snapshot_services();
        void *old_impl = flick_svc_ctx_lookup_utf16(snap, l->a);
        if (snap != NULL) flick_rc_release((flick_header_t *)snap);
        void *new_impl = flick_dyn_call_unary1(l->b, old_impl);
        void *ov = flick_svc_ctx_single(l->a, new_impl);
        if (new_impl != NULL) flick_rc_release((flick_header_t *)new_impl);
        layer_build_ctx_t bctx = { (flick_layer_t *)l->c, memo, NULL };
        (void)flick_dyn_run_with_services(ov, memo, build_layer_memo_tramp, &bctx);
        flick_rc_release((flick_header_t *)ov);
        return bctx.out != NULL ? bctx.out : flick_svc_ctx_empty();
    }
    case FLICK_LYR_FROM_BUILD: {
        (void)flick_rc_retain(&memo->header);
        return flick_dyn_call_unary1(l->a, memo);
    }
    default:
        return flick_svc_ctx_empty();
    }
}

void *flick_layer_build_with_memo(void *memo_raw, void *layer_raw) {
    flick_memo_map_t *memo = (flick_memo_map_t *)memo_raw;
    flick_layer_t *l = (flick_layer_t *)layer_raw;
    void *c = build_layer_memoized(l, memo);
    if (memo != NULL) flick_rc_release(&memo->header);
    if (l != NULL) flick_rc_release(&l->header);
    return c;
}

void *flick_layer_build(void *layer_raw) {
    void *memo = flick_memo_current();
    return flick_layer_build_with_memo(memo, layer_raw);
}

typedef struct layer_run_ctx {
    flick_header_t header;
    flick_layer_t *layer;
    void *body_cl;
    void *caller_scope;
    void *out;
} layer_run_ctx_t;

typedef struct layer_body_svc_ctx {
    void *built;
    flick_memo_map_t *memo;
    layer_run_ctx_t *rc;
} layer_body_svc_ctx_t;

static void layer_body_invoke(void *raw) {
    layer_run_ctx_t *rc = (layer_run_ctx_t *)raw;
    rc->out = flick_dyn_call_unary1(rc->body_cl, &g_layer_unit_box);
}

static void layer_body_call_tramp(void *raw) {
    layer_run_ctx_t *rc = (layer_run_ctx_t *)raw;
    void *prev_scope = flick_par_scope_swap(rc->caller_scope);
    uint64_t eb = 0u;
    uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(layer_body_invoke, rc, &eb, &ef);
    (void)flick_par_scope_swap(prev_scope);
    if (failed != 0) {
        flick_err_throw(eb, ef);
    }
}

static void layer_run_with_svc_tramp(void *raw) {
    layer_body_svc_ctx_t *sc = (layer_body_svc_ctx_t *)raw;
    (void)flick_dyn_run_with_services(sc->built, sc->memo, layer_body_call_tramp, sc->rc);
}

static void layer_scope_body(void *cl_ptr, void *scope_ptr, void *out_slot) {
    (void)scope_ptr;
    (void)out_slot;
    layer_run_ctx_t *rc = (layer_run_ctx_t *)cl_ptr;
    flick_memo_map_t *memo = (flick_memo_map_t *)flick_memo_current();
    layer_build_ctx_t bctx = { rc->layer, memo, NULL };
    uint64_t beb = 0u; uint32_t bef = 0u;
    (void)flick_dyn_run_with_services(NULL, memo, build_layer_memo_tramp, &bctx);
    void *built = bctx.out != NULL ? bctx.out : flick_svc_ctx_empty();
    layer_body_svc_ctx_t sc = { built, memo, rc };
    int32_t failed = flick_err_try_call(layer_run_with_svc_tramp, &sc, &beb, &bef);
    flick_rc_release((flick_header_t *)built);
    flick_rc_release(&memo->header);
    if (failed != 0) {
        flick_err_throw(beb, bef);
    }
}

static void layer_run_scope_tramp(void *raw) {
    layer_run_ctx_t *rc = (layer_run_ctx_t *)raw;
    flick_par_scope_run(layer_scope_body, rc, NULL);
}

void *flick_layer_run(void *layer_raw, void *body_cl) {
    layer_run_ctx_t rc;
    rc.header.rc = 1u;
    rc.header.tag = (uint16_t)FLICK_TAG_FOREIGN;
    rc.header.flags = (uint16_t)FLICK_FLAG_STATIC;
    rc.header.size = (uint32_t)sizeof(layer_run_ctx_t);
    rc.header.arena_gen = 0u;
    rc.header.drop = NULL;
    rc.layer = (flick_layer_t *)layer_raw;
    rc.body_cl = body_cl;
    rc.caller_scope = flick_par_scope_current();
    rc.out = NULL;

    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(layer_run_scope_tramp, &rc, &eb, &ef);
    if (layer_raw != NULL) flick_rc_release((flick_header_t *)layer_raw);
    if (body_cl != NULL) flick_rc_release((flick_header_t *)body_cl);
    if (failed != 0) {
        flick_err_throw(eb, ef);
    }
    return rc.out;
}

#endif /* !__wasm__ */
