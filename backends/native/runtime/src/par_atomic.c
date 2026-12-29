/*
 * Thread-safe atomic record fields (`Atomic.*`, `storage.atomic`) and
 * versioned publication references (`AtomicRef.*`, `storage.publication.rc`).
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_native.h"
#include "flick_native_par.h"
#include "flick_native_ext.h"
#include "flick_native_effect.h"

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef __wasm__
#include <pthread.h>
#endif

/* ---------------- Scalar Width Helpers (`Atomic.fl` codes 0..8) ---------------- */

static uint64_t atomic_width_mask(int32_t code) {
    switch (code) {
    case 0: return UINT64_C(1);
    case 2: case 5: return UINT64_C(0xFF);
    case 3: case 6: return UINT64_C(0xFFFF);
    case 1: case 7: return UINT64_C(0xFFFFFFFF);
    default: return ~UINT64_C(0);
    }
}

static uint64_t atomic_norm(int32_t code, uint64_t raw) {
    return raw & atomic_width_mask(code);
}

typedef struct box_i8  { flick_header_t h; int32_t tag; uint8_t  v; } box_i8_t;
typedef struct box_i16 { flick_header_t h; int32_t tag; uint16_t v; } box_i16_t;
typedef struct box_i32 { flick_header_t h; int32_t tag; uint32_t v; } box_i32_t;
typedef struct box_i64 { flick_header_t h; int32_t tag; uint64_t v; } box_i64_t;

uint64_t flick_atomic_unbox_scalar(int32_t code, const void *boxed) {
    if (boxed == NULL) return 0u;
    switch (code) {
    case 0: return ((const box_i8_t *)boxed)->v != 0u ? 1u : 0u;
    case 2: case 5: return (uint64_t)((const box_i8_t *)boxed)->v;
    case 3: case 6: return (uint64_t)((const box_i16_t *)boxed)->v;
    case 1: case 7: return (uint64_t)((const box_i32_t *)boxed)->v;
    default: return ((const box_i64_t *)boxed)->v;
    }
}

void *flick_atomic_box_scalar(int32_t code, uint64_t raw) {
    uint64_t v = atomic_norm(code, raw);
    switch (code) {
    case 0: case 2: case 5: {
        box_i8_t *b = (box_i8_t *)flick_rc_alloc((uint32_t)sizeof(box_i8_t), FLICK_TAG_BOX, NULL);
        if (b == NULL) abort();
        b->tag = 0; b->v = (uint8_t)v;
        return b;
    }
    case 3: case 6: {
        box_i16_t *b = (box_i16_t *)flick_rc_alloc((uint32_t)sizeof(box_i16_t), FLICK_TAG_BOX, NULL);
        if (b == NULL) abort();
        b->tag = 0; b->v = (uint16_t)v;
        return b;
    }
    case 1: case 7: {
        box_i32_t *b = (box_i32_t *)flick_rc_alloc((uint32_t)sizeof(box_i32_t), FLICK_TAG_BOX, NULL);
        if (b == NULL) abort();
        b->tag = 0; b->v = (uint32_t)v;
        return b;
    }
    default: {
        box_i64_t *b = (box_i64_t *)flick_rc_alloc((uint32_t)sizeof(box_i64_t), FLICK_TAG_BOX, NULL);
        if (b == NULL) abort();
        b->tag = 0; b->v = v;
        return b;
    }
    }
}

/* ---------------- Atomic Storage Records (`{ atomic x : Int }`) ---------------- */

typedef struct flick_atomic_rec {
    flick_header_t header;
    uint32_t count;
    uint32_t ptr_mask;
    const char *const *labels;
    uint64_t slots[];
} flick_atomic_rec_t;

static void drop_atomic_rec(flick_header_t *hdr) {
    flick_atomic_rec_t *r = (flick_atomic_rec_t *)hdr;
    for (uint32_t i = 0u; i < r->count; ++i) {
        if (i < 32u && (r->ptr_mask & (1u << i)) != 0u && r->slots[i] != 0u) {
            flick_rc_release((flick_header_t *)(uintptr_t)r->slots[i]);
            r->slots[i] = 0u;
        }
    }
}

void *flick_atomic_rec_new(uint32_t count, uint32_t ptr_mask, const char *const *labels) {
    flick_rc_enable_mt();
    uint32_t sz = (uint32_t)(sizeof(flick_atomic_rec_t) + (size_t)count * sizeof(uint64_t));
    flick_atomic_rec_t *r = (flick_atomic_rec_t *)flick_rc_alloc(sz, FLICK_TAG_FOREIGN, drop_atomic_rec);
    if (r == NULL) abort();
    r->count = count;
    r->ptr_mask = ptr_mask;
    r->labels = labels;
    for (uint32_t i = 0u; i < count; ++i) r->slots[i] = 0u;
    return r;
}

uint64_t *flick_atomic_rec_slot_ptr(void *rec_ptr, uint32_t idx) {
    flick_atomic_rec_t *r = (flick_atomic_rec_t *)rec_ptr;
    if (r == NULL || idx >= r->count) abort();
    return &r->slots[idx];
}

static uint64_t *find_atomic_slot(void *rec_ptr, const void *label_u16) {
    flick_atomic_rec_t *r = (flick_atomic_rec_t *)rec_ptr;
    const flick_utf16_t *u = (const flick_utf16_t *)label_u16;
    if (r == NULL || u == NULL || r->labels == NULL) abort();
    for (uint32_t i = 0u; i < r->count; ++i) {
        const char *name = r->labels[i];
        if (name == NULL) continue;
        size_t slen = strlen(name);
        if (slen != (size_t)u->len) continue;
        size_t k = 0u;
        while (k < slen && u->units[k] == (uint16_t)(unsigned char)name[k]) ++k;
        if (k == slen) return &r->slots[i];
    }
    abort();
}

uint64_t flick_atomic_field_load(int32_t code, const void *label_u16, void *rec_ptr) {
    uint64_t *slot = find_atomic_slot(rec_ptr, label_u16);
    uint64_t v = __atomic_load_n(slot, __ATOMIC_SEQ_CST);
    return atomic_norm(code, v);
}

void flick_atomic_field_store(int32_t code, const void *label_u16, uint64_t val, void *rec_ptr) {
    uint64_t *slot = find_atomic_slot(rec_ptr, label_u16);
    __atomic_store_n(slot, atomic_norm(code, val), __ATOMIC_SEQ_CST);
}

uint64_t flick_atomic_field_swap(int32_t code, const void *label_u16, uint64_t val, void *rec_ptr) {
    uint64_t *slot = find_atomic_slot(rec_ptr, label_u16);
    uint64_t prev = __atomic_exchange_n(slot, atomic_norm(code, val), __ATOMIC_SEQ_CST);
    return atomic_norm(code, prev);
}

uint64_t flick_atomic_field_fetch_add(
    int32_t code, const void *label_u16, uint64_t delta, int32_t is_sub, void *rec_ptr
) {
    uint64_t *slot = find_atomic_slot(rec_ptr, label_u16);
    uint64_t mask = atomic_width_mask(code);
    uint64_t cur = __atomic_load_n(slot, __ATOMIC_SEQ_CST);
    for (;;) {
        uint64_t norm_cur = cur & mask;
        uint64_t next = (is_sub ? (norm_cur - delta) : (norm_cur + delta)) & mask;
        if (__atomic_compare_exchange_n(slot, &cur, next, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) {
            return norm_cur;
        }
    }
}

int32_t flick_atomic_field_cas(
    int32_t code, const void *label_u16, uint64_t expected, uint64_t desired,
    void *rec_ptr, uint64_t *prev_out
) {
    uint64_t *slot = find_atomic_slot(rec_ptr, label_u16);
    uint64_t mask = atomic_width_mask(code);
    uint64_t exp_norm = expected & mask;
    uint64_t des_norm = desired & mask;
    uint64_t cur = __atomic_load_n(slot, __ATOMIC_SEQ_CST);
    for (;;) {
        uint64_t norm_cur = cur & mask;
        if (norm_cur != exp_norm) {
            if (prev_out != NULL) *prev_out = norm_cur;
            return 0;
        }
        if (__atomic_compare_exchange_n(slot, &cur, des_norm, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) {
            if (prev_out != NULL) *prev_out = norm_cur;
            return 1;
        }
    }
}

/* ---------------- Versioned `AtomicRef` (`storage.publication.rc`) ---------------- */

static uint64_t g_next_atomic_ref_id = 0u;

typedef struct flick_atomic_snap {
    flick_header_t header;
    uint64_t ref_id;
    int64_t version;
    void *val_ptr;
} flick_atomic_snap_t;

typedef struct flick_atomic_ref {
    flick_header_t header;
#ifndef __wasm__
    pthread_mutex_t mu;
#endif
    uint64_t ref_id;
    flick_atomic_snap_t *cur;
} flick_atomic_ref_t;

static void drop_atomic_snap(flick_header_t *hdr) {
    flick_atomic_snap_t *s = (flick_atomic_snap_t *)hdr;
    if (s->val_ptr != NULL) {
        flick_rc_release((flick_header_t *)s->val_ptr);
        s->val_ptr = NULL;
    }
}

static void drop_atomic_ref(flick_header_t *hdr) {
    flick_atomic_ref_t *r = (flick_atomic_ref_t *)hdr;
    if (r->cur != NULL) {
        flick_rc_release(&r->cur->header);
        r->cur = NULL;
    }
#ifndef __wasm__
    pthread_mutex_destroy(&r->mu);
#endif
}

static flick_atomic_snap_t *alloc_snap(uint64_t ref_id, int64_t version, void *val_ptr) {
    flick_atomic_snap_t *s = (flick_atomic_snap_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_atomic_snap_t), FLICK_TAG_FOREIGN, drop_atomic_snap);
    if (s == NULL) abort();
    s->ref_id = ref_id;
    s->version = version;
    s->val_ptr = val_ptr;
    return s;
}

void *flick_atomic_ref_make(void *init_ptr) {
    flick_rc_enable_mt();
    flick_atomic_ref_t *r = (flick_atomic_ref_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_atomic_ref_t), FLICK_TAG_FOREIGN, drop_atomic_ref);
    if (r == NULL) abort();
#ifndef __wasm__
    pthread_mutex_init(&r->mu, NULL);
#endif
    r->ref_id = __atomic_add_fetch(&g_next_atomic_ref_id, 1u, __ATOMIC_SEQ_CST);
    r->cur = alloc_snap(r->ref_id, 0, init_ptr);
    return r;
}

void *flick_atomic_ref_load(void *ref_ptr) {
    flick_atomic_ref_t *r = (flick_atomic_ref_t *)ref_ptr;
    if (r == NULL) abort();
#ifndef __wasm__
    pthread_mutex_lock(&r->mu);
#endif
    flick_atomic_snap_t *s = r->cur;
    (void)flick_rc_retain(&s->header);
#ifndef __wasm__
    pthread_mutex_unlock(&r->mu);
#endif
    return s;
}

void *flick_atomic_ref_value(const void *snap_ptr) {
    const flick_atomic_snap_t *s = (const flick_atomic_snap_t *)snap_ptr;
    if (s == NULL) return NULL;
    if (s->val_ptr != NULL) (void)flick_rc_retain((flick_header_t *)s->val_ptr);
    return s->val_ptr;
}

int64_t flick_atomic_ref_version(const void *snap_ptr) {
    const flick_atomic_snap_t *s = (const flick_atomic_snap_t *)snap_ptr;
    return s != NULL ? s->version : 0;
}

int32_t flick_atomic_ref_same_pub(const void *a_ptr, const void *b_ptr) {
    const flick_atomic_snap_t *a = (const flick_atomic_snap_t *)a_ptr;
    const flick_atomic_snap_t *b = (const flick_atomic_snap_t *)b_ptr;
    return (a != NULL && b != NULL && a->ref_id == b->ref_id && a->version == b->version) ? 1 : 0;
}

void *flick_atomic_ref_store(void *next_ptr, void *ref_ptr) {
    flick_atomic_ref_t *r = (flick_atomic_ref_t *)ref_ptr;
    if (r == NULL) abort();
#ifndef __wasm__
    pthread_mutex_lock(&r->mu);
#endif
    flick_atomic_snap_t *old = r->cur;
    flick_atomic_snap_t *ns = alloc_snap(r->ref_id, old->version + 1, next_ptr);
    r->cur = ns;
    (void)flick_rc_retain(&ns->header);
#ifndef __wasm__
    pthread_mutex_unlock(&r->mu);
#endif
    flick_rc_release(&old->header);
    return ns;
}

void *flick_atomic_ref_swap(void *next_ptr, void *ref_ptr) {
    flick_atomic_ref_t *r = (flick_atomic_ref_t *)ref_ptr;
    if (r == NULL) abort();
#ifndef __wasm__
    pthread_mutex_lock(&r->mu);
#endif
    flick_atomic_snap_t *old = r->cur;
    r->cur = alloc_snap(r->ref_id, old->version + 1, next_ptr);
#ifndef __wasm__
    pthread_mutex_unlock(&r->mu);
#endif
    return old;
}

int32_t flick_atomic_ref_cas(
    const void *expected_ptr, void *desired_ptr, void *ref_ptr, void **snap_out
) {
    flick_atomic_ref_t *r = (flick_atomic_ref_t *)ref_ptr;
    const flick_atomic_snap_t *exp = (const flick_atomic_snap_t *)expected_ptr;
    if (r == NULL) abort();
#ifndef __wasm__
    pthread_mutex_lock(&r->mu);
#endif
    flick_atomic_snap_t *cur = r->cur;
    if (exp != NULL && exp->ref_id == r->ref_id && exp->version == cur->version) {
        flick_atomic_snap_t *ns = alloc_snap(r->ref_id, cur->version + 1, desired_ptr);
        r->cur = ns;
        (void)flick_rc_retain(&ns->header);
#ifndef __wasm__
        pthread_mutex_unlock(&r->mu);
#endif
        flick_rc_release(&cur->header);
        if (snap_out != NULL) *snap_out = ns;
        return 1;
    }
    (void)flick_rc_retain(&cur->header);
#ifndef __wasm__
    pthread_mutex_unlock(&r->mu);
#endif
    if (desired_ptr != NULL) flick_rc_release((flick_header_t *)desired_ptr);
    if (snap_out != NULL) *snap_out = cur;
    return 0;
}

#ifndef __wasm__
/* ---------------- `SynchronizedRef` ---------------- */

typedef struct flick_par_syncref {
    flick_header_t header;
    pthread_mutex_t mu;
    void *val;
} flick_par_syncref_t;

static void drop_par_syncref(flick_header_t *hdr) {
    flick_par_syncref_t *r = (flick_par_syncref_t *)hdr;
    if (r->val != NULL) { flick_rc_release((flick_header_t *)r->val); r->val = NULL; }
    pthread_mutex_destroy(&r->mu);
}

void *flick_par_syncref_make(void *init_val) {
    flick_rc_enable_mt();
    flick_par_syncref_t *r = (flick_par_syncref_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_syncref_t), (uint16_t)FLICK_TAG_FOREIGN, drop_par_syncref);
    if (r == NULL) abort();
    pthread_mutex_init(&r->mu, NULL);
    r->val = init_val;
    return r;
}

void *flick_par_syncref_get(void *ref_ptr) {
    flick_par_syncref_t *r = (flick_par_syncref_t *)ref_ptr;
    if (r == NULL) return NULL;
    pthread_mutex_lock(&r->mu);
    void *v = r->val;
    if (v != NULL) (void)flick_rc_retain((flick_header_t *)v);
    pthread_mutex_unlock(&r->mu);
    flick_rc_release(&r->header);
    return v;
}

void *flick_par_syncref_swap(void *ref_ptr, void *next_val, int32_t ret_new) {
    flick_par_syncref_t *r = (flick_par_syncref_t *)ref_ptr;
    if (r == NULL) {
        if (next_val != NULL) flick_rc_release((flick_header_t *)next_val);
        return NULL;
    }
    pthread_mutex_lock(&r->mu);
    void *old = r->val;
    r->val = next_val;
    void *out = ret_new ? next_val : old;
    if (ret_new && out != NULL) (void)flick_rc_retain((flick_header_t *)out);
    pthread_mutex_unlock(&r->mu);
    if (ret_new && old != NULL) flick_rc_release((flick_header_t *)old);
    flick_rc_release(&r->header);
    return out;
}

typedef struct sr_call {
    flick_eff_unary_fn fn;
    void *cl;
    void *arg;
    uint64_t out_bits;
} sr_call_t;

static void sr_call_tramp(void *raw) {
    sr_call_t *c = (sr_call_t *)raw;
    c->out_bits = c->fn(c->cl, (uint64_t)(uintptr_t)c->arg);
}

void *flick_par_syncref_apply(
    void *ref_ptr, flick_eff_unary_fn fn, void *cl, int32_t mode
) {
    /* mode: 0=update(Unit), 1=getAndUpdate, 2=updateAndGet */
    flick_par_syncref_t *r = (flick_par_syncref_t *)ref_ptr;
    if (r == NULL) {
        if (cl != NULL) flick_rc_release((flick_header_t *)cl);
        return NULL;
    }
    pthread_mutex_lock(&r->mu);
    void *cur = r->val;
    if (cur != NULL) (void)flick_rc_retain((flick_header_t *)cur);
    sr_call_t call = { fn, cl, cur, 0u };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(sr_call_tramp, &call, &eb, &ef);
    if (failed != 0) {
        pthread_mutex_unlock(&r->mu);
        if (cl != NULL) flick_rc_release((flick_header_t *)cl);
        flick_rc_release(&r->header);
        flick_err_throw(eb, ef);
    }
    void *res = (void *)(uintptr_t)call.out_bits;
    void *old = r->val;
    r->val = res;
    void *out = NULL;
    if (mode == 1) { out = old; }
    else {
        if (mode == 2 && res != NULL) (void)flick_rc_retain((flick_header_t *)res);
        out = mode == 2 ? res : NULL;
        if (old != NULL) flick_rc_release((flick_header_t *)old);
    }
    pthread_mutex_unlock(&r->mu);
    if (cl != NULL) flick_rc_release((flick_header_t *)cl);
    flick_rc_release(&r->header);
    return out;
}

typedef struct sr_mod_call {
    void (*fn)(void *cl, void *cur, void **ret_out, void **next_out, int32_t *has_next);
    void *cl;
    void *cur;
    void *ret_v;
    void *next_v;
    int32_t has_next;
} sr_mod_call_t;

static void sr_mod_tramp(void *raw) {
    sr_mod_call_t *m = (sr_mod_call_t *)raw;
    m->fn(m->cl, m->cur, &m->ret_v, &m->next_v, &m->has_next);
}

void *flick_par_syncref_modify_box(
    void *ref_ptr,
    void (*fn)(void *cl, void *cur, void **ret_out, void **next_out, int32_t *has_next),
    void *cl
) {
    flick_par_syncref_t *r = (flick_par_syncref_t *)ref_ptr;
    if (r == NULL) {
        if (cl != NULL) flick_rc_release((flick_header_t *)cl);
        return NULL;
    }
    pthread_mutex_lock(&r->mu);
    void *cur = r->val;
    if (cur != NULL) (void)flick_rc_retain((flick_header_t *)cur);
    sr_mod_call_t mc = { fn, cl, cur, NULL, NULL, 0 };
    uint64_t eb = 0u; uint32_t ef = 0u;
    int32_t failed = flick_err_try_call(sr_mod_tramp, &mc, &eb, &ef);
    if (failed != 0) {
        pthread_mutex_unlock(&r->mu);
        if (cl != NULL) flick_rc_release((flick_header_t *)cl);
        flick_rc_release(&r->header);
        flick_err_throw(eb, ef);
    }
    if (mc.has_next) {
        void *old = r->val;
        r->val = mc.next_v;
        if (old != NULL) flick_rc_release((flick_header_t *)old);
    }
    pthread_mutex_unlock(&r->mu);
    if (cl != NULL) flick_rc_release((flick_header_t *)cl);
    flick_rc_release(&r->header);
    return mc.ret_v;
}
#endif /* !__wasm__ */
