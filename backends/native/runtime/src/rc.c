/* Perceus RC allocator, DropReuse/Reuse, aggregates, closures, foreign boxes, M3 Ref cycle policy. */
#include "flick_native.h"

static flick_alloc_stats_t g_stats = {0};
static uint64_t g_arena_rc_skips = 0u;

#ifdef __wasm__
/* Freestanding wasm32 bump + freelist allocator (zero WASI/libc imports). */
extern unsigned char __heap_base;
typedef struct wasm_free_block { uint32_t size; struct wasm_free_block *next; } wasm_free_block_t;

static uintptr_t g_wasm_heap_pos = 0u;
static wasm_free_block_t *g_wasm_freelist = NULL;

static void wasm_zero(void *dst, size_t n) { unsigned char *p = (unsigned char *)dst; for (size_t i = 0u; i < n; ++i) p[i] = 0u; }
static bool wasm_ensure_heap(size_t total) {
    if (g_wasm_heap_pos == 0u) g_wasm_heap_pos = ((uintptr_t)&__heap_base + 15u) & ~(uintptr_t)15u;
    uintptr_t cur_end = (uintptr_t)__builtin_wasm_memory_size(0) * 65536u;
    if (g_wasm_heap_pos + total > cur_end) {
        size_t need_pages = ((g_wasm_heap_pos + total - cur_end) + 65535u) / 65536u;
        if (__builtin_wasm_memory_grow(0, need_pages) == (size_t)-1) return false;
    }
    return true;
}
void *flick_wasm_page_alloc(size_t bytes) {
    size_t aligned = (bytes + 15u) & ~(size_t)15u;
    if (aligned == 0u) aligned = 16u;
    if (!wasm_ensure_heap(aligned)) return NULL;
    void *base = (void *)g_wasm_heap_pos; g_wasm_heap_pos += aligned; return base;
}
static void *flick_wasm_alloc_raw(size_t raw) {
    size_t alloc_sz = (raw + 15u) & ~(size_t)15u;
    if (alloc_sz < 16u) alloc_sz = 16u;
    wasm_free_block_t **prev = &g_wasm_freelist;
    for (wasm_free_block_t *cur = g_wasm_freelist; cur != NULL; cur = cur->next) {
        if ((size_t)cur->size >= alloc_sz && (size_t)cur->size <= alloc_sz * 2u) {
            *prev = cur->next; g_stats.pool_reuses += 1u; return ((unsigned char *)cur) + 16u;
        }
        prev = &cur->next;
    }
    if (!wasm_ensure_heap(alloc_sz + 16u)) return NULL;
    wasm_free_block_t *blk = (wasm_free_block_t *)g_wasm_heap_pos;
    g_wasm_heap_pos += alloc_sz + 16u; blk->size = (uint32_t)alloc_sz; blk->next = NULL;
    return ((unsigned char *)blk) + 16u;
}
void *flick_wasm_calloc(size_t count, size_t size) {
    size_t raw = count * size; void *p = flick_wasm_alloc_raw(raw);
    if (p != NULL) wasm_zero(p, raw);
    return p;
}
void flick_wasm_free(void *ptr) {
    if (ptr == NULL) return;
    wasm_free_block_t *blk = (wasm_free_block_t *)(((unsigned char *)ptr) - 16u);
    blk->next = g_wasm_freelist; g_wasm_freelist = blk;
}
void flick_rc_pool_drain(void) {}

#define FLICK_ALLOC_RAW(sz, fl) (*(fl) = FLICK_FLAG_NONE, flick_wasm_alloc_raw((sz)))
#define FLICK_FREE_RAW(p, sz, fl) ((void)(fl), flick_wasm_free((p)))
#define FLICK_MEMZERO(p, n) wasm_zero((p), (n))
#else
#include <stdlib.h>
#include <string.h>

/* Size-classed 16 KiB bump-slab + freelist allocator for native 64-bit RC. */
#define FLICK_RC_POOL_CLASSES 7u
#define FLICK_RC_SLAB_BYTES 16384u

typedef struct flick_pool_node { struct flick_pool_node *next; } flick_pool_node_t;
typedef struct flick_slab { struct flick_slab *next; uint64_t pad; } flick_slab_t;

static const uint32_t g_pool_sizes[FLICK_RC_POOL_CLASSES] = { 32u, 48u, 64u, 96u, 128u, 256u, 512u };
static flick_pool_node_t *g_pool_heads[FLICK_RC_POOL_CLASSES] = {0};
static uint8_t *g_slab_cur[FLICK_RC_POOL_CLASSES] = {0}, *g_slab_end[FLICK_RC_POOL_CLASSES] = {0};
static flick_slab_t *g_slab_list = NULL;
static int g_rc_mt = 0;
static __thread flick_pool_node_t *g_tls_mag[FLICK_RC_POOL_CLASSES] = {0};
static __thread uint32_t g_tls_mag_n[FLICK_RC_POOL_CLASSES] = {0};

void flick_rc_enable_mt(void) { __atomic_store_n(&g_rc_mt, 1, __ATOMIC_RELEASE); }

static int flick_pool_class(uint32_t size) {
    if (size <= 64u) return size <= 32u ? 0 : (size <= 48u ? 1 : 2);
    if (size <= 128u) return size <= 96u ? 3 : 4;
    return size <= 256u ? 5 : (size <= 512u ? 6 : -1);
}

static void *flick_native_alloc_raw(uint32_t size, uint16_t *out_flags) {
    int cls = flick_pool_class(size);
    if (__builtin_expect(__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED), 0)) {
        *out_flags = FLICK_FLAG_NONE;
        if (cls >= 0) {
            flick_pool_node_t *n = g_tls_mag[cls];
            if (n) { g_tls_mag[cls] = n->next; g_tls_mag_n[cls] -= 1u; return n; }
            return malloc((size_t)g_pool_sizes[cls]);
        }
        return malloc((size_t)size);
    }
    if (cls >= 0) {
        *out_flags = FLICK_FLAG_SLAB;
        flick_pool_node_t *n = g_pool_heads[cls];
        if (n) { g_pool_heads[cls] = n->next; g_stats.pool_reuses += 1u; return n; }
        uint32_t stride = g_pool_sizes[cls]; uint8_t *cur = g_slab_cur[cls];
        if (cur && cur + stride <= g_slab_end[cls]) { g_slab_cur[cls] = cur + stride; return cur; }
        flick_slab_t *s = (flick_slab_t *)malloc(sizeof(flick_slab_t) + FLICK_RC_SLAB_BYTES);
        if (!s) { *out_flags = FLICK_FLAG_NONE; return NULL; }
        s->next = g_slab_list; g_slab_list = s;
        uint8_t *base = (uint8_t *)(s + 1); g_slab_cur[cls] = base + stride; g_slab_end[cls] = base + FLICK_RC_SLAB_BYTES;
        return base;
    }
    *out_flags = FLICK_FLAG_NONE; return malloc((size_t)size);
}
static void flick_native_free_raw(void *ptr, uint32_t size, uint16_t flags) {
    if (!ptr) return;
    int cls = flick_pool_class(size);
    if ((flags & (uint16_t)FLICK_FLAG_SLAB) != 0u && cls >= 0) {
        flick_pool_node_t *n = (flick_pool_node_t *)ptr;
        if (__builtin_expect(__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED), 0)) {
            flick_pool_node_t *h = __atomic_load_n(&g_pool_heads[cls], __ATOMIC_RELAXED);
            do { n->next = h; } while (!__atomic_compare_exchange_n(&g_pool_heads[cls], &h, n, 1, __ATOMIC_RELEASE, __ATOMIC_RELAXED));
            return;
        }
        n->next = g_pool_heads[cls]; g_pool_heads[cls] = n; return;
    }
    if (cls >= 0 && __builtin_expect(__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED), 0) && g_tls_mag_n[cls] < 512u) {
        flick_pool_node_t *n = (flick_pool_node_t *)ptr; n->next = g_tls_mag[cls]; g_tls_mag[cls] = n; g_tls_mag_n[cls] += 1u; return;
    }
    free(ptr);
}

static __thread flick_header_t **g_drop_stack = NULL;
static __thread size_t g_drop_stack_len = 0u, g_drop_stack_cap = 0u;
static __thread uint32_t g_drop_depth = 0u;
static __thread uint32_t g_tls_allocs = 0u, g_tls_frees = 0u;
static __thread int64_t g_tls_bytes = 0;

void flick_rc_flush_tls_stats(void) {
    uint32_t a = g_tls_allocs, f = g_tls_frees; int64_t b = g_tls_bytes;
    g_tls_allocs = 0u; g_tls_frees = 0u; g_tls_bytes = 0;
    if (a) (void)__atomic_add_fetch(&g_stats.allocations, (uint64_t)a, __ATOMIC_RELAXED);
    if (f) (void)__atomic_add_fetch(&g_stats.frees, (uint64_t)f, __ATOMIC_RELAXED);
    if (a >= f) (void)__atomic_add_fetch(&g_stats.live_allocations, (uint64_t)(a - f), __ATOMIC_RELAXED);
    else (void)__atomic_sub_fetch(&g_stats.live_allocations, (uint64_t)(f - a), __ATOMIC_RELAXED);
    if (b >= 0) (void)__atomic_add_fetch(&g_stats.live_bytes, (uint64_t)b, __ATOMIC_RELAXED);
    else (void)__atomic_sub_fetch(&g_stats.live_bytes, (uint64_t)(-b), __ATOMIC_RELAXED);
}
void flick_rc_pool_drain(void) {
    for (uint32_t i = 0u; i < FLICK_RC_POOL_CLASSES; ++i) {
        flick_pool_node_t *c = g_tls_mag[i]; g_tls_mag[i] = NULL; g_tls_mag_n[i] = 0u;
        while (c) { flick_pool_node_t *nx = c->next; free(c); c = nx; }
    }
    if (__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED) != 0) flick_rc_flush_tls_stats();
    else if (g_stats.live_allocations == 0u) {
        for (uint32_t i = 0u; i < FLICK_RC_POOL_CLASSES; ++i) { g_pool_heads[i] = NULL; g_slab_cur[i] = NULL; g_slab_end[i] = NULL; }
        for (flick_slab_t *c = g_slab_list; c; ) { flick_slab_t *nx = c->next; free(c); c = nx; }
        g_slab_list = NULL;
    }
    if (g_drop_depth == 0u && g_drop_stack != NULL) { free(g_drop_stack); g_drop_stack = NULL; g_drop_stack_len = 0u; g_drop_stack_cap = 0u; }
}

#define FLICK_ALLOC_RAW(sz, fl) flick_native_alloc_raw((sz), (fl))
#define FLICK_FREE_RAW(p, sz, fl) flick_native_free_raw((p), (sz), (fl))
#define FLICK_MEMZERO(p, n) memset((p), 0, (n))
#endif

uint32_t flick_native_abi_version(void) { return FLICK_NATIVE_ABI_VERSION; }
flick_alloc_stats_t flick_alloc_stats(void) {
#ifndef __wasm__
    if (__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED)) {
        flick_rc_flush_tls_stats();
        flick_alloc_stats_t s = {0};
        s.allocations = __atomic_load_n(&g_stats.allocations, __ATOMIC_ACQUIRE);
        s.frees = __atomic_load_n(&g_stats.frees, __ATOMIC_ACQUIRE);
        s.live_allocations = __atomic_load_n(&g_stats.live_allocations, __ATOMIC_ACQUIRE);
        s.live_bytes = __atomic_load_n(&g_stats.live_bytes, __ATOMIC_ACQUIRE);
        return s;
    }
#endif
    return g_stats;
}
void flick_alloc_stats_reset(void) {
#ifndef __wasm__
    g_tls_allocs = 0u; g_tls_frees = 0u; g_tls_bytes = 0;
#endif
    FLICK_MEMZERO(&g_stats, sizeof(g_stats));
}
uint64_t flick_rc_arena_skips(void) { return g_arena_rc_skips; }
void flick_rc_arena_skips_reset(void) { g_arena_rc_skips = 0u; }
void flick_rc_record_arena_skip(uint64_t n) { g_arena_rc_skips += n; }

static void record_alloc(uint32_t sz) {
#ifndef __wasm__
    if (__builtin_expect(__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED), 0)) {
        g_tls_allocs += 1u; g_tls_bytes += (int64_t)sz;
        if (g_tls_allocs + g_tls_frees >= 65536u) flick_rc_flush_tls_stats();
        return;
    }
#endif
    g_stats.allocations += 1u; g_stats.live_allocations += 1u; g_stats.live_bytes += sz;
    if (g_stats.live_allocations > g_stats.peak_live_allocations) g_stats.peak_live_allocations = g_stats.live_allocations;
    if (g_stats.live_bytes > g_stats.peak_live_bytes) g_stats.peak_live_bytes = g_stats.live_bytes;
}
static void record_free(uint32_t sz) {
#ifndef __wasm__
    if (__builtin_expect(__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED), 0)) {
        g_tls_frees += 1u; g_tls_bytes -= (int64_t)sz;
        if (g_tls_allocs + g_tls_frees >= 65536u) flick_rc_flush_tls_stats();
        return;
    }
#endif
    g_stats.frees += 1u;
    if (g_stats.live_allocations) g_stats.live_allocations -= 1u;
    g_stats.live_bytes = g_stats.live_bytes >= sz ? g_stats.live_bytes - sz : 0u;
}
flick_header_t *flick_rc_alloc(uint32_t sz, uint16_t tag, flick_drop_fn drop) {
    if (sz < (uint32_t)sizeof(flick_header_t)) sz = (uint32_t)sizeof(flick_header_t);
    uint16_t fl = FLICK_FLAG_NONE;
    flick_header_t *h = (flick_header_t *)FLICK_ALLOC_RAW(sz, &fl);
    if (!h) return NULL;
    h->rc = 1u; h->tag = tag; h->flags = fl; h->size = sz; h->arena_gen = 0u; h->drop = drop;
    record_alloc(sz); return h;
}
flick_header_t *flick_rc_retain(flick_header_t *o) {
    if (!o) return NULL;
    if ((o->flags & (FLICK_FLAG_STATIC | FLICK_FLAG_ARENA)) != 0u) { if (o->flags & FLICK_FLAG_ARENA) g_arena_rc_skips += 1u; return o; }
#ifndef __wasm__
    if (__builtin_expect(__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED), 0)) {
        if (__atomic_load_n(&o->rc, __ATOMIC_RELAXED) != UINT32_MAX) (void)__atomic_add_fetch(&o->rc, 1u, __ATOMIC_RELAXED);
        return o;
    }
#endif
    if (o->rc != UINT32_MAX) o->rc += 1u;
    return o;
}
bool flick_rc_is_unique(const flick_header_t *o) {
    if (!o) return false;
    if ((o->flags & (FLICK_FLAG_STATIC | FLICK_FLAG_ARENA)) != 0u) { if (o->flags & FLICK_FLAG_ARENA) g_arena_rc_skips += 1u; return false; }
#ifndef __wasm__
    if (__builtin_expect(__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED), 0)) return __atomic_load_n(&o->rc, __ATOMIC_ACQUIRE) == 1u;
#endif
    return o->rc == 1u;
}

#define FLICK_DROP_MAX_DEPTH 64u
#ifdef __wasm__
static uint32_t g_drop_depth = 0u;
#define FLICK_WASM_DROP_STACK_CAP 4096u
static flick_header_t *g_drop_stack[FLICK_WASM_DROP_STACK_CAP];
static size_t g_drop_stack_len = 0u;
static bool flick_drop_push(flick_header_t *o) {
    if (g_drop_stack_len >= FLICK_WASM_DROP_STACK_CAP) return false;
    g_drop_stack[g_drop_stack_len++] = o; return true;
}
#else
static bool flick_drop_push(flick_header_t *o) {
    if (g_drop_stack_len == g_drop_stack_cap) {
        size_t nc = g_drop_stack_cap ? g_drop_stack_cap * 2u : 256u;
        flick_header_t **nx = (flick_header_t **)realloc(g_drop_stack, nc * sizeof(flick_header_t *));
        if (!nx) return false;
        g_drop_stack = nx; g_drop_stack_cap = nc;
    }
    g_drop_stack[g_drop_stack_len++] = o; return true;
}
#endif
static void flick_rc_destroy_one(flick_header_t *o) {
    uint32_t sz = o->size; uint16_t fl = o->flags; flick_drop_fn drop = o->drop;
    o->rc = 0u; if (drop) drop(o);
    record_free(sz); FLICK_FREE_RAW(o, sz, fl);
}

void flick_rc_release(flick_header_t *obj) {
    if (obj == NULL) return;
    if ((obj->flags & (FLICK_FLAG_STATIC | FLICK_FLAG_ARENA)) != 0u) {
        if ((obj->flags & FLICK_FLAG_ARENA) != 0u) g_arena_rc_skips += 1u;
        return;
    }
#ifndef __wasm__
    if (__builtin_expect(__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED), 0)) {
        if (__atomic_load_n(&obj->rc, __ATOMIC_RELAXED) == 1u) __atomic_thread_fence(__ATOMIC_ACQUIRE);
        else if (__atomic_sub_fetch(&obj->rc, 1u, __ATOMIC_ACQ_REL) != 0u) return;
    } else
#endif
    if (obj->rc > 1u) { obj->rc -= 1u; return; }
    if (g_drop_depth >= FLICK_DROP_MAX_DEPTH && flick_drop_push(obj)) return;
    g_drop_depth += 1u;
    flick_rc_destroy_one(obj);
    if (g_drop_depth == 1u) {
        while (g_drop_stack_len > 0u) flick_rc_destroy_one(g_drop_stack[--g_drop_stack_len]);
    }
    g_drop_depth -= 1u;
}

flick_header_t *flick_rc_drop_reuse(flick_header_t *obj) {
    if (obj == NULL) return NULL;
    if (!flick_rc_is_unique(obj)) { flick_rc_release(obj); return NULL; }
    if (obj->drop != NULL) { obj->drop(obj); obj->drop = NULL; }
    obj->flags |= FLICK_FLAG_UNIQUE_REUSED;
    return obj;
}

flick_header_t *flick_rc_reuse(flick_header_t *token, uint32_t total_size, uint16_t tag, flick_drop_fn drop) {
    if (total_size < (uint32_t)sizeof(flick_header_t)) total_size = (uint32_t)sizeof(flick_header_t);
    if (token != NULL && token->size == total_size) {
        uint16_t sb = token->flags & (uint16_t)FLICK_FLAG_SLAB;
        token->rc = 1u; token->tag = tag; token->flags = (uint16_t)(FLICK_FLAG_UNIQUE_REUSED | sb); token->drop = drop;
#ifndef __wasm__
        if (__builtin_expect(__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED) == 0, 1))
#endif
            g_stats.reuses += 1u;
        return token;
    }
    if (token != NULL) {
        uint32_t osz = token->size; uint16_t ofl = token->flags;
        record_free(osz); FLICK_FREE_RAW(token, osz, ofl);
    }
    return flick_rc_alloc(total_size, tag, drop);
}

flick_val_t flick_val_retain(flick_val_t v) { if (v.kind == FLICK_VAL_OBJ && v.as.obj != NULL) (void)flick_rc_retain(v.as.obj); return v; }
void flick_val_release(flick_val_t v) { if (v.kind == FLICK_VAL_OBJ && v.as.obj != NULL) flick_rc_release(v.as.obj); }
static void drop_adt(flick_header_t *hdr) {
    flick_adt_t *a = (flick_adt_t *)hdr;
    for (uint32_t i = 0u; i < a->field_count; ++i) { flick_val_release(a->fields[i]); a->fields[i] = flick_val_unit(); }
}
static uint32_t adt_total_size(uint32_t n) { return (uint32_t)(sizeof(flick_adt_t) + (n > 1u ? (size_t)(n - 1u) * sizeof(flick_val_t) : 0u)); }
flick_adt_t *flick_adt_new(uint32_t tag, uint32_t n, const flick_val_t *f) { return flick_adt_reuse(NULL, tag, n, f); }
flick_adt_t *flick_adt_reuse(flick_header_t *tok, uint32_t tag, uint32_t n, const flick_val_t *f) {
    flick_adt_t *a = (flick_adt_t *)flick_rc_reuse(tok, adt_total_size(n), FLICK_TAG_ADT, drop_adt);
    if (a == NULL) return NULL;
    a->ctor_tag = tag; a->field_count = n;
    for (uint32_t i = 0u; i < n; ++i) a->fields[i] = f != NULL ? f[i] : flick_val_unit();
    return a;
}
uint32_t flick_adt_tag(const flick_adt_t *a) { return a != NULL ? a->ctor_tag : 0u; }
uint32_t flick_adt_field_count(const flick_adt_t *a) { return a != NULL ? a->field_count : 0u; }
flick_val_t flick_adt_field_borrow(const flick_adt_t *a, uint32_t i) { return (a == NULL || i >= a->field_count) ? flick_val_unit() : a->fields[i]; }

static void drop_closure(flick_header_t *h) {
    flick_closure_t *c = (flick_closure_t *)h;
    for (uint32_t i = 0u; i < c->env_len; ++i) { flick_val_release(c->env[i]); c->env[i] = flick_val_unit(); }
}
flick_closure_t *flick_closure_new(flick_closure_fn entry, uint32_t arity, uint32_t env_len, const flick_val_t *cap) {
    if (!entry) return NULL;
    size_t extra = env_len > 1u ? (size_t)(env_len - 1u) * sizeof(flick_val_t) : 0u;
    flick_closure_t *c = (flick_closure_t *)flick_rc_alloc((uint32_t)(sizeof(flick_closure_t) + extra), FLICK_TAG_CLOSURE, drop_closure);
    if (!c) return NULL;
    c->entry = entry; c->arity = arity; c->env_len = env_len;
    for (uint32_t i = 0u; i < env_len; ++i) c->env[i] = cap ? cap[i] : flick_val_unit();
    return c;
}
flick_val_t flick_closure_call(flick_closure_t *c, flick_val_t arg, flick_error_t *err) {
    if (err) *err = flick_error_ok();
    if (!c || !c->entry) { if (err) *err = flick_error_make(FLICK_ERR_INVALID_ARG, 1, "null closure"); return flick_val_unit(); }
    return c->entry(c, arg, err);
}
static void drop_ref(flick_header_t *h) { flick_ref_t *r = (flick_ref_t *)h; flick_val_t v = r->value; r->value = flick_val_unit(); flick_val_release(v); }
flick_ref_t *flick_ref_new(flick_val_t init) {
    flick_ref_t *r = (flick_ref_t *)flick_rc_alloc((uint32_t)sizeof(flick_ref_t), FLICK_TAG_REF, drop_ref);
    if (!r) { flick_val_release(init); return NULL; }
    r->value = init; return r;
}
flick_val_t flick_ref_get_retained(const flick_ref_t *r) { return r ? flick_val_retain(r->value) : flick_val_unit(); }
void flick_ref_set(flick_ref_t *r, flick_val_t next) {
    if (!r) { flick_val_release(next); return; }
    flick_val_t old = r->value; r->value = next; flick_val_release(old);
}
static bool reaches_target(const flick_header_t *r, const flick_header_t *t, uint32_t d) {
    if (!r || d > 256u) return false;
    if (r == t) return true;
    if (r->tag == FLICK_TAG_REF) { const flick_ref_t *x = (const flick_ref_t *)r; return x->value.kind == FLICK_VAL_OBJ && reaches_target(x->value.as.obj, t, d + 1u); }
    if (r->tag == FLICK_TAG_ADT) { const flick_adt_t *x = (const flick_adt_t *)r; for (uint32_t i = 0u; i < x->field_count; ++i) if (x->fields[i].kind == FLICK_VAL_OBJ && reaches_target(x->fields[i].as.obj, t, d + 1u)) return true; }
    if (r->tag == FLICK_TAG_CLOSURE) { const flick_closure_t *x = (const flick_closure_t *)r; for (uint32_t i = 0u; i < x->env_len; ++i) if (x->env[i].kind == FLICK_VAL_OBJ && reaches_target(x->env[i].as.obj, t, d + 1u)) return true; }
    return false;
}
flick_error_t flick_ref_set_acyclic(flick_ref_t *r, flick_val_t next) {
    if (!r) { flick_val_release(next); return flick_error_make(FLICK_ERR_INVALID_ARG, 1, "null ref"); }
    if (next.kind == FLICK_VAL_OBJ && reaches_target(next.as.obj, &r->header, 0u)) {
        g_stats.ref_cycles_detected += 1u; flick_val_release(next);
        return flick_error_make(FLICK_ERR_CYCLE_POLICY, 1, "M3 cycle policy: Ref write would form a reference cycle");
    }
    flick_ref_set(r, next); return flick_error_ok();
}
void flick_ref_clear(flick_ref_t *r) { flick_ref_set(r, flick_val_unit()); }
static void drop_foreign(flick_header_t *h) {
    flick_foreign_box_t *b = (flick_foreign_box_t *)h;
    void *p = b->payload; void (*fin)(void *) = b->finalizer; b->payload = NULL; b->finalizer = NULL;
    if (fin) fin(p);
}
flick_foreign_box_t *flick_foreign_new(void *p, void (*fin)(void *)) {
    flick_foreign_box_t *b = (flick_foreign_box_t *)flick_rc_alloc((uint32_t)sizeof(flick_foreign_box_t), FLICK_TAG_FOREIGN, drop_foreign);
    if (!b) { if (fin) fin(p); return NULL; }
    b->payload = p; b->finalizer = fin; return b;
}
void *flick_foreign_payload(const flick_foreign_box_t *b) { return b ? b->payload : NULL; }
