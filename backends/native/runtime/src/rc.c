/*
 * Perceus reference-counting allocator, DropReuse/Reuse, aggregates, closures,
 * foreign ownership boxes, and M3 Ref cycle-policy helpers.
 */
#include "flick_native.h"

static flick_alloc_stats_t g_stats = {0};
static uint64_t g_arena_rc_skips = 0u;

#ifdef __wasm__
/* Freestanding wasm32 bump + freelist allocator (zero WASI/libc imports). */
extern unsigned char __heap_base;
typedef struct wasm_free_block { uint32_t size; struct wasm_free_block *next; } wasm_free_block_t;

static uintptr_t g_wasm_heap_pos = 0u;
static wasm_free_block_t *g_wasm_freelist = NULL;

static void wasm_zero(void *dst, size_t n) {
    unsigned char *p = (unsigned char *)dst;
    for (size_t i = 0u; i < n; ++i) p[i] = 0u;
}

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
    void *base = (void *)g_wasm_heap_pos;
    g_wasm_heap_pos += aligned;
    return base;
}

static void *flick_wasm_alloc_raw(size_t raw) {
    size_t alloc_sz = (raw + 15u) & ~(size_t)15u;
    if (alloc_sz < 16u) alloc_sz = 16u;
    wasm_free_block_t **prev = &g_wasm_freelist;
    for (wasm_free_block_t *cur = g_wasm_freelist; cur != NULL; cur = cur->next) {
        if ((size_t)cur->size >= alloc_sz && (size_t)cur->size <= alloc_sz * 2u) {
            *prev = cur->next; g_stats.pool_reuses += 1u;
            return ((unsigned char *)cur) + 16u;
        }
        prev = &cur->next;
    }
    size_t total = alloc_sz + 16u;
    if (!wasm_ensure_heap(total)) return NULL;
    wasm_free_block_t *blk = (wasm_free_block_t *)g_wasm_heap_pos;
    g_wasm_heap_pos += total;
    blk->size = (uint32_t)alloc_sz; blk->next = NULL;
    return ((unsigned char *)blk) + 16u;
}

void *flick_wasm_calloc(size_t count, size_t size) {
    size_t raw = count * size;
    void *payload = flick_wasm_alloc_raw(raw);
    if (payload != NULL) wasm_zero(payload, raw);
    return payload;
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
static uint8_t *g_slab_cur[FLICK_RC_POOL_CLASSES] = {0};
static uint8_t *g_slab_end[FLICK_RC_POOL_CLASSES] = {0};
static flick_slab_t *g_slab_list = NULL;
static int g_rc_mt = 0;

void flick_rc_enable_mt(void) {
    __atomic_store_n(&g_rc_mt, 1, __ATOMIC_RELEASE);
}

static int flick_pool_class(uint32_t size) {
    if (size <= 64u) {
        if (size <= 32u) { return 0; }
        return size <= 48u ? 1 : 2;
    }
    if (size <= 128u) { return size <= 96u ? 3 : 4; }
    if (size <= 256u) { return 5; }
    return size <= 512u ? 6 : -1;
}

static void *flick_native_alloc_raw(uint32_t size, uint16_t *out_flags) {
    if (__builtin_expect(__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED), 0)) {
        *out_flags = FLICK_FLAG_NONE;
        return malloc((size_t)size);
    }
    int cls = flick_pool_class(size);
    if (cls >= 0) {
        *out_flags = FLICK_FLAG_SLAB;
        flick_pool_node_t *node = g_pool_heads[cls];
        if (node != NULL) { g_pool_heads[cls] = node->next; g_stats.pool_reuses += 1u; return (void *)node; }
        uint32_t stride = g_pool_sizes[cls];
        uint8_t *cur = g_slab_cur[cls];
        if (cur != NULL && cur + stride <= g_slab_end[cls]) { g_slab_cur[cls] = cur + stride; return (void *)cur; }
        flick_slab_t *slab = (flick_slab_t *)malloc(sizeof(flick_slab_t) + FLICK_RC_SLAB_BYTES);
        if (slab == NULL) { *out_flags = FLICK_FLAG_NONE; return NULL; }
        slab->next = g_slab_list; g_slab_list = slab;
        uint8_t *base = (uint8_t *)(slab + 1);
        g_slab_cur[cls] = base + stride; g_slab_end[cls] = base + FLICK_RC_SLAB_BYTES;
        return (void *)base;
    }
    *out_flags = FLICK_FLAG_NONE;
    return malloc((size_t)size);
}

static void flick_native_free_raw(void *ptr, uint32_t size, uint16_t flags) {
    if (ptr == NULL) return;
    if ((flags & (uint16_t)FLICK_FLAG_SLAB) != 0u) {
        int cls = flick_pool_class(size);
        if (cls >= 0) {
            flick_pool_node_t *node = (flick_pool_node_t *)ptr;
            if (__builtin_expect(__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED), 0)) {
                flick_pool_node_t *head = __atomic_load_n(&g_pool_heads[cls], __ATOMIC_RELAXED);
                do { node->next = head; } while (!__atomic_compare_exchange_n(
                    &g_pool_heads[cls], &head, node, 1, __ATOMIC_RELEASE, __ATOMIC_RELAXED));
                return;
            }
            node->next = g_pool_heads[cls]; g_pool_heads[cls] = node;
            return;
        }
    }
    free(ptr);
}

static flick_header_t **g_drop_stack = NULL;
static size_t g_drop_stack_len = 0u, g_drop_stack_cap = 0u;
static uint32_t g_drop_depth = 0u;

void flick_rc_pool_drain(void) {
    if (__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED) == 0 && g_stats.live_allocations == 0u) {
        for (uint32_t i = 0u; i < FLICK_RC_POOL_CLASSES; ++i) {
            g_pool_heads[i] = NULL; g_slab_cur[i] = NULL; g_slab_end[i] = NULL;
        }
        for (flick_slab_t *cur = g_slab_list; cur != NULL; ) {
            flick_slab_t *next = cur->next; free(cur); cur = next;
        }
        g_slab_list = NULL;
    }
    if (g_drop_depth == 0u && g_drop_stack != NULL) {
        free(g_drop_stack); g_drop_stack = NULL; g_drop_stack_len = 0u; g_drop_stack_cap = 0u;
    }
}

#define FLICK_ALLOC_RAW(sz, fl) flick_native_alloc_raw((sz), (fl))
#define FLICK_FREE_RAW(p, sz, fl) flick_native_free_raw((p), (sz), (fl))
#define FLICK_MEMZERO(p, n) memset((p), 0, (n))
#endif

uint32_t flick_native_abi_version(void) { return FLICK_NATIVE_ABI_VERSION; }
flick_alloc_stats_t flick_alloc_stats(void) { return g_stats; }
void flick_alloc_stats_reset(void) { FLICK_MEMZERO(&g_stats, sizeof(g_stats)); }
uint64_t flick_rc_arena_skips(void) { return g_arena_rc_skips; }
void flick_rc_arena_skips_reset(void) { g_arena_rc_skips = 0u; }
void flick_rc_record_arena_skip(uint64_t count) { g_arena_rc_skips += count; }

static void record_alloc(uint32_t size) {
#ifndef __wasm__
    if (__builtin_expect(__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED), 0)) {
        (void)__atomic_add_fetch(&g_stats.allocations, 1u, __ATOMIC_RELAXED);
        uint64_t la = __atomic_add_fetch(&g_stats.live_allocations, 1u, __ATOMIC_RELAXED);
        uint64_t lb = __atomic_add_fetch(&g_stats.live_bytes, (uint64_t)size, __ATOMIC_RELAXED);
        uint64_t pa = __atomic_load_n(&g_stats.peak_live_allocations, __ATOMIC_RELAXED);
        while (la > pa && !__atomic_compare_exchange_n(&g_stats.peak_live_allocations, &pa, la, 1, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {}
        uint64_t pb = __atomic_load_n(&g_stats.peak_live_bytes, __ATOMIC_RELAXED);
        while (lb > pb && !__atomic_compare_exchange_n(&g_stats.peak_live_bytes, &pb, lb, 1, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {}
        return;
    }
#endif
    g_stats.allocations += 1u; g_stats.live_allocations += 1u; g_stats.live_bytes += (uint64_t)size;
    if (g_stats.live_allocations > g_stats.peak_live_allocations) { g_stats.peak_live_allocations = g_stats.live_allocations; }
    if (g_stats.live_bytes > g_stats.peak_live_bytes) { g_stats.peak_live_bytes = g_stats.live_bytes; }
}

static void record_free(uint32_t size) {
#ifndef __wasm__
    if (__builtin_expect(__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED), 0)) {
        (void)__atomic_add_fetch(&g_stats.frees, 1u, __ATOMIC_RELAXED);
        (void)__atomic_sub_fetch(&g_stats.live_allocations, 1u, __ATOMIC_RELAXED);
        (void)__atomic_sub_fetch(&g_stats.live_bytes, (uint64_t)size, __ATOMIC_RELAXED);
        return;
    }
#endif
    g_stats.frees += 1u;
    if (g_stats.live_allocations > 0u) { g_stats.live_allocations -= 1u; }
    g_stats.live_bytes = g_stats.live_bytes >= (uint64_t)size ? g_stats.live_bytes - (uint64_t)size : 0u;
}

flick_header_t *flick_rc_alloc(uint32_t total_size, uint16_t tag, flick_drop_fn drop) {
    if (total_size < (uint32_t)sizeof(flick_header_t)) total_size = (uint32_t)sizeof(flick_header_t);
    uint16_t flags = FLICK_FLAG_NONE;
    flick_header_t *hdr = (flick_header_t *)FLICK_ALLOC_RAW(total_size, &flags);
    if (hdr == NULL) return NULL;
    hdr->rc = 1u; hdr->tag = tag; hdr->flags = flags; hdr->size = total_size; hdr->arena_gen = 0u; hdr->drop = drop;
    record_alloc(total_size);
    return hdr;
}

flick_header_t *flick_rc_retain(flick_header_t *obj) {
    if (obj == NULL) return NULL;
    if ((obj->flags & (FLICK_FLAG_STATIC | FLICK_FLAG_ARENA)) != 0u) {
        if ((obj->flags & FLICK_FLAG_ARENA) != 0u) g_arena_rc_skips += 1u;
        return obj;
    }
#ifndef __wasm__
    if (__builtin_expect(__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED), 0)) {
        if (__atomic_load_n(&obj->rc, __ATOMIC_RELAXED) != UINT32_MAX) (void)__atomic_add_fetch(&obj->rc, 1u, __ATOMIC_RELAXED);
        return obj;
    }
#endif
    if (obj->rc != UINT32_MAX) obj->rc += 1u;
    return obj;
}

bool flick_rc_is_unique(const flick_header_t *obj) {
    if (obj == NULL) return false;
    if ((obj->flags & (FLICK_FLAG_STATIC | FLICK_FLAG_ARENA)) != 0u) {
        if ((obj->flags & FLICK_FLAG_ARENA) != 0u) g_arena_rc_skips += 1u;
        return false;
    }
#ifndef __wasm__
    if (__builtin_expect(__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED), 0)) return __atomic_load_n(&obj->rc, __ATOMIC_ACQUIRE) == 1u;
#endif
    return obj->rc == 1u;
}

/* Bounded-stack deferred release queue prevents stack overflow on deep chains. */
#define FLICK_DROP_MAX_DEPTH 64u

#ifdef __wasm__
static uint32_t g_drop_depth = 0u;
#define FLICK_WASM_DROP_STACK_CAP 4096u
static flick_header_t *g_drop_stack[FLICK_WASM_DROP_STACK_CAP];
static size_t g_drop_stack_len = 0u;

static bool flick_drop_push(flick_header_t *obj) {
    if (g_drop_stack_len >= FLICK_WASM_DROP_STACK_CAP) return false;
    g_drop_stack[g_drop_stack_len++] = obj;
    return true;
}
#else
static bool flick_drop_push(flick_header_t *obj) {
    if (g_drop_stack_len == g_drop_stack_cap) {
        size_t next_cap = g_drop_stack_cap == 0u ? 256u : g_drop_stack_cap * 2u;
        flick_header_t **next = (flick_header_t **)realloc(g_drop_stack, next_cap * sizeof(flick_header_t *));
        if (next == NULL) return false;
        g_drop_stack = next; g_drop_stack_cap = next_cap;
    }
    g_drop_stack[g_drop_stack_len++] = obj;
    return true;
}
#endif

static void flick_rc_destroy_one(flick_header_t *obj) {
    uint32_t sz = obj->size;
    uint16_t flags = obj->flags;
    flick_drop_fn drop = obj->drop;
    obj->rc = 0u;
    if (drop != NULL) drop(obj);
    record_free(sz);
    FLICK_FREE_RAW(obj, sz, flags);
}

void flick_rc_release(flick_header_t *obj) {
    if (obj == NULL) return;
    if ((obj->flags & (FLICK_FLAG_STATIC | FLICK_FLAG_ARENA)) != 0u) {
        if ((obj->flags & FLICK_FLAG_ARENA) != 0u) g_arena_rc_skips += 1u;
        return;
    }
#ifndef __wasm__
    if (__builtin_expect(__atomic_load_n(&g_rc_mt, __ATOMIC_RELAXED), 0)) {
        if (__atomic_sub_fetch(&obj->rc, 1u, __ATOMIC_ACQ_REL) == 0u) flick_rc_destroy_one(obj);
        return;
    }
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
        uint16_t slab_bit = token->flags & (uint16_t)FLICK_FLAG_SLAB;
        token->rc = 1u; token->tag = tag; token->flags = (uint16_t)(FLICK_FLAG_UNIQUE_REUSED | slab_bit); token->drop = drop;
        g_stats.reuses += 1u;
        return token;
    }
    if (token != NULL) {
        uint32_t old_size = token->size; uint16_t old_flags = token->flags;
        record_free(old_size);
        FLICK_FREE_RAW(token, old_size, old_flags);
    }
    return flick_rc_alloc(total_size, tag, drop);
}

flick_val_t flick_val_retain(flick_val_t val) {
    if (val.kind == FLICK_VAL_OBJ && val.as.obj != NULL) (void)flick_rc_retain(val.as.obj);
    return val;
}

void flick_val_release(flick_val_t val) {
    if (val.kind == FLICK_VAL_OBJ && val.as.obj != NULL) flick_rc_release(val.as.obj);
}

static void drop_adt(flick_header_t *hdr) {
    flick_adt_t *adt = (flick_adt_t *)hdr;
    for (uint32_t i = 0u; i < adt->field_count; ++i) {
        flick_val_release(adt->fields[i]); adt->fields[i] = flick_val_unit();
    }
}

static uint32_t adt_total_size(uint32_t field_count) {
    size_t extra = field_count > 1u ? (size_t)(field_count - 1u) * sizeof(flick_val_t) : 0u;
    return (uint32_t)(sizeof(flick_adt_t) + extra);
}

flick_adt_t *flick_adt_new(uint32_t ctor_tag, uint32_t field_count, const flick_val_t *fields) {
    return flick_adt_reuse(NULL, ctor_tag, field_count, fields);
}

flick_adt_t *flick_adt_reuse(flick_header_t *token, uint32_t ctor_tag, uint32_t field_count, const flick_val_t *fields) {
    flick_adt_t *adt = (flick_adt_t *)flick_rc_reuse(token, adt_total_size(field_count), FLICK_TAG_ADT, drop_adt);
    if (adt == NULL) { return NULL; }
    adt->ctor_tag = ctor_tag; adt->field_count = field_count;
    for (uint32_t i = 0u; i < field_count; ++i) { adt->fields[i] = fields != NULL ? fields[i] : flick_val_unit(); }
    return adt;
}

uint32_t flick_adt_tag(const flick_adt_t *adt) { return adt != NULL ? adt->ctor_tag : 0u; }
uint32_t flick_adt_field_count(const flick_adt_t *adt) { return adt != NULL ? adt->field_count : 0u; }
flick_val_t flick_adt_field_borrow(const flick_adt_t *adt, uint32_t index) {
    return (adt == NULL || index >= adt->field_count) ? flick_val_unit() : adt->fields[index];
}

static void drop_closure(flick_header_t *hdr) {
    flick_closure_t *cl = (flick_closure_t *)hdr;
    for (uint32_t i = 0u; i < cl->env_len; ++i) { flick_val_release(cl->env[i]); cl->env[i] = flick_val_unit(); }
}

flick_closure_t *flick_closure_new(flick_closure_fn entry, uint32_t arity, uint32_t env_len, const flick_val_t *captures) {
    if (entry == NULL) { return NULL; }
    size_t extra = env_len > 1u ? (size_t)(env_len - 1u) * sizeof(flick_val_t) : 0u;
    flick_closure_t *cl = (flick_closure_t *)flick_rc_alloc((uint32_t)(sizeof(flick_closure_t) + extra), FLICK_TAG_CLOSURE, drop_closure);
    if (cl == NULL) { return NULL; }
    cl->entry = entry; cl->arity = arity; cl->env_len = env_len;
    for (uint32_t i = 0u; i < env_len; ++i) { cl->env[i] = captures != NULL ? captures[i] : flick_val_unit(); }
    return cl;
}

flick_val_t flick_closure_call(flick_closure_t *cl, flick_val_t arg, flick_error_t *err_out) {
    if (err_out != NULL) { *err_out = flick_error_ok(); }
    if (cl == NULL || cl->entry == NULL) {
        if (err_out != NULL) { *err_out = flick_error_make(FLICK_ERR_INVALID_ARG, 1, "null closure"); }
        return flick_val_unit();
    }
    return cl->entry(cl, arg, err_out);
}

static void drop_ref(flick_header_t *hdr) {
    flick_ref_t *ref = (flick_ref_t *)hdr;
    flick_val_t val = ref->value; ref->value = flick_val_unit();
    flick_val_release(val);
}

flick_ref_t *flick_ref_new(flick_val_t initial) {
    flick_ref_t *ref = (flick_ref_t *)flick_rc_alloc((uint32_t)sizeof(flick_ref_t), FLICK_TAG_REF, drop_ref);
    if (ref == NULL) { flick_val_release(initial); return NULL; }
    ref->value = initial;
    return ref;
}

flick_val_t flick_ref_get_retained(const flick_ref_t *ref) {
    return ref == NULL ? flick_val_unit() : flick_val_retain(ref->value);
}

void flick_ref_set(flick_ref_t *ref, flick_val_t next_value) {
    if (ref == NULL) { flick_val_release(next_value); return; }
    flick_val_t old = ref->value; ref->value = next_value;
    flick_val_release(old);
}

static bool reaches_target(const flick_header_t *root, const flick_header_t *target, uint32_t depth) {
    if (root == NULL || depth > 256u) return false;
    if (root == target) return true;
    if (root->tag == FLICK_TAG_REF) {
        const flick_ref_t *ref = (const flick_ref_t *)root;
        return ref->value.kind == FLICK_VAL_OBJ && reaches_target(ref->value.as.obj, target, depth + 1u);
    }
    if (root->tag == FLICK_TAG_ADT) {
        const flick_adt_t *adt = (const flick_adt_t *)root;
        for (uint32_t i = 0u; i < adt->field_count; ++i) {
            if (adt->fields[i].kind == FLICK_VAL_OBJ && reaches_target(adt->fields[i].as.obj, target, depth + 1u)) return true;
        }
        return false;
    }
    if (root->tag == FLICK_TAG_CLOSURE) {
        const flick_closure_t *cl = (const flick_closure_t *)root;
        for (uint32_t i = 0u; i < cl->env_len; ++i) {
            if (cl->env[i].kind == FLICK_VAL_OBJ && reaches_target(cl->env[i].as.obj, target, depth + 1u)) return true;
        }
    }
    return false;
}

flick_error_t flick_ref_set_acyclic(flick_ref_t *ref, flick_val_t next_value) {
    if (ref == NULL) { flick_val_release(next_value); return flick_error_make(FLICK_ERR_INVALID_ARG, 1, "null ref"); }
    if (next_value.kind == FLICK_VAL_OBJ && reaches_target(next_value.as.obj, &ref->header, 0u)) {
        g_stats.ref_cycles_detected += 1u;
        flick_val_release(next_value);
        return flick_error_make(FLICK_ERR_CYCLE_POLICY, 1, "M3 cycle policy: Ref write would form a reference cycle");
    }
    flick_ref_set(ref, next_value);
    return flick_error_ok();
}

void flick_ref_clear(flick_ref_t *ref) { flick_ref_set(ref, flick_val_unit()); }

static void drop_foreign(flick_header_t *hdr) {
    flick_foreign_box_t *box = (flick_foreign_box_t *)hdr;
    void *payload = box->payload; void (*fin)(void *) = box->finalizer;
    box->payload = NULL; box->finalizer = NULL;
    if (fin != NULL) { fin(payload); }
}

flick_foreign_box_t *flick_foreign_new(void *payload, void (*finalizer)(void *payload)) {
    flick_foreign_box_t *box = (flick_foreign_box_t *)flick_rc_alloc((uint32_t)sizeof(flick_foreign_box_t), FLICK_TAG_FOREIGN, drop_foreign);
    if (box == NULL) { if (finalizer != NULL) { finalizer(payload); } return NULL; }
    box->payload = payload; box->finalizer = finalizer;
    return box;
}

void *flick_foreign_payload(const flick_foreign_box_t *box) { return box != NULL ? box->payload : NULL; }
