/*
 * The allocator of a freestanding wasm32 module: a bump pointer over linear
 * memory and one list of freed blocks, without WASI or libc. Part of `rc.c`,
 * whose counters it updates.
 */
#ifndef FLICK_WASM_ALLOC_H
#define FLICK_WASM_ALLOC_H

extern unsigned char __heap_base;
typedef struct wasm_free_block { uint32_t size; struct wasm_free_block *next; } wasm_free_block_t;

/* More than any memory has room for, and a size that the sums below cannot wrap. */
#define WASM_LARGEST (UINT32_MAX - 64u)

static uintptr_t g_wasm_heap_pos = 0u;
static wasm_free_block_t *g_wasm_freelist = NULL;
static uint32_t g_wasm_grown_pages = 0u;

static void wasm_zero(void *dst, size_t n) { unsigned char *p = (unsigned char *)dst; for (size_t i = 0u; i < n; ++i) p[i] = 0u; }
/* Sums in 64 bits: a request near 2 GiB after another one would wrap an address. */
static bool wasm_ensure_heap(size_t total) {
    if (g_wasm_heap_pos == 0u) g_wasm_heap_pos = ((uintptr_t)&__heap_base + 15u) & ~(uintptr_t)15u;
    uint64_t end = (uint64_t)g_wasm_heap_pos + (uint64_t)total;
    uint64_t have = (uint64_t)__builtin_wasm_memory_size(0) * 65536u;
    if (end > UINT32_MAX) return false;
    if (end > have) {
        size_t need_pages = (size_t)((end - have + 65535u) / 65536u);
        if (__builtin_wasm_memory_grow(0, need_pages) == (size_t)-1) return false;
        g_wasm_grown_pages += (uint32_t)need_pages;
    }
    return true;
}
uint32_t flick_memory_grown_pages(void) { return g_wasm_grown_pages; }
/* NULL when memory ends. */
void *flick_wasm_page_alloc(size_t bytes) {
    if (bytes > WASM_LARGEST) return NULL;
    size_t aligned = (bytes + 15u) & ~(size_t)15u;
    if (aligned == 0u) aligned = 16u;
    if (!wasm_ensure_heap(aligned)) return NULL;
    void *base = (void *)g_wasm_heap_pos; g_wasm_heap_pos += aligned; return base;
}
static void *flick_wasm_alloc_raw(size_t raw) {
    if (raw > WASM_LARGEST) return NULL;
    size_t alloc_sz = (raw + 15u) & ~(size_t)15u;
    if (alloc_sz < 16u) alloc_sz = 16u;
    wasm_free_block_t **prev = &g_wasm_freelist;
    for (wasm_free_block_t *cur = g_wasm_freelist; cur != NULL; cur = cur->next) {
        if ((size_t)cur->size >= alloc_sz && (size_t)cur->size - alloc_sz <= alloc_sz) {
            *prev = cur->next; g_stats.pool_reuses += 1u; return ((unsigned char *)cur) + 16u;
        }
        prev = &cur->next;
    }
    if (!wasm_ensure_heap(alloc_sz + 16u)) return NULL;
    wasm_free_block_t *blk = (wasm_free_block_t *)g_wasm_heap_pos;
    g_wasm_heap_pos += alloc_sz + 16u; blk->size = (uint32_t)alloc_sz; blk->next = NULL;
    return ((unsigned char *)blk) + 16u;
}
/* NULL when memory ends, for a caller that has an answer without it. */
void *flick_wasm_try_calloc(size_t count, size_t size) {
    uint64_t raw = (uint64_t)count * size;
    void *p = raw > WASM_LARGEST ? NULL : flick_wasm_alloc_raw((size_t)raw);
    if (p != NULL) wasm_zero(p, (size_t)raw);
    return p;
}
/* Stops the instance when memory ends: address 0 is memory too, and a program
 * would write there and go on. */
void *flick_wasm_calloc(size_t count, size_t size) {
    void *p = flick_wasm_try_calloc(count, size);
    if (p == NULL) __builtin_trap();
    return p;
}
void flick_wasm_free(void *ptr) {
    if (ptr == NULL) return;
    wasm_free_block_t *blk = (wasm_free_block_t *)(((unsigned char *)ptr) - 16u);
    blk->next = g_wasm_freelist; g_wasm_freelist = blk;
}

#endif
