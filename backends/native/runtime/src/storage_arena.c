/*
 * Budgeted `Arena` (`PlacedArena`, `Arena.Buffer`), `BufferPool`, and
 * `Static.area` runtime matching `runtime/src/core/{Arena,BufferPool}.ts`.
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_storage.h"

enum {
    FLICK_ARENA_SLOT_BYTES = 16,
    FLICK_ARENA_BASE_ALIGN = 8
};

static const int32_t g_elem_widths[7] = { 1, 2, 4, 4, 8, 4, 8 };

typedef struct flick_par_bufpool flick_par_bufpool_t;

typedef struct flick_par_abuf {
    flick_header_t header;
    flick_par_arena_t *arena;
    flick_par_bufpool_t *pool;
    int32_t pool_slot_idx;
    int32_t start;
    int32_t count;
    int32_t code;
} flick_par_abuf_t;

struct flick_par_bufpool {
    flick_header_t header;
    pthread_mutex_t mu;
    int32_t slot_count;
    int32_t free_count;
    /* who took the last lease and has a finalizer that returns what it holds */
    void *borrower;
    flick_par_abuf_t **slots;
    void **holders;
    uint8_t *zero_on_return;
};

static void drop_par_abuf(flick_header_t *hdr) {
    flick_par_abuf_t *b = (flick_par_abuf_t *)hdr;
    if (b->arena != NULL) { flick_rc_release(&b->arena->header); b->arena = NULL; }
    FLICK_RECORD_GIVEN(sizeof(flick_par_abuf_t));
}

/* The record of a pool and its tables: a slot, its holder and a flag. */
static size_t bufpool_bytes(const flick_par_bufpool_t *p) {
    return sizeof(flick_par_bufpool_t)
        + (size_t)p->slot_count * (2u * sizeof(void *) + sizeof(uint8_t));
}

static void drop_par_bufpool(flick_header_t *hdr) {
    flick_par_bufpool_t *p = (flick_par_bufpool_t *)hdr;
    if (p->slots != NULL) {
        for (int32_t i = 0; i < p->slot_count; ++i) {
            if (p->slots[i] != NULL) {
                p->slots[i]->pool = NULL;
                flick_rc_release(&p->slots[i]->header);
            }
        }
        free(p->slots);
    }
    free(p->holders);
    free(p->zero_on_return);
    FLICK_RECORD_GIVEN(bufpool_bytes(p));
    pthread_mutex_destroy(&p->mu);
}

static void abuf_write_raw_locked(uint8_t *block, int32_t at, int32_t code, uint64_t v) {
    switch (code) {
    case 0: block[at] = (uint8_t)v; break;
    case 1: { uint16_t u = (uint16_t)v; memcpy(block + at, &u, 2u); break; }
    case 2: case 3: case 5: { uint32_t u = (uint32_t)v; memcpy(block + at, &u, 4u); break; }
    default: memcpy(block + at, &v, 8u); break;
    }
}

static uint64_t abuf_read_raw_locked(const uint8_t *block, int32_t at, int32_t code) {
    switch (code) {
    case 0: return (uint64_t)block[at];
    case 1: { uint16_t u = 0u; memcpy(&u, block + at, 2u); return (uint64_t)u; }
    case 2: case 3: case 5: { uint32_t u = 0u; memcpy(&u, block + at, 4u); return (uint64_t)u; }
    default: { uint64_t u = 0u; memcpy(&u, block + at, 8u); return u; }
    }
}

/* ---------------- Budgeted `Arena` ---------------- */

void *flick_par_arena_support(int32_t code) {
    if (code == 0 || code == FLICK_LINEAR_LOCATION) return flick_utf16_from_ascii("", 0u);
    const char *loc = "this location";
    if (code == 1) loc = "WebAssembly linear memory";
    else if (code == 2) loc = "internal RAM";
    else if (code == 3) loc = "external RAM";
    else if (code == 4) loc = "read-only flash";
    char msg[96];
    size_t p = 0u;
    const char *pref = FLICK_LINEAR_LOCATION < 0 ? "native has no allocator for " : "native/wasm32 has no allocator for ";
    while (pref[p] != '\0') { msg[p] = pref[p]; ++p; }
    size_t q = 0u;
    while (loc[q] != '\0' && p + 1u < sizeof(msg)) { msg[p++] = loc[q++]; }
    return flick_utf16_from_ascii(msg, (uint32_t)p);
}

static flick_par_arena_t *alloc_placed_arena(int32_t bytes, int attach_scope, void *scope_ptr) {
    if (bytes < 1) return NULL;
    uint8_t *blk = (uint8_t *)calloc(1u, (size_t)bytes);
    if (blk == NULL) return NULL;
    flick_par_arena_t *a = attach_scope
        ? (flick_par_arena_t *)flick_par_arena_make(scope_ptr)
        : (flick_par_arena_t *)flick_par_arena_make_detached();
    FLICK_PAYLOAD_TAKEN(bytes);
    a->block = blk;
    a->budget = (int64_t)bytes;
    a->offset = 0;
    a->requests = 0;
    return a;
}

void *flick_par_arena_make_in(void *scope_ptr, int32_t code, int32_t bytes) {
    if ((code != 0 && code != FLICK_LINEAR_LOCATION) || bytes < 1) return NULL;
    return alloc_placed_arena(bytes, 1, scope_ptr);
}

int32_t flick_par_arena_remaining(void *arena_ptr) {
    flick_par_arena_t *a = (flick_par_arena_t *)arena_ptr;
    if (a == NULL) return 0;
    pthread_mutex_lock(&a->mu);
    int64_t rem = a->budget - a->offset - (int64_t)FLICK_ARENA_SLOT_BYTES * a->requests;
    pthread_mutex_unlock(&a->mu);
    flick_rc_release(&a->header);
    return (int32_t)rem;
}

int32_t flick_par_arena_offset(void *arena_ptr) {
    flick_par_arena_t *a = (flick_par_arena_t *)arena_ptr;
    if (a == NULL) return 0;
    pthread_mutex_lock(&a->mu);
    int64_t off = a->offset;
    pthread_mutex_unlock(&a->mu);
    flick_rc_release(&a->header);
    return (int32_t)off;
}

void *flick_par_arena_place(void *arena_ptr, uint64_t val_bits, uint32_t val_is_ptr) {
    flick_par_arena_t *a = (flick_par_arena_t *)arena_ptr;
    if (a == NULL) return NULL;
    pthread_mutex_lock(&a->mu);
    if (a->closed != 0) {
        pthread_mutex_unlock(&a->mu);
        if ((val_is_ptr & 1u) != 0u && val_bits != 0u) {
            flick_rc_release((flick_header_t *)(uintptr_t)val_bits);
        }
        flick_rc_release(&a->header);
        flick_effect_die(flick_utf16_from_ascii("arena is closed", 15u));
    }
    int64_t rem = a->budget - a->offset - (int64_t)FLICK_ARENA_SLOT_BYTES * a->requests;
    if (rem < (int64_t)FLICK_ARENA_SLOT_BYTES) {
        pthread_mutex_unlock(&a->mu);
        flick_rc_release(&a->header);
        return NULL;
    }
    a->requests += 1;
    pthread_mutex_unlock(&a->mu);
    return flick_par_arena_alloc(a, val_bits, val_is_ptr);
}

static flick_par_abuf_t *arena_buffer_in_locked(
    flick_par_arena_t *a, int32_t spec, int32_t count, uint64_t fill_bits
) {
    int32_t align = spec / 8;
    int32_t code = spec % 8;
    if (code < 0 || code >= 7 || count < 0) return NULL;
    int32_t width = g_elem_widths[code];
    if (align < width || (align & (align - 1)) != 0) return NULL;
    if (a->closed != 0 || a->block == NULL) return NULL;
    int64_t rem = a->budget - a->offset - (int64_t)FLICK_ARENA_SLOT_BYTES * a->requests;
    int64_t pad = ((int64_t)align - (a->offset % (int64_t)align)) % (int64_t)align;
    int64_t start = a->offset + pad;
    int64_t bytes = (int64_t)count * (int64_t)width;
    if (pad + bytes + (int64_t)FLICK_ARENA_SLOT_BYTES > rem) return NULL;
    a->offset = start + bytes;
    a->requests += 1;
    for (int32_t i = 0; i < count; ++i) {
        abuf_write_raw_locked(a->block, (int32_t)start + i * width, code, fill_bits);
    }
    flick_par_abuf_t *b = (flick_par_abuf_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_abuf_t), FLICK_TAG_FOREIGN, drop_par_abuf);
    if (b == NULL) abort();
    FLICK_RECORD_TAKEN(sizeof(flick_par_abuf_t));
    (void)flick_rc_retain(&a->header);
    b->arena = a;
    b->pool = NULL;
    b->pool_slot_idx = -1;
    b->start = (int32_t)start;
    b->count = count;
    b->code = code;
    return b;
}

void *flick_par_arena_buffer_in(void *arena_ptr, int32_t spec, int32_t count, uint64_t fill_bits) {
    flick_par_arena_t *a = (flick_par_arena_t *)arena_ptr;
    if (a == NULL) return NULL;
    pthread_mutex_lock(&a->mu);
    if (a->closed != 0 || a->block == NULL) {
        pthread_mutex_unlock(&a->mu);
        flick_rc_release(&a->header);
        flick_effect_die(flick_utf16_from_ascii("arena is closed", 15u));
    }
    flick_par_abuf_t *b = arena_buffer_in_locked(a, spec, count, fill_bits);
    pthread_mutex_unlock(&a->mu);
    flick_rc_release(&a->header);
    return b;
}

int32_t flick_par_abuf_capacity(const void *buf_ptr) {
    const flick_par_abuf_t *b = (const flick_par_abuf_t *)buf_ptr;
    return b != NULL ? b->count : 0;
}

int32_t flick_par_abuf_code(const void *buf_ptr) {
    const flick_par_abuf_t *b = (const flick_par_abuf_t *)buf_ptr;
    return b != NULL ? b->code : 3;
}

typedef struct abuf_b8  { flick_header_t h; int32_t tag; uint8_t  v; } abuf_b8_t;
typedef struct abuf_b16 { flick_header_t h; int32_t tag; uint16_t v; } abuf_b16_t;
typedef struct abuf_b32 { flick_header_t h; int32_t tag; uint32_t v; } abuf_b32_t;
typedef struct abuf_b64 { flick_header_t h; int32_t tag; uint64_t v; } abuf_b64_t;

uint64_t flick_par_abuf_unbox_val(int32_t code, const void *boxed) {
    if (boxed == NULL) return 0u;
    switch (code) {
    case 0: return (uint64_t)((const abuf_b8_t *)boxed)->v;
    case 1: return (uint64_t)((const abuf_b16_t *)boxed)->v;
    case 2: case 3: case 5: return (uint64_t)((const abuf_b32_t *)boxed)->v;
    default: return ((const abuf_b64_t *)boxed)->v;
    }
}

void *flick_par_abuf_box_val(int32_t code, uint64_t raw) {
    switch (code) {
    case 0: {
        abuf_b8_t *b = (abuf_b8_t *)flick_rc_alloc((uint32_t)sizeof(abuf_b8_t), FLICK_TAG_BOX, NULL);
        if (b == NULL) abort();
        b->tag = 0; b->v = (uint8_t)raw; return b;
    }
    case 1: {
        abuf_b16_t *b = (abuf_b16_t *)flick_rc_alloc((uint32_t)sizeof(abuf_b16_t), FLICK_TAG_BOX, NULL);
        if (b == NULL) abort();
        b->tag = 0; b->v = (uint16_t)raw; return b;
    }
    case 2: case 3: case 5: {
        abuf_b32_t *b = (abuf_b32_t *)flick_rc_alloc((uint32_t)sizeof(abuf_b32_t), FLICK_TAG_BOX, NULL);
        if (b == NULL) abort();
        b->tag = 0; b->v = (uint32_t)raw; return b;
    }
    default: {
        abuf_b64_t *b = (abuf_b64_t *)flick_rc_alloc((uint32_t)sizeof(abuf_b64_t), FLICK_TAG_BOX, NULL);
        if (b == NULL) abort();
        b->tag = 0; b->v = raw; return b;
    }
    }
}

int32_t flick_par_abuf_alignment(const void *buf_ptr) {
    const flick_par_abuf_t *b = (const flick_par_abuf_t *)buf_ptr;
    if (b == NULL) return 1;
    if (b->start == 0) return FLICK_ARENA_BASE_ALIGN;
    int32_t low = b->start & -b->start;
    return low > FLICK_ARENA_BASE_ALIGN ? FLICK_ARENA_BASE_ALIGN : low;
}

uint64_t flick_par_abuf_read_u64(const void *buf_ptr, int32_t idx) {
    const flick_par_abuf_t *b = (const flick_par_abuf_t *)buf_ptr;
    if (b == NULL || b->arena == NULL) flick_effect_die(flick_utf16_from_ascii("arena is closed", 15u));
    flick_par_arena_t *a = b->arena;
    pthread_mutex_lock(&a->mu);
    if (a->closed != 0 || a->block == NULL) {
        pthread_mutex_unlock(&a->mu);
        flick_effect_die(flick_utf16_from_ascii("arena is closed", 15u));
    }
    if (idx < 0 || idx >= b->count) {
        pthread_mutex_unlock(&a->mu);
        flick_effect_die(flick_utf16_from_ascii("arena buffer index out of range", 31u));
    }
    uint64_t v = abuf_read_raw_locked(a->block, b->start + idx * g_elem_widths[b->code], b->code);
    pthread_mutex_unlock(&a->mu);
    return v;
}

void flick_par_abuf_write_u64(void *buf_ptr, int32_t idx, uint64_t val_bits) {
    flick_par_abuf_t *b = (flick_par_abuf_t *)buf_ptr;
    if (b == NULL || b->arena == NULL) flick_effect_die(flick_utf16_from_ascii("arena is closed", 15u));
    flick_par_arena_t *a = b->arena;
    pthread_mutex_lock(&a->mu);
    if (a->closed != 0 || a->block == NULL) {
        pthread_mutex_unlock(&a->mu);
        flick_effect_die(flick_utf16_from_ascii("arena is closed", 15u));
    }
    if (idx < 0 || idx >= b->count) {
        pthread_mutex_unlock(&a->mu);
        flick_effect_die(flick_utf16_from_ascii("arena buffer index out of range", 31u));
    }
    abuf_write_raw_locked(a->block, b->start + idx * g_elem_widths[b->code], b->code, val_bits);
    pthread_mutex_unlock(&a->mu);
}

void *flick_par_abuf_elements(const void *buf_ptr) {
    const flick_par_abuf_t *b = (const flick_par_abuf_t *)buf_ptr;
    if (b == NULL || b->arena == NULL) flick_effect_die(flick_utf16_from_ascii("arena is closed", 15u));
    flick_par_arena_t *a = b->arena;
    pthread_mutex_lock(&a->mu);
    if (a->closed != 0 || a->block == NULL) {
        pthread_mutex_unlock(&a->mu);
        flick_effect_die(flick_utf16_from_ascii("arena is closed", 15u));
    }
    uint32_t w = (uint32_t)g_elem_widths[b->code];
    uint32_t n = (uint32_t)b->count;
    flick_array_t *arr = flick_array_new(n, n, w, 0u, FLICK_TAG_LIST);
    if (arr == NULL) abort();
    if (n > 0u) memcpy(flick_array_data(arr), a->block + b->start, (size_t)n * (size_t)w);
    pthread_mutex_unlock(&a->mu);
    return arr;
}

/* ---------------- `BufferPool` & `Static.area` ---------------- */

static void zero_slot_locked(flick_par_abuf_t *slot) {
    flick_par_arena_t *a = slot->arena;
    if (a == NULL) return;
    pthread_mutex_lock(&a->mu);
    if (a->closed == 0 && a->block != NULL) {
        memset(a->block + slot->start, 0, (size_t)slot->count * (size_t)g_elem_widths[slot->code]);
    }
    pthread_mutex_unlock(&a->mu);
}

static void return_slot_locked(flick_par_bufpool_t *p, int32_t idx) {
    if (p->zero_on_return[idx] != 0u) {
        zero_slot_locked(p->slots[idx]);
        p->zero_on_return[idx] = 0u;
    }
    p->holders[idx] = NULL;
    p->free_count += 1;
}

static flick_par_bufpool_t *make_bufpool_on(
    flick_par_arena_t *a, int32_t spec, int32_t elem_count, int32_t slot_count, uint64_t fill_bits
) {
    int32_t align = spec / 8;
    int32_t code = spec % 8;
    if (code < 0 || code >= 7 || elem_count < 0 || slot_count < 1) return NULL;
    int32_t width = g_elem_widths[code];
    if (align < width || (align & (align - 1)) != 0) return NULL;
    pthread_mutex_lock(&a->mu);
    if (a->closed != 0 || a->block == NULL) {
        pthread_mutex_unlock(&a->mu);
        flick_effect_die(flick_utf16_from_ascii("arena is closed", 15u));
    }
    int64_t rem = a->budget - a->offset - (int64_t)FLICK_ARENA_SLOT_BYTES * a->requests;
    int64_t at = a->offset;
    int64_t total = (int64_t)FLICK_ARENA_SLOT_BYTES;
    int64_t payload = (int64_t)elem_count * (int64_t)width;
    for (int32_t k = 0; k < slot_count; ++k) {
        int64_t pad = ((int64_t)align - (at % (int64_t)align)) % (int64_t)align;
        at += pad + payload;
        total += pad + payload + (int64_t)FLICK_ARENA_SLOT_BYTES;
    }
    if (total > rem) {
        pthread_mutex_unlock(&a->mu);
        return NULL;
    }
    a->requests += 1;
    flick_par_bufpool_t *p = (flick_par_bufpool_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_par_bufpool_t), FLICK_TAG_FOREIGN, drop_par_bufpool);
    if (p == NULL) abort();
    pthread_mutex_init(&p->mu, NULL);
    p->slot_count = slot_count;
    p->free_count = slot_count;
    p->borrower = NULL;
    p->slots = (flick_par_abuf_t **)calloc((size_t)slot_count, sizeof(flick_par_abuf_t *));
    p->holders = (void **)calloc((size_t)slot_count, sizeof(void *));
    p->zero_on_return = (uint8_t *)calloc((size_t)slot_count, sizeof(uint8_t));
    if (p->slots == NULL || p->holders == NULL || p->zero_on_return == NULL) abort();
    FLICK_RECORD_TAKEN(bufpool_bytes(p));
    for (int32_t k = 0; k < slot_count; ++k) {
        flick_par_abuf_t *sl = arena_buffer_in_locked(a, spec, elem_count, fill_bits);
        if (sl == NULL) abort();
        sl->pool = p;
        sl->pool_slot_idx = k;
        p->slots[k] = sl;
    }
    pthread_mutex_unlock(&a->mu);
    return p;
}

void *flick_par_bpool_make(
    void *arena_ptr, int32_t spec, int32_t elem_count, int32_t slot_count, uint64_t fill_bits
) {
    flick_par_arena_t *a = (flick_par_arena_t *)arena_ptr;
    if (a == NULL) return NULL;
    flick_par_bufpool_t *p = make_bufpool_on(a, spec, elem_count, slot_count, fill_bits);
    flick_rc_release(&a->header);
    return p;
}

void *flick_par_static_area(int32_t spec, int32_t elem_count, uint64_t fill_bits) {
    int32_t align = spec / 8;
    int32_t code = spec % 8;
    int32_t w = (code >= 0 && code < 7) ? g_elem_widths[code] : 1;
    int32_t bytes = 2 * FLICK_ARENA_SLOT_BYTES + (align > 0 ? align : 0) + elem_count * w;
    if (bytes < 32) bytes = 32;
    flick_par_arena_t *a = alloc_placed_arena(bytes, 0, NULL);
    if (a == NULL) abort();
    flick_par_bufpool_t *p = make_bufpool_on(a, spec, elem_count, 1, fill_bits);
    flick_rc_release(&a->header);
    if (p == NULL) abort();
    return p;
}

int32_t flick_par_bpool_free(void *pool_ptr) {
    flick_par_bufpool_t *p = (flick_par_bufpool_t *)pool_ptr;
    if (p == NULL) return 0;
    pthread_mutex_lock(&p->mu);
    int32_t n = p->free_count;
    pthread_mutex_unlock(&p->mu);
    flick_rc_release(&p->header);
    return n;
}

typedef struct bpool_reclaim_box {
    flick_header_t header;
    flick_par_bufpool_t *pool;
    void *holder;
} bpool_reclaim_box_t;

static void drop_reclaim_box(flick_header_t *hdr) {
    bpool_reclaim_box_t *rb = (bpool_reclaim_box_t *)hdr;
    if (rb->pool != NULL) { flick_rc_release(&rb->pool->header); rb->pool = NULL; }
    FLICK_RECORD_GIVEN(sizeof(bpool_reclaim_box_t));
}

/* Returns every slot the holder still has, when it closes. */
static void bpool_scope_reclaim(void *cl_ptr, void *exit_ptr) {
    (void)exit_ptr;
    bpool_reclaim_box_t *rb = (bpool_reclaim_box_t *)cl_ptr;
    if (rb == NULL || rb->pool == NULL) return;
    flick_par_bufpool_t *p = rb->pool;
    pthread_mutex_lock(&p->mu);
    if (p->borrower == rb->holder) p->borrower = NULL;
    for (int32_t i = 0; p->free_count < p->slot_count && i < p->slot_count; ++i) {
        if (p->holders[i] == rb->holder) return_slot_locked(p, i);
    }
    pthread_mutex_unlock(&p->mu);
}

void *flick_par_bpool_acquire(void *scope_ptr, void *pool_ptr, int32_t zeroed) {
    flick_par_bufpool_t *p = (flick_par_bufpool_t *)pool_ptr;
    if (p == NULL) return NULL;
    void *holder = scope_ptr != NULL ? scope_ptr : flick_par_scope_current();
    void *holder_key = holder != NULL ? holder : (void *)p;
    pthread_mutex_lock(&p->mu);
    int32_t found = -1;
    if (p->free_count > 0) {
        for (int32_t i = 0; i < p->slot_count; ++i) {
            if (p->holders[i] == NULL) { found = i; break; }
        }
    }
    if (found < 0) {
        pthread_mutex_unlock(&p->mu);
        flick_rc_release(&p->header);
        return NULL;
    }
    if (zeroed != 0) {
        zero_slot_locked(p->slots[found]);
        p->zero_on_return[found] = 1u;
    }
    p->holders[found] = holder_key;
    p->free_count -= 1;
    flick_par_abuf_t *lease = p->slots[found];
    (void)flick_rc_retain(&lease->header);
    int registers = holder != NULL && p->borrower != holder;
    if (registers) p->borrower = holder;
    pthread_mutex_unlock(&p->mu);

    if (registers) {
        bpool_reclaim_box_t *rb = (bpool_reclaim_box_t *)flick_rc_alloc(
            (uint32_t)sizeof(bpool_reclaim_box_t), FLICK_TAG_FOREIGN, drop_reclaim_box);
        if (rb == NULL) abort();
        FLICK_RECORD_TAKEN(sizeof(bpool_reclaim_box_t));
        (void)flick_rc_retain(&p->header);
        rb->pool = p;
        rb->holder = holder;
        flick_par_scope_add_close(holder, bpool_scope_reclaim, rb);
    }
    flick_rc_release(&p->header);
    return lease;
}

void flick_par_bpool_release(void *lease_ptr) {
    flick_par_abuf_t *b = (flick_par_abuf_t *)lease_ptr;
    if (b == NULL || b->pool == NULL || b->pool_slot_idx < 0) {
        if (b != NULL) flick_rc_release(&b->header);
        flick_effect_die(flick_utf16_from_ascii("the lease belongs to no pool", 28u));
    }
    flick_par_bufpool_t *p = b->pool;
    int32_t idx = b->pool_slot_idx;
    pthread_mutex_lock(&p->mu);
    if (p->holders[idx] == NULL) {
        pthread_mutex_unlock(&p->mu);
        flick_rc_release(&b->header);
        flick_effect_die(flick_utf16_from_ascii("the lease is not held", 21u));
    }
    return_slot_locked(p, idx);
    pthread_mutex_unlock(&p->mu);
    flick_rc_release(&b->header);
}
