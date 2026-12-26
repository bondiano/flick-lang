/*
 * Minimal C99 probe runtime for N0 (#489) LLVM execution profile validation.
 * Exercises Perceus RC + unique reuse, scoped LIFO arenas, UTF-16 strings,
 * one-shot handler frames, and C-ABI foreign callbacks with deterministic
 * allocation accounting.
 */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>

typedef struct FlickHeader {
    uint32_t rc;
    uint32_t tag;
    uint32_t payload_bytes;
    uint32_t flags; /* bit 0 = arena-allocated, bit 1 = revoked */
} FlickHeader;

typedef struct FlickBox {
    FlickHeader hdr;
    int64_t fields[];
} FlickBox;

typedef struct FlickUtf16 {
    FlickHeader hdr;
    uint32_t len; /* UTF-16 code units */
    uint16_t units[];
} FlickUtf16;

typedef struct FlickFinalizer {
    void (*fn)(void *ctx);
    void *ctx;
    struct FlickFinalizer *prev;
    int fired;
} FlickFinalizer;

typedef struct FlickArenaChunk {
    struct FlickArenaChunk *prev;
    size_t used;
    size_t cap;
    unsigned char data[];
} FlickArenaChunk;

typedef struct FlickScope {
    struct FlickScope *parent;
    FlickFinalizer *finalizers;
    FlickArenaChunk *chunks;
    uint32_t generation;
    int closed;
} FlickScope;

typedef struct FlickCont {
    int32_t (*resume_fn)(int32_t val, void *env);
    void *env;
    int consumed;
} FlickCont;

typedef struct FlickCallback {
    FlickHeader hdr;
    int32_t (*fn)(int32_t arg, void *env);
    void *env;
    void (*drop_env)(void *env);
    int revoked;
} FlickCallback;

static uint64_t g_alloc_count = 0;
static uint64_t g_free_count = 0;
static uint64_t g_reuse_count = 0;
static int64_t g_live_allocs = 0;
static int32_t g_trace_log[64];
static int32_t g_trace_len = 0;
static uint32_t g_next_gen = 1;

void flick_n0_reset_stats(void) {
    g_alloc_count = 0;
    g_free_count = 0;
    g_reuse_count = 0;
    g_live_allocs = 0;
    g_trace_len = 0;
}

uint64_t flick_n0_alloc_count(void) { return g_alloc_count; }
uint64_t flick_n0_free_count(void) { return g_free_count; }
uint64_t flick_n0_reuse_count(void) { return g_reuse_count; }
int64_t flick_n0_live_allocs(void) { return g_live_allocs; }

void flick_n0_trace(int32_t code) {
    if (g_trace_len < 64) {
        g_trace_log[g_trace_len++] = code;
    }
}

int32_t flick_n0_trace_len(void) { return g_trace_len; }
int32_t flick_n0_trace_at(int32_t idx) {
    if (idx < 0 || idx >= g_trace_len) return -1;
    return g_trace_log[idx];
}

/* ---- Perceus RC & Unique Reuse ---- */

void *flick_n0_alloc_box(uint32_t tag, uint32_t num_fields) {
    size_t payload = (size_t)num_fields * sizeof(int64_t);
    FlickBox *b = (FlickBox *)calloc(1, sizeof(FlickHeader) + payload);
    if (!b) abort();
    b->hdr.rc = 1;
    b->hdr.tag = tag;
    b->hdr.payload_bytes = (uint32_t)payload;
    b->hdr.flags = 0;
    g_alloc_count++;
    g_live_allocs++;
    return (void *)b;
}

void flick_n0_retain(void *ptr) {
    if (!ptr) return;
    FlickHeader *h = (FlickHeader *)ptr;
    if (h->flags & 1u) return; /* arena-owned */
    h->rc++;
}

void flick_n0_release(void *ptr) {
    if (!ptr) return;
    FlickHeader *h = (FlickHeader *)ptr;
    if (h->flags & 1u) return;
    if (h->rc == 0) abort();
    h->rc--;
    if (h->rc == 0) {
        free(ptr);
        g_free_count++;
        g_live_allocs--;
    }
}

/* DropReuse: returns ptr as a reuse token if unique, else decrements & returns NULL. */
void *flick_n0_drop_reuse(void *ptr, uint32_t expected_fields) {
    if (!ptr) return NULL;
    FlickHeader *h = (FlickHeader *)ptr;
    if (h->flags & 1u) return NULL;
    if (h->rc == 1 && h->payload_bytes == expected_fields * (uint32_t)sizeof(int64_t)) {
        g_reuse_count++;
        return ptr;
    }
    flick_n0_release(ptr);
    return NULL;
}

void *flick_n0_reuse_or_alloc(void *token, uint32_t tag, uint32_t num_fields) {
    if (token) {
        FlickHeader *h = (FlickHeader *)token;
        h->rc = 1;
        h->tag = tag;
        return token;
    }
    return flick_n0_alloc_box(tag, num_fields);
}

int64_t flick_n0_box_get(void *ptr, uint32_t idx) {
    FlickBox *b = (FlickBox *)ptr;
    return b->fields[idx];
}

void flick_n0_box_set(void *ptr, uint32_t idx, int64_t val) {
    FlickBox *b = (FlickBox *)ptr;
    b->fields[idx] = val;
}

uint32_t flick_n0_box_tag(void *ptr) {
    FlickBox *b = (FlickBox *)ptr;
    return b->hdr.tag;
}

/* ---- Scoped Arenas & LIFO Exactly-Once Finalizers ---- */

void *flick_n0_scope_enter(void *parent_ptr) {
    FlickScope *s = (FlickScope *)calloc(1, sizeof(FlickScope));
    if (!s) abort();
    s->parent = (FlickScope *)parent_ptr;
    s->generation = g_next_gen++;
    s->closed = 0;
    g_alloc_count++;
    g_live_allocs++;
    return (void *)s;
}

void *flick_n0_arena_alloc(void *scope_ptr, uint32_t tag, uint32_t num_fields) {
    FlickScope *s = (FlickScope *)scope_ptr;
    if (!s || s->closed) abort();
    size_t need = sizeof(FlickHeader) + (size_t)num_fields * sizeof(int64_t);
    size_t aligned = (need + 7u) & ~(size_t)7u;
    if (!s->chunks || s->chunks->used + aligned > s->chunks->cap) {
        size_t cap = aligned > 4096u ? aligned : 4096u;
        FlickArenaChunk *c = (FlickArenaChunk *)malloc(sizeof(FlickArenaChunk) + cap);
        if (!c) abort();
        c->prev = s->chunks;
        c->used = 0;
        c->cap = cap;
        s->chunks = c;
        g_alloc_count++;
        g_live_allocs++;
    }
    FlickBox *b = (FlickBox *)(s->chunks->data + s->chunks->used);
    s->chunks->used += aligned;
    memset(b, 0, aligned);
    b->hdr.rc = 1;
    b->hdr.tag = tag;
    b->hdr.payload_bytes = (uint32_t)((size_t)num_fields * sizeof(int64_t));
    b->hdr.flags = 1u; /* arena-owned */
    return (void *)b;
}

void flick_n0_scope_defer(void *scope_ptr, void (*fn)(void *), void *ctx) {
    FlickScope *s = (FlickScope *)scope_ptr;
    if (!s || s->closed) abort();
    FlickFinalizer *f = (FlickFinalizer *)malloc(sizeof(FlickFinalizer));
    if (!f) abort();
    f->fn = fn;
    f->ctx = ctx;
    f->prev = s->finalizers;
    f->fired = 0;
    s->finalizers = f;
    g_alloc_count++;
    g_live_allocs++;
}

void flick_n0_scope_close(void *scope_ptr) {
    FlickScope *s = (FlickScope *)scope_ptr;
    if (!s || s->closed) return;
    s->closed = 1;
    /* LIFO exactly-once finalizers */
    FlickFinalizer *f = s->finalizers;
    s->finalizers = NULL;
    while (f) {
        FlickFinalizer *prev = f->prev;
        if (!f->fired) {
            f->fired = 1;
            f->fn(f->ctx);
        }
        free(f);
        g_free_count++;
        g_live_allocs--;
        f = prev;
    }
    /* Free arena chunks */
    FlickArenaChunk *c = s->chunks;
    s->chunks = NULL;
    while (c) {
        FlickArenaChunk *prev = c->prev;
        free(c);
        g_free_count++;
        g_live_allocs--;
        c = prev;
    }
    free(s);
    g_free_count++;
    g_live_allocs--;
}

void flick_n0_trace_finalizer(void *ctx) {
    int32_t code = (int32_t)(intptr_t)ctx;
    flick_n0_trace(code);
}

/* ---- UTF-16 Immutable Strings ---- */

void *flick_n0_str_from_u16(const uint16_t *units, uint32_t len) {
    FlickUtf16 *s = (FlickUtf16 *)malloc(sizeof(FlickUtf16) + (size_t)len * sizeof(uint16_t));
    if (!s) abort();
    s->hdr.rc = 1;
    s->hdr.tag = 0x53545236u;
    s->hdr.payload_bytes = len * 2u;
    s->hdr.flags = 0;
    s->len = len;
    if (len > 0) memcpy(s->units, units, (size_t)len * sizeof(uint16_t));
    g_alloc_count++;
    g_live_allocs++;
    return (void *)s;
}

uint32_t flick_n0_str_len(void *ptr) {
    FlickUtf16 *s = (FlickUtf16 *)ptr;
    return s->len;
}

uint16_t flick_n0_str_unit_at(void *ptr, uint32_t idx) {
    FlickUtf16 *s = (FlickUtf16 *)ptr;
    if (idx >= s->len) return 0;
    return s->units[idx];
}

void *flick_n0_str_concat(void *a_ptr, void *b_ptr) {
    FlickUtf16 *a = (FlickUtf16 *)a_ptr;
    FlickUtf16 *b = (FlickUtf16 *)b_ptr;
    uint32_t len = a->len + b->len;
    FlickUtf16 *out = (FlickUtf16 *)malloc(sizeof(FlickUtf16) + (size_t)len * sizeof(uint16_t));
    if (!out) abort();
    out->hdr.rc = 1;
    out->hdr.tag = 0x53545236u;
    out->hdr.payload_bytes = len * 2u;
    out->hdr.flags = 0;
    out->len = len;
    if (a->len > 0) memcpy(out->units, a->units, (size_t)a->len * sizeof(uint16_t));
    if (b->len > 0) memcpy(out->units + a->len, b->units, (size_t)b->len * sizeof(uint16_t));
    g_alloc_count++;
    g_live_allocs++;
    return (void *)out;
}

int32_t flick_n0_str_cmp(void *a_ptr, void *b_ptr) {
    FlickUtf16 *a = (FlickUtf16 *)a_ptr;
    FlickUtf16 *b = (FlickUtf16 *)b_ptr;
    uint32_t n = a->len < b->len ? a->len : b->len;
    for (uint32_t i = 0; i < n; i++) {
        if (a->units[i] < b->units[i]) return -1;
        if (a->units[i] > b->units[i]) return 1;
    }
    if (a->len < b->len) return -1;
    if (a->len > b->len) return 1;
    return 0;
}

/* ---- One-Shot Continuation Frame & C-ABI Callbacks ---- */

void *flick_n0_cont_make(int32_t (*resume_fn)(int32_t, void *), void *env) {
    FlickCont *k = (FlickCont *)malloc(sizeof(FlickCont));
    if (!k) abort();
    k->resume_fn = resume_fn;
    k->env = env;
    k->consumed = 0;
    g_alloc_count++;
    g_live_allocs++;
    return (void *)k;
}

/* Returns 1 on valid first resume, 0 on illegal duplicate resume. */
int32_t flick_n0_cont_resume(void *k_ptr, int32_t val, int32_t *out_result) {
    FlickCont *k = (FlickCont *)k_ptr;
    if (!k || k->consumed) return 0;
    k->consumed = 1;
    *out_result = k->resume_fn(val, k->env);
    return 1;
}

void flick_n0_cont_drop(void *k_ptr) {
    if (!k_ptr) return;
    free(k_ptr);
    g_free_count++;
    g_live_allocs--;
}

void *flick_n0_callback_make(
    int32_t (*fn)(int32_t, void *),
    void *env,
    void (*drop_env)(void *)
) {
    FlickCallback *cb = (FlickCallback *)calloc(1, sizeof(FlickCallback));
    if (!cb) abort();
    cb->hdr.rc = 1;
    cb->hdr.tag = 0x43424B30u;
    cb->fn = fn;
    cb->env = env;
    cb->drop_env = drop_env;
    cb->revoked = 0;
    g_alloc_count++;
    g_live_allocs++;
    return (void *)cb;
}

int32_t flick_n0_callback_call(void *cb_ptr, int32_t arg, int32_t *out_val) {
    FlickCallback *cb = (FlickCallback *)cb_ptr;
    if (!cb || cb->revoked) return 0; /* expired/revoked callback refused safely */
    *out_val = cb->fn(arg, cb->env);
    return 1;
}

void flick_n0_callback_revoke(void *cb_ptr) {
    FlickCallback *cb = (FlickCallback *)cb_ptr;
    if (!cb || cb->revoked) return;
    cb->revoked = 1;
    if (cb->drop_env && cb->env) {
        cb->drop_env(cb->env);
        cb->env = NULL;
    }
}

void flick_n0_callback_release(void *cb_ptr) {
    FlickCallback *cb = (FlickCallback *)cb_ptr;
    if (!cb) return;
    if (cb->hdr.rc == 0) abort();
    cb->hdr.rc--;
    if (cb->hdr.rc == 0) {
        flick_n0_callback_revoke(cb_ptr);
        free(cb);
        g_free_count++;
        g_live_allocs--;
    }
}

/* Foreign C host function called by LLVM fixture */
int32_t flick_n0_foreign_c_add_and_invoke(int32_t x, void *cb_ptr) {
    int32_t cb_out = 0;
    if (!flick_n0_callback_call(cb_ptr, x + 5, &cb_out)) {
        return -9999;
    }
    return cb_out * 2;
}

/* Defect reporter for unsafe division by zero (returns sentinel in probe mode) */
static int32_t g_defect_count = 0;
void flick_n0_record_defect(void) { g_defect_count++; }
int32_t flick_n0_defect_count(void) { return g_defect_count; }
void flick_n0_reset_defects(void) { g_defect_count = 0; }
