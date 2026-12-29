/*
 * Native POSIX `Test.*` constructors, fixture TLS cells, option parser,
 * and test tree flattening (`par_test_nodes.c`).
 */
#define _POSIX_C_SOURCE 200809L
#include "flick_native_effect.h"
#include "flick_par_internal.h"
#include "flick_test_internal.h"

#ifndef __wasm__
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

char *flick_test_dup_cstr(const char *s) {
    if (s == NULL) return NULL;
    size_t n = strlen(s) + 1u;
    char *p = (char *)malloc(n);
    if (p == NULL) abort();
    memcpy(p, s, n);
    return p;
}

static void drop_fixture(flick_header_t *hdr) {
    flick_fixture_t *f = (flick_fixture_t *)hdr;
    free(f->key);
    if (f->init_cl != NULL) flick_rc_release((flick_header_t *)f->init_cl);
}

static void drop_test_node(flick_header_t *hdr) {
    flick_test_node_t *t = (flick_test_node_t *)hdr;
    free(t->name);
    free(t->place);
    if (t->fn0 != NULL) flick_rc_release((flick_header_t *)t->fn0);
    if (t->fn1 != NULL) flick_rc_release((flick_header_t *)t->fn1);
}

static flick_test_node_t *alloc_node(test_kind_t kind) {
    flick_test_node_t *t = (flick_test_node_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_test_node_t), FLICK_TAG_FOREIGN, drop_test_node);
    if (t == NULL) abort();
    memset((uint8_t *)t + sizeof(flick_header_t), 0,
        sizeof(flick_test_node_t) - sizeof(flick_header_t));
    t->kind = kind;
    return t;
}

static flick_test_node_t *clone_node(const flick_test_node_t *src) {
    flick_test_node_t *t = alloc_node(src->kind);
    t->name = flick_test_dup_cstr(src->name);
    t->place = flick_test_dup_cstr(src->place);
    t->fn0 = src->fn0;
    t->fn1 = src->fn1;
    if (t->fn0 != NULL) (void)flick_rc_retain((flick_header_t *)t->fn0);
    if (t->fn1 != NULL) (void)flick_rc_retain((flick_header_t *)t->fn1);
    t->mode = src->mode;
    t->serial = src->serial;
    t->timed = src->timed;
    t->timeout_ms = src->timeout_ms;
    return t;
}

void *flick_test_at(void *place_u16, void *test_ptr) {
    flick_test_node_t *orig = (flick_test_node_t *)test_ptr;
    flick_test_node_t *c = clone_node(orig);
    free(c->place);
    c->place = flick_test_utf16_to_utf8(place_u16);
    if (place_u16 != NULL) flick_rc_release((flick_header_t *)place_u16);
    if (orig != NULL) flick_rc_release(&orig->header);
    return c;
}

void *flick_test_pure(void *name_u16, void *body_cl) {
    flick_test_node_t *t = alloc_node(TK_PURE);
    t->name = flick_test_utf16_to_utf8(name_u16);
    if (name_u16 != NULL) flick_rc_release((flick_header_t *)name_u16);
    t->fn0 = body_cl;
    return t;
}

void *flick_test_effect(void *name_u16, void *task_cl) {
    flick_test_node_t *t = alloc_node(TK_EFFECT);
    t->name = flick_test_utf16_to_utf8(name_u16);
    if (name_u16 != NULL) flick_rc_release((flick_header_t *)name_u16);
    t->fn0 = task_cl;
    return t;
}

void *flick_test_clock(void *name_u16, void *task_cl) {
    flick_test_node_t *t = alloc_node(TK_CLOCK);
    t->name = flick_test_utf16_to_utf8(name_u16);
    if (name_u16 != NULL) flick_rc_release((flick_header_t *)name_u16);
    t->fn0 = task_cl;
    return t;
}

void *flick_test_property(void *name_u16, void *gen_ptr, void *check_cl) {
    flick_test_node_t *t = alloc_node(TK_PROPERTY);
    t->name = flick_test_utf16_to_utf8(name_u16);
    if (name_u16 != NULL) flick_rc_release((flick_header_t *)name_u16);
    t->fn0 = gen_ptr;
    t->fn1 = check_cl;
    return t;
}

void *flick_test_group(void *name_u16, void *tests_list) {
    flick_test_node_t *t = alloc_node(TK_GROUP);
    t->name = flick_test_utf16_to_utf8(name_u16);
    if (name_u16 != NULL) flick_rc_release((flick_header_t *)name_u16);
    t->fn1 = tests_list;
    return t;
}

void *flick_test_suite(void *name_u16, void *layer_ptr, void *tests_list) {
    flick_test_node_t *t = alloc_node(TK_SUITE);
    t->name = flick_test_utf16_to_utf8(name_u16);
    if (name_u16 != NULL) flick_rc_release((flick_header_t *)name_u16);
    t->fn0 = layer_ptr;
    t->fn1 = tests_list;
    return t;
}

void *flick_test_skip(void *test_ptr) {
    flick_test_node_t *orig = (flick_test_node_t *)test_ptr;
    flick_test_node_t *c = clone_node(orig);
    c->mode = 1;
    if (orig != NULL) flick_rc_release(&orig->header);
    return c;
}

void *flick_test_only(void *test_ptr) {
    flick_test_node_t *orig = (flick_test_node_t *)test_ptr;
    flick_test_node_t *c = clone_node(orig);
    c->mode = 2;
    if (orig != NULL) flick_rc_release(&orig->header);
    return c;
}

void *flick_test_serial(void *test_ptr) {
    flick_test_node_t *orig = (flick_test_node_t *)test_ptr;
    flick_test_node_t *c = clone_node(orig);
    c->serial = 1;
    if (orig != NULL) flick_rc_release(&orig->header);
    return c;
}

void *flick_test_timeout(double millis, void *test_ptr) {
    flick_test_node_t *orig = (flick_test_node_t *)test_ptr;
    flick_test_node_t *c = clone_node(orig);
    c->timed = 1;
    c->timeout_ms = millis;
    if (orig != NULL) flick_rc_release(&orig->header);
    return c;
}

void *flick_test_before_all(void *task_cl) {
    flick_test_node_t *t = alloc_node(TK_BEFORE_ALL); t->fn0 = task_cl; return t;
}
void *flick_test_before_each(void *task_cl) {
    flick_test_node_t *t = alloc_node(TK_BEFORE_EACH); t->fn0 = task_cl; return t;
}
void *flick_test_after_each(void *task_cl) {
    flick_test_node_t *t = alloc_node(TK_AFTER_EACH); t->fn0 = task_cl; return t;
}
void *flick_test_after_all(void *task_cl) {
    flick_test_node_t *t = alloc_node(TK_AFTER_ALL); t->fn0 = task_cl; return t;
}

void *flick_test_fixture(void *key_u16, uint64_t (*tramp)(void *), void *init_cl, uint32_t is_ptr) {
    flick_fixture_t *f = (flick_fixture_t *)flick_rc_alloc(
        (uint32_t)sizeof(flick_fixture_t), FLICK_TAG_FOREIGN, drop_fixture);
    if (f == NULL) abort();
    f->key = flick_test_utf16_to_utf8(key_u16);
    if (key_u16 != NULL) flick_rc_release((flick_header_t *)key_u16);
    f->shared = 0; f->tramp = tramp; f->init_cl = init_cl; f->is_ptr = is_ptr;
    return f;
}

void *flick_test_shared(void *key_u16, uint64_t (*tramp)(void *), void *init_cl, uint32_t is_ptr) {
    flick_fixture_t *f = (flick_fixture_t *)flick_test_fixture(key_u16, tramp, init_cl, is_ptr);
    f->shared = 1;
    return f;
}

void *flick_test_share(void *fixture_ptr) {
    flick_test_node_t *t = alloc_node(TK_SHARE); t->fn0 = fixture_ptr; return t;
}

/* ---------------- Fixture TLS cells ---------------- */

static pthread_once_t g_fx_once = PTHREAD_ONCE_INIT;
static pthread_key_t g_fx_key;
static void fx_tls_init(void) { (void)pthread_key_create(&g_fx_key, NULL); }

void *flick_test_fx_swap_cur(void *next_cells) {
    (void)pthread_once(&g_fx_once, fx_tls_init);
    void *prev = pthread_getspecific(g_fx_key);
    (void)pthread_setspecific(g_fx_key, next_cells);
    return prev;
}

void flick_test_fx_free_slots(fx_cells_t *cells) {
    for (fx_slot_t *s = cells->slots; s != NULL; ) {
        fx_slot_t *nxt = s->next;
        if (s->lazy_cell != NULL) flick_rc_release((flick_header_t *)s->lazy_cell);
        if (s->fx != NULL) flick_rc_release(&s->fx->header);
        free(s);
        s = nxt;
    }
    cells->slots = NULL;
}

typedef struct scoped_fx_ctx {
    flick_header_t header;
    void *owner_scope;
    uint64_t (*tramp)(void *);
    void *init_cl;
} scoped_fx_ctx_t;

static void drop_scoped_fx(flick_header_t *hdr) {
    scoped_fx_ctx_t *c = (scoped_fx_ctx_t *)hdr;
    if (c->init_cl != NULL) flick_rc_release((flick_header_t *)c->init_cl);
}

static uint64_t fx_lazy_tramp(void *raw) {
    scoped_fx_ctx_t *c = (scoped_fx_ctx_t *)raw;
    void *prev_sc = c->owner_scope != NULL ? flick_par_scope_swap(c->owner_scope) : NULL;
    uint64_t bits = c->tramp != NULL
        ? c->tramp(c->init_cl)
        : (uint64_t)(uintptr_t)flick_dyn_call_thunk0(c->init_cl);
    if (c->owner_scope != NULL) (void)flick_par_scope_swap(prev_sc);
    return bits;
}

static fx_cells_t *find_fx_owner(fx_cells_t *cur, const flick_fixture_t *fx) {
    if (!fx->shared) return cur;
    for (fx_cells_t *c = cur; c != NULL; c = c->parent) {
        for (size_t i = 0u; i < c->n_shared; ++i) {
            if (c->shared_fx[i] == fx) return c;
        }
    }
    return cur;
}

void *flick_test_use(void *fixture_ptr) {
    (void)pthread_once(&g_fx_once, fx_tls_init);
    flick_fixture_t *fx = (flick_fixture_t *)fixture_ptr;
    fx_cells_t *cur = (fx_cells_t *)pthread_getspecific(g_fx_key);
    if (cur == NULL) {
        if (fx != NULL) flick_rc_release(&fx->header);
        flick_effect_die(flick_utf16_from_ascii("fixture used outside flick test", 31u));
    }
    fx_cells_t *cells = find_fx_owner(cur, fx);
    for (fx_slot_t *s = cells->slots; s != NULL; s = s->next) {
        if (s->fx == fx) {
            (void)flick_rc_retain((flick_header_t *)s->lazy_cell);
            flick_rc_release(&fx->header);
            return s->lazy_cell;
        }
    }
    scoped_fx_ctx_t *ctx = (scoped_fx_ctx_t *)flick_rc_alloc(
        (uint32_t)sizeof(scoped_fx_ctx_t), FLICK_TAG_FOREIGN, drop_scoped_fx);
    if (ctx == NULL) abort();
    ctx->owner_scope = cells->owner_scope;
    ctx->tramp = fx->tramp;
    ctx->init_cl = fx->init_cl;
    if (ctx->init_cl != NULL) (void)flick_rc_retain((flick_header_t *)ctx->init_cl);
    void *lazy = flick_par_lazy_make(fx_lazy_tramp, ctx, fx->is_ptr);
    fx_slot_t *slot = (fx_slot_t *)malloc(sizeof(fx_slot_t));
    if (slot == NULL) abort();
    slot->fx = fx;
    slot->lazy_cell = lazy;
    slot->next = cells->slots;
    cells->slots = slot;
    (void)flick_rc_retain((flick_header_t *)lazy);
    return lazy;
}

/* ---------------- CLI options & flattening ---------------- */

test_opts_t flick_test_parse_opts(int32_t argc, char **argv) {
    test_opts_t o;
    memset(&o, 0, sizeof(o));
    o.filter = "";
    o.reporter = "human";
    o.jobs = 1;
    for (int32_t i = 1; i < argc; ++i) {
        const char *a = argv[i];
        const char *v = (i + 1 < argc) ? argv[i + 1] : "";
        if (strcmp(a, "--filter") == 0) { o.filter = v; i++; }
        else if (strcmp(a, "--jobs") == 0) { int j = atoi(v); if (j > 0) o.jobs = j; i++; }
        else if (strcmp(a, "--seed") == 0) { o.seed = strtoll(v, NULL, 10); o.seeded = 1; i++; }
        else if (strcmp(a, "--reporter") == 0) { o.reporter = v; i++; }
        else if (strcmp(a, "--color") == 0) { o.color = (strcmp(v, "always") == 0); i++; }
        else if (strcmp(a, "--progress") == 0) { i++; }
        else if (strcmp(a, "--timeout") == 0) { o.timeout_ms = strtod(v, NULL); o.timed = 1; i++; }
        else if (strcmp(a, "--list") == 0) { o.list = 1; }
        else if (strcmp(a, "--forbid-only") == 0) { o.forbid_only = 1; }
        else if (strcmp(a, "--watched") == 0) { /* accepted */ }
    }
    return o;
}

void flick_test_fv_push(flat_vec_t *v, flat_test_t ft) {
    if (v->len == v->cap) {
        size_t nc = v->cap == 0u ? 64u : v->cap * 2u;
        flat_test_t *p = (flat_test_t *)realloc(v->items, nc * sizeof(flat_test_t));
        if (p == NULL) abort();
        v->items = p; v->cap = nc;
    }
    v->items[v->len++] = ft;
}

static void push_node_ptr(flick_test_node_t ***arr, size_t *n, flick_test_node_t *item) {
    *arr = (flick_test_node_t **)realloc(*arr, (*n + 1u) * sizeof(flick_test_node_t *));
    if (*arr == NULL) abort();
    (*arr)[(*n)++] = item;
}

void flick_test_flatten_list(
    const char *prefix,
    const flick_array_t *list,
    flat_vec_t *out,
    suite_frame_t **suites,
    size_t n_suites,
    int32_t skip,
    int32_t only,
    int32_t timed,
    double timeout_ms
) {
    if (list == NULL) return;
    suite_frame_t *level = NULL;
    for (uint32_t i = 0u; i < list->len; ++i) {
        flick_header_t *el = flick_array_load_ptr_retained(list, i);
        if (el == NULL) continue;
        flick_test_node_t *t = (flick_test_node_t *)el;
        if (t->kind == TK_BEFORE_ALL || t->kind == TK_BEFORE_EACH
            || t->kind == TK_AFTER_EACH || t->kind == TK_AFTER_ALL || t->kind == TK_SHARE) {
            if (level == NULL) level = (suite_frame_t *)calloc(1u, sizeof(suite_frame_t));
            if (t->kind == TK_BEFORE_ALL) push_node_ptr(&level->before_all, &level->n_ba, t);
            else if (t->kind == TK_BEFORE_EACH) push_node_ptr(&level->before_each, &level->n_be, t);
            else if (t->kind == TK_AFTER_EACH) push_node_ptr(&level->after_each, &level->n_ae, t);
            else if (t->kind == TK_AFTER_ALL) push_node_ptr(&level->after_all, &level->n_aa, t);
            else {
                flick_fixture_t *fx = (flick_fixture_t *)t->fn0;
                if (fx != NULL) (void)flick_rc_retain(&fx->header);
                level->shared_fx = (flick_fixture_t **)realloc(
                    level->shared_fx, (level->n_shared + 1u) * sizeof(flick_fixture_t *));
                level->shared_fx[level->n_shared++] = fx;
                flick_rc_release(el);
            }
        } else {
            flick_rc_release(el);
        }
    }
    suite_frame_t **cur_suites = suites;
    size_t cur_n = n_suites;
    if (level != NULL) {
        cur_suites = (suite_frame_t **)malloc((n_suites + 1u) * sizeof(suite_frame_t *));
        if (n_suites > 0u) memcpy(cur_suites, suites, n_suites * sizeof(suite_frame_t *));
        cur_suites[n_suites] = level;
        cur_n = n_suites + 1u;
    }
    for (uint32_t i = 0u; i < list->len; ++i) {
        flick_header_t *el = flick_array_load_ptr_retained(list, i);
        if (el == NULL) continue;
        flick_test_node_t *t = (flick_test_node_t *)el;
        if (t->kind >= TK_BEFORE_ALL) { flick_rc_release(el); continue; }
        size_t plen = strlen(prefix);
        const char *nm = t->name != NULL ? t->name : "";
        size_t nlen = strlen(nm);
        char *full = (char *)malloc(plen + 3u + nlen + 1u);
        if (full == NULL) abort();
        memcpy(full, prefix, plen);
        memcpy(full + plen, " > ", 3u);
        memcpy(full + plen + 3u, nm, nlen + 1u);
        int32_t c_skip = skip || (t->mode == 1);
        int32_t c_only = only || (t->mode == 2);
        int32_t c_timed = t->timed ? 1 : timed;
        double c_to = t->timed ? t->timeout_ms : timeout_ms;
        if (t->kind == TK_GROUP) {
            flick_test_flatten_list(full, (const flick_array_t *)t->fn1, out,
                cur_suites, cur_n, c_skip, c_only, c_timed, c_to);
            free(full);
            flick_rc_release(el);
        } else if (t->kind == TK_SUITE) {
            suite_frame_t *sf = (suite_frame_t *)calloc(1u, sizeof(suite_frame_t));
            sf->layer_node = t;
            suite_frame_t **next_s = (suite_frame_t **)malloc((cur_n + 1u) * sizeof(suite_frame_t *));
            if (cur_n > 0u) memcpy(next_s, cur_suites, cur_n * sizeof(suite_frame_t *));
            next_s[cur_n] = sf;
            flick_test_flatten_list(full, (const flick_array_t *)t->fn1, out,
                next_s, cur_n + 1u, c_skip, c_only, c_timed, c_to);
            free(next_s);
            free(full);
        } else {
            flat_test_t ft;
            ft.full_name = full;
            ft.node = t;
            ft.skip = c_skip;
            ft.only = c_only;
            ft.timed = c_timed;
            ft.timeout_ms = c_to;
            ft.n_suites = cur_n;
            ft.suites = cur_n > 0u ? (suite_frame_t **)malloc(cur_n * sizeof(suite_frame_t *)) : NULL;
            if (cur_n > 0u) memcpy(ft.suites, cur_suites, cur_n * sizeof(suite_frame_t *));
            flick_test_fv_push(out, ft);
        }
    }
    if (level != NULL) free(cur_suites);
}
#endif
