/*
 * Scopes of a freestanding wasm32 module, and the counters of its storage.
 *
 * One thread runs at a time and nothing suspends, so a scope is a stack frame
 * with a list of what to close. A typed error is a register that the caller
 * tests: the scope keeps it aside while its finalizers run.
 */
#include "flick_storage.h"
#include "flick_wasm_cabi.h"

flick_storage_bytes_t g_flick_storage_payload = { 0u, 0u }, g_flick_storage_records = { 0u, 0u };

uint32_t flick_storage_payload_bytes(void) { return g_flick_storage_payload.now; }
uint32_t flick_storage_payload_peak_bytes(void) { return g_flick_storage_payload.most; }
uint32_t flick_storage_record_bytes(void) { return g_flick_storage_records.now; }
uint32_t flick_storage_record_peak_bytes(void) { return g_flick_storage_records.most; }

typedef struct scope_fin {
    flick_par_close_fn fn;
    void *closure;
    struct scope_fin *next;
} scope_fin_t;

/* The program holds its scope as an object; the header keeps it from freeing one. */
typedef struct wasm_scope {
    flick_header_t header;
    scope_fin_t *first, *last;
    struct wasm_scope *parent;
} wasm_scope_t;

static wasm_scope_t *g_scope = NULL;

static void add_fin(void *scope_ptr, flick_par_close_fn fn, void *closure, bool last) {
    wasm_scope_t *scope = scope_ptr != NULL ? (wasm_scope_t *)scope_ptr : g_scope;
    scope_fin_t *fin = scope != NULL ? (scope_fin_t *)calloc(1u, sizeof(scope_fin_t)) : NULL;
    if (fin == NULL) abort();
    FLICK_RECORD_TAKEN(sizeof(scope_fin_t));
    scope_fin_t **list = last ? &scope->last : &scope->first;
    fin->fn = fn;
    fin->closure = closure;
    fin->next = *list;
    *list = fin;
}

void *flick_par_scope_current(void) { return g_scope; }
void *flick_par_scope_swap(void *next_scope) {
    wasm_scope_t *previous = g_scope;
    g_scope = (wasm_scope_t *)next_scope;
    return previous;
}

void flick_par_scope_add_close(void *scope_ptr, flick_par_close_fn fn, void *closure_ptr) {
    add_fin(scope_ptr, fn, closure_ptr, false);
}

void flick_par_scope_add_post_close(void *scope_ptr, flick_par_close_fn fn, void *closure_ptr) {
    add_fin(scope_ptr, fn, closure_ptr, true);
}

static void run_fins(scope_fin_t **list) {
    while (*list != NULL) {
        scope_fin_t *fin = *list;
        *list = fin->next;
        fin->fn(fin->closure, NULL);
        flick_rc_release((flick_header_t *)fin->closure);
        free(fin);
        FLICK_RECORD_GIVEN(sizeof(scope_fin_t));
    }
}

void flick_par_scope_run(flick_par_scope_body_fn body_fn, void *closure_ptr, void *out_slot) {
    wasm_scope_t scope = {
        { 1u, FLICK_TAG_FOREIGN, FLICK_FLAG_STATIC, (uint32_t)sizeof(wasm_scope_t), 0u, NULL },
        NULL, NULL, g_scope
    };
    g_scope = &scope;
    body_fn(closure_ptr, &scope, out_slot);
    uint64_t err_bits = 0u;
    uint32_t err_is_ptr = 0u;
    uint32_t failed = flick_wasm_err_take(&err_bits, &err_is_ptr);
    run_fins(&scope.first);
    run_fins(&scope.last);
    g_scope = scope.parent;
    flick_rc_release((flick_header_t *)closure_ptr);
    if (failed != 0u) flick_wasm_err_set(err_bits, err_is_ptr);
}
