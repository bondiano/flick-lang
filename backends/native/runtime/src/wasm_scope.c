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

#define FLICK_ENDED { 1u, FLICK_TAG_FOREIGN, FLICK_FLAG_STATIC, (uint32_t)sizeof(flick_header_t), 0u, NULL }
/* How a scope ended: well, with an error, or left by a handler or a loop. */
static flick_header_t g_exits[3] = { FLICK_ENDED, FLICK_ENDED, FLICK_ENDED };

bool flick_par_exit_is_success(const void *exit_ptr) { return exit_ptr == &g_exits[0]; }
bool flick_par_exit_has_interrupts(const void *exit_ptr) { return exit_ptr == &g_exits[2]; }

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

void *flick_par_scope_fin(flick_par_close_fn fn, void *closure_ptr) {
    scope_fin_t *fin = (scope_fin_t *)calloc(1u, sizeof(scope_fin_t));
    if (fin == NULL) return NULL;
    fin->fn = fn;
    fin->closure = closure_ptr;
    return fin;
}

static void add_fin(wasm_scope_t *scope, scope_fin_t *fin, bool last) {
    if (scope == NULL || fin == NULL) abort();
    FLICK_RECORD_TAKEN(sizeof(scope_fin_t));
    scope_fin_t **list = last ? &scope->last : &scope->first;
    fin->next = *list;
    *list = fin;
}

static wasm_scope_t *scope_of(void *scope_ptr) {
    return scope_ptr != NULL ? (wasm_scope_t *)scope_ptr : g_scope;
}

void *flick_par_scope_current(void) { return g_scope; }
void *flick_par_scope_swap(void *next_scope) {
    wasm_scope_t *previous = g_scope;
    g_scope = (wasm_scope_t *)next_scope;
    return previous;
}

void flick_par_scope_add_close(void *scope_ptr, flick_par_close_fn fn, void *closure_ptr) {
    add_fin(scope_of(scope_ptr), (scope_fin_t *)flick_par_scope_fin(fn, closure_ptr), false);
}

void flick_par_scope_add_post_close(void *scope_ptr, void *fin) {
    add_fin(scope_of(scope_ptr), (scope_fin_t *)fin, true);
}

flick_par_reclaim_t *flick_par_scope_reclaim(void *scope_ptr, flick_par_close_fn fn, const void *pool) {
    for (scope_fin_t *fin = ((wasm_scope_t *)scope_ptr)->last; fin != NULL; fin = fin->next) {
        flick_par_reclaim_t *reclaim = (flick_par_reclaim_t *)fin->closure;
        if (fin->fn == fn && reclaim->pool == pool) return reclaim;
    }
    return NULL;
}

static void run_fins(scope_fin_t **list, void *exit_ptr) {
    while (*list != NULL) {
        scope_fin_t *fin = *list;
        *list = fin->next;
        fin->fn(fin->closure, exit_ptr);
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
    bool left = (err_is_ptr & (FLICK_ERR_INT_BIT | FLICK_ERR_ABORT_BIT | FLICK_ERR_LOOP_EXIT_BIT)) != 0u;
    void *exit_ptr = &g_exits[failed == 0u ? 0 : left ? 2 : 1];
    run_fins(&scope.first, exit_ptr);
    run_fins(&scope.last, exit_ptr);
    g_scope = scope.parent;
    flick_rc_release((flick_header_t *)closure_ptr);
    if (failed != 0u) flick_wasm_err_set(err_bits, err_is_ptr);
}
