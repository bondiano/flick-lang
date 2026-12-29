/* Internal shared types between par_test_nodes.c and par_test_run.c. */
#ifndef FLICK_TEST_INTERNAL_H
#define FLICK_TEST_INTERNAL_H

#include "flick_native.h"
#include "flick_native_test.h"

#ifndef __wasm__
#include <stddef.h>
#include <stdint.h>

typedef enum test_kind {
    TK_PURE = 0,
    TK_EFFECT = 1,
    TK_CLOCK = 2,
    TK_PROPERTY = 3,
    TK_GROUP = 4,
    TK_SUITE = 5,
    TK_BEFORE_ALL = 6,
    TK_BEFORE_EACH = 7,
    TK_AFTER_EACH = 8,
    TK_AFTER_ALL = 9,
    TK_SHARE = 10
} test_kind_t;

typedef struct flick_fixture {
    flick_header_t header;
    char *key;
    int32_t shared;
    uint64_t (*tramp)(void *);
    void *init_cl;
    uint32_t is_ptr;
} flick_fixture_t;

typedef struct flick_test_node {
    flick_header_t header;
    test_kind_t kind;
    char *name;
    char *place;
    void *fn0;
    void *fn1;
    int32_t mode; /* 0=normal, 1=skip, 2=only */
    int32_t serial;
    int32_t timed;
    double timeout_ms;
} flick_test_node_t;

typedef struct fx_slot {
    flick_fixture_t *fx;
    void *lazy_cell;
    struct fx_slot *next;
} fx_slot_t;

typedef struct fx_cells {
    void *owner_scope;
    fx_slot_t *slots;
    flick_fixture_t **shared_fx;
    size_t n_shared;
    struct fx_cells *parent;
} fx_cells_t;

typedef struct test_opts {
    const char *filter;
    const char *reporter;
    int32_t jobs;
    int64_t seed;
    int32_t seeded;
    int32_t color;
    int32_t list;
    int32_t forbid_only;
    int32_t timed;
    double timeout_ms;
} test_opts_t;

typedef struct suite_frame {
    flick_test_node_t *layer_node;
    flick_test_node_t **before_all; size_t n_ba;
    flick_test_node_t **before_each; size_t n_be;
    flick_test_node_t **after_each; size_t n_ae;
    flick_test_node_t **after_all; size_t n_aa;
    flick_fixture_t **shared_fx; size_t n_shared;
    fx_cells_t shared_cells;
    int32_t setup_done;
    void *scope_ptr;
    void *svc_ctx;
    char *setup_err;
    int32_t remaining;
} suite_frame_t;

typedef struct flat_test {
    char *full_name;
    flick_test_node_t *node;
    int32_t skip;
    int32_t only;
    int32_t timed;
    double timeout_ms;
    suite_frame_t **suites;
    size_t n_suites;
} flat_test_t;

typedef struct flat_vec {
    flat_test_t *items;
    size_t len, cap;
} flat_vec_t;

char *flick_test_dup_cstr(const char *s);
test_opts_t flick_test_parse_opts(int32_t argc, char **argv);
void flick_test_fv_push(flat_vec_t *v, flat_test_t ft);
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
);
void *flick_test_fx_swap_cur(void *next_cells);
void flick_test_fx_free_slots(fx_cells_t *cells);

#endif
#endif
