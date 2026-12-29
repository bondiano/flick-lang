/*
 * POSIX native test runner, property generators (`Gen.*`), and virtual clock
 * (`Test.clock_test`, `Test.adjust`, `Test.set_time`) for `flick test --target native`.
 */
#ifndef FLICK_NATIVE_TEST_H
#define FLICK_NATIVE_TEST_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Header flag bit 8 stamped on `Test.AssertionFailed` payloads. */
#define FLICK_FLAG_TEST_ASSERTION (1u << 8)

/* Mulberry32 PRNG state shared between `par_test_gen.c` and `par_test_run.c`. */
typedef struct flick_rng {
    uint32_t state;
} flick_rng_t;

double flick_rng_next(flick_rng_t *rng);

/* Gen.* constructors (consume owned reference arguments; return RC Gen handle). */
void *flick_gen_constant(void *val_boxed);
void *flick_gen_number(double low, double high);
void *flick_gen_int(int32_t low, int32_t high);
void *flick_gen_bool(void);
void *flick_gen_string(int32_t max_len);
void *flick_gen_list(int32_t max_len, void *elem_gen);
void *flick_gen_one_of(void *values_list);
void *flick_gen_pair(void *gen_a, void *gen_b);
void *flick_gen_map(void *fn_cl, void *gen_a);
void *flick_gen_function(void *hash_dict, void *gen_b);

/* Evaluates a Gen handle with `rng`, returning an owned boxed Flick value. */
void *flick_gen_sample(void *gen_ptr, flick_rng_t *rng);

/* Formats a boxed Flick value for property counterexample previews (malloc'd UTF-8). */
char *flick_test_preview_utf8(const void *val_ptr);

/* Test.* constructors (consume owned reference arguments; return RC Test/Fixture handle). */
void *flick_test_at(void *place_utf16, void *test_ptr);
void *flick_test_pure(void *name_utf16, void *body_cl);
void *flick_test_effect(void *name_utf16, void *task_cl);
void *flick_test_clock(void *name_utf16, void *task_cl);
void *flick_test_property(void *name_utf16, void *gen_ptr, void *check_cl);
void *flick_test_group(void *name_utf16, void *tests_list);
void *flick_test_suite(void *name_utf16, void *layer_ptr, void *tests_list);
void *flick_test_skip(void *test_ptr);
void *flick_test_only(void *test_ptr);
void *flick_test_serial(void *test_ptr);
void *flick_test_timeout(double millis, void *test_ptr);
void *flick_test_before_all(void *task_cl);
void *flick_test_before_each(void *task_cl);
void *flick_test_after_each(void *task_cl);
void *flick_test_after_all(void *task_cl);
void *flick_test_fixture(void *key_utf16, uint64_t (*tramp)(void *), void *init_cl, uint32_t is_ptr);
void *flick_test_shared(void *key_utf16, uint64_t (*tramp)(void *), void *init_cl, uint32_t is_ptr);
void *flick_test_share(void *fixture_ptr);
void *flick_test_use(void *fixture_ptr);

/* Virtual clock operations for `Test.clock_test`. */
void flick_test_adjust(double millis);
void flick_test_set_time(double millis);
void flick_test_clock_run_task(void *task_cl);

/* Suite entry & main driver for `flick test --target native`. */
typedef struct flick_test_suite_entry {
    const char *module_name;
    void *tests_list;
} flick_test_suite_entry_t;

int32_t flick_test_run_suites(
    int32_t argc,
    char **argv,
    const flick_test_suite_entry_t *suites,
    int32_t suite_count
);

/* Internal shared helper to encode a `flick_utf16_t` to malloc'd NUL-terminated UTF-8. */
char *flick_test_utf16_to_utf8(const void *u16_ptr);

#ifdef __cplusplus
}
#endif

#endif /* FLICK_NATIVE_TEST_H */
