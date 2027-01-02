/*
 * Independent C99 oracle test harness for N0 (#489) LLVM execution profile.
 * Verifies every required semantic area and runs 1,000,000 direct + mutual
 * tail calls on a constrained 512 KiB pthread stack.
 */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>

/* Runtime probe stats */
extern void flick_n0_reset_stats(void);
extern uint64_t flick_n0_alloc_count(void);
extern uint64_t flick_n0_free_count(void);
extern uint64_t flick_n0_reuse_count(void);
extern int64_t flick_n0_live_allocs(void);
extern int32_t flick_n0_trace_len(void);
extern int32_t flick_n0_trace_at(int32_t idx);
extern void flick_n0_reset_defects(void);
extern int32_t flick_n0_defect_count(void);

/* numeric.ll exports */
extern int32_t flick_wrap_add_i32(int32_t a, int32_t b);
extern int32_t flick_safe_sdiv_i32(int32_t a, int32_t b);
extern int32_t flick_safe_srem_i32(int32_t a, int32_t b);
extern int8_t flick_wrap_add_i8(int8_t a, int8_t b);
extern uint8_t flick_wrap_sub_u8(uint8_t a, uint8_t b);
extern int64_t flick_safe_sdiv_i64(int64_t a, int64_t b);
extern int32_t flick_checked_add_i32(int32_t a, int32_t b, int32_t *out);
extern int32_t flick_unsafe_sdiv_i32(int32_t a, int32_t b);

/* tail_native.ll exports */
extern int32_t flick_tail_direct_sum(int32_t n);
extern int32_t flick_tail_mutual_is_even(int32_t n);

/* rc_arena.ll exports */
extern int64_t flick_rc_reuse_and_arena_test(int32_t iters);

/* closures_adt.ll exports */
extern int32_t flick_closure_and_adt_test(int32_t x);

/* strings_utf16.ll exports */
extern int32_t flick_utf16_test(void);

/* handlers_ffi.ll exports */
extern int32_t flick_score_direct(int32_t n, int32_t seed);
extern int32_t flick_handler_oneshot_and_ffi_test(int32_t x);

static int g_failures = 0;

#define CHECK_EQ(name, got, want)                                              \
    do {                                                                       \
        int64_t _g = (int64_t)(got);                                           \
        int64_t _w = (int64_t)(want);                                          \
        if (_g != _w) {                                                        \
            fprintf(stderr, "FAIL %s: got %lld, want %lld\n",                  \
                    (name), (long long)_g, (long long)_w);                     \
            g_failures++;                                                      \
        }                                                                      \
    } while (0)

typedef struct TailThreadResult {
    int32_t direct_out;
    int32_t mutual_even_out;
    int32_t mutual_odd_out;
} TailThreadResult;

static void *run_tail_calls_small_stack(void *arg) {
    TailThreadResult *r = (TailThreadResult *)arg;
    r->direct_out = flick_tail_direct_sum(1000000);
    r->mutual_even_out = flick_tail_mutual_is_even(1000000);
    r->mutual_odd_out = flick_tail_mutual_is_even(999999);
    return NULL;
}

int main(void) {
    /* 1. Numeric policy checks */
    CHECK_EQ("Int.max + 1", flick_wrap_add_i32(INT32_MAX, 1), INT32_MIN);
    CHECK_EQ("7 / 0", flick_safe_sdiv_i32(7, 0), 0);
    CHECK_EQ("INT_MIN / -1", flick_safe_sdiv_i32(INT32_MIN, -1), INT32_MIN);
    CHECK_EQ("-7 / 2", flick_safe_sdiv_i32(-7, 2), -3);
    CHECK_EQ("7 % 0", flick_safe_srem_i32(7, 0), 0);
    CHECK_EQ("INT_MIN % -1", flick_safe_srem_i32(INT32_MIN, -1), 0);
    CHECK_EQ("-7 % 2", flick_safe_srem_i32(-7, 2), -1);
    CHECK_EQ("7 % -2", flick_safe_srem_i32(7, -2), 1);
    CHECK_EQ("127i8 + 1i8", flick_wrap_add_i8(127, 1), -128);
    CHECK_EQ("0u8 - 1u8", flick_wrap_sub_u8(0, 1), 255);
    CHECK_EQ("INT64_MIN / -1", flick_safe_sdiv_i64(INT64_MIN, -1), INT64_MIN);

    int32_t checked_out = 0;
    CHECK_EQ("checked_add ok flag", flick_checked_add_i32(10, 20, &checked_out), 1);
    CHECK_EQ("checked_add ok val", checked_out, 30);
    CHECK_EQ("checked_add ovf flag", flick_checked_add_i32(INT32_MAX, 1, &checked_out), 0);

    flick_n0_reset_defects();
    CHECK_EQ("unsafe_div ok", flick_unsafe_sdiv_i32(20, 4), 5);
    CHECK_EQ("unsafe_div ok defects", flick_n0_defect_count(), 0);
    (void)flick_unsafe_sdiv_i32(20, 0);
    CHECK_EQ("unsafe_div zero defect", flick_n0_defect_count(), 1);

    /* 2. 1,000,000 direct + mutual tail calls on a constrained 512 KiB stack */
    pthread_t th;
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) != 0) abort();
    if (pthread_attr_setstacksize(&attr, 512u * 1024u) != 0) abort();
    TailThreadResult tr = {0, 0, 0};
    if (pthread_create(&th, &attr, run_tail_calls_small_stack, &tr) != 0) abort();
    if (pthread_join(th, NULL) != 0) abort();
    pthread_attr_destroy(&attr);
    CHECK_EQ("tail_direct 1M", tr.direct_out, 1000000);
    CHECK_EQ("tail_mutual 1M even", tr.mutual_even_out, 1);
    CHECK_EQ("tail_mutual 999999 odd", tr.mutual_odd_out, 0);

    /* 3. Perceus RC, unique reuse, scoped LIFO arena, zero leaks */
    flick_n0_reset_stats();
    int64_t rc_sum = flick_rc_reuse_and_arena_test(1000);
    /* Each iteration updates value from i to i+1 via reuse + sums arena pair */
    CHECK_EQ("rc_arena sum", rc_sum, 1000500);
    CHECK_EQ("rc_arena reuse > 0", flick_n0_reuse_count() == 1000 ? 1 : 0, 1);
    CHECK_EQ("rc_arena live allocs == 0", flick_n0_live_allocs(), 0);
    /* LIFO finalizer order: pushed 10 then 20 -> must fire 20 then 10 */
    CHECK_EQ("rc_arena trace len", flick_n0_trace_len(), 2);
    CHECK_EQ("rc_arena lifo[0]", flick_n0_trace_at(0), 20);
    CHECK_EQ("rc_arena lifo[1]", flick_n0_trace_at(1), 10);

    /* 4. Closures + niche-packed Option + tagged ADT switch */
    flick_n0_reset_stats();
    int32_t cadt = flick_closure_and_adt_test(10);
    CHECK_EQ("closures_adt(10)", cadt, 77);
    CHECK_EQ("closures_adt live allocs == 0", flick_n0_live_allocs(), 0);

    /* 5. UTF-16 strings (BMP + surrogate pair U+1F600 = 2 code units) */
    flick_n0_reset_stats();
    int32_t utf16 = flick_utf16_test();
    CHECK_EQ("utf16 test checksum", utf16, 1);
    CHECK_EQ("utf16 live allocs == 0", flick_n0_live_allocs(), 0);

    /* 6. Handlers (#2530 score oracle + one-shot frame + duplicate resume reject + C-ABI callback) */
    CHECK_EQ("score(0, 42)", flick_score_direct(0, 42), 42);
    CHECK_EQ("score(1, 0)", flick_score_direct(1, 0), 13872);
    CHECK_EQ("score(1048576, 12345)", flick_score_direct(1048576, 12345), 15158);

    flick_n0_reset_stats();
    int32_t hffi = flick_handler_oneshot_and_ffi_test(7);
    CHECK_EQ("handler_oneshot_and_ffi(7)", hffi, 100);
    CHECK_EQ("handler_oneshot_and_ffi live allocs == 0", flick_n0_live_allocs(), 0);

    if (g_failures != 0) {
        fprintf(stderr, "TOTAL FAILURES: %d\n", g_failures);
        return 1;
    }

    long peak_rss_kb = 0;
#ifdef __linux__
    FILE *st = fopen("/proc/self/status", "r");
    if (st) {
        char line[256];
        while (fgets(line, sizeof(line), st)) {
            long val = 0;
            if (sscanf(line, "VmHWM: %ld kB", &val) == 1) {
                peak_rss_kb = val;
                break;
            }
        }
        fclose(st);
    }
#endif
    if (peak_rss_kb == 0) {
        struct rusage ru;
        getrusage(RUSAGE_SELF, &ru);
        peak_rss_kb = ru.ru_maxrss;
    }
    printf("{\"ok\":true,\"score\":15158,\"maxrss_kb\":%ld}\n", peak_rss_kb);
    return 0;
}
