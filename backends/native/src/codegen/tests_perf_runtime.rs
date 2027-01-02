//! Regression tests for PR #2 native runtime and codegen optimizations:
//! - Slab RC allocator, `flick_rc_reuse` preserving `FLICK_FLAG_SLAB`, and `flick_rc_pool_drain`.
//! - Flat inline managed-aggregate arrays (`FLICK_ELEM_AGG_MANAGED`, clone/concat/reverse).
//! - Single-lookup `flick_hamt_modify_owned_raw` (in-place when unique, COW when shared).
//! - Iterative `flick_trie_insert_transient` and zero-allocation `flick_trie_count_filter_raw`.
//! - Exact `flick_utf16_from_f64` fast decimal path, `flick_utf16_from_u64`, zero-copy `slice`.
//! - Thread-local idle cache in `bump_arena.c` preserving `live_arena_bytes == 0`.

use std::path::Path;
use std::process::Command;
use std::{env, fs, process};

use crate::runtime_assets::RuntimeUsage;

const PERF_RT_DRIVER_C: &str = r#"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "flick_native.h"
#include "flick_native_ext.h"
#include "flick_native_collections.h"

typedef struct agg_pair {
    flick_utf16_t *label;
    int32_t score;
    int32_t pad;
} agg_pair_t;

static void agg_drop(void *elem) {
    agg_pair_t *p = (agg_pair_t *)elem;
    if (p->label != NULL) {
        flick_rc_release(&p->label->header);
        p->label = NULL;
    }
}

static void agg_retain(void *elem) {
    agg_pair_t *p = (agg_pair_t *)elem;
    if (p->label != NULL) {
        (void)flick_rc_retain(&p->label->header);
    }
}

static uint64_t dbl_mod(void *env, uint64_t old_bits) {
    (void)env;
    return (uint64_t)((uint32_t)old_bits * 2u);
}

static uint64_t trie_mul2(void *env, uint64_t val_bits, flick_utf16_t *key) {
    (void)env;
    if (key != NULL) flick_rc_release(&key->header);
    return (uint64_t)((uint32_t)val_bits * 2u);
}

static int32_t trie_ge6(void *env, uint64_t val_bits, flick_utf16_t *key) {
    (void)env;
    if (key != NULL) flick_rc_release(&key->header);
    return ((int32_t)(uint32_t)val_bits) >= 6 ? 1 : 0;
}

static int check_f64_exact(double v, const char *expected) {
    flick_utf16_t *got = flick_utf16_from_f64(v);
    flick_utf16_t *exp = flick_utf16_from_ascii(expected, (uint32_t)strlen(expected));
    int ok = flick_utf16_eq(got, exp) ? 1 : 0;
    flick_rc_release(&got->header);
    flick_rc_release(&exp->header);
    return ok;
}

int main(void) {
    flick_alloc_stats_reset();

    /* 1. Slab RC + DropReuse preserves FLICK_FLAG_SLAB + drain frees cleanly */
    flick_utf16_t *s1 = flick_utf16_from_ascii("hello", 5u);
    if ((s1->header.flags & FLICK_FLAG_SLAB) == 0u) return 10;
    flick_header_t *tok = flick_rc_drop_reuse(&s1->header);
    if (tok == NULL) return 11;
    flick_header_t *reused = flick_rc_reuse(tok, tok->size, FLICK_TAG_UTF16, NULL);
    if ((reused->flags & FLICK_FLAG_SLAB) == 0u) return 12;
    flick_rc_release(reused);
    flick_rc_pool_drain();
    if (flick_alloc_stats().live_allocations != 0u) return 13;

    /* 2. Flat inline FLICK_ELEM_AGG_MANAGED arrays: new, clone, reverse, concat */
    flick_array_t *arr = flick_array_new_agg(
        3u, 3u, (uint32_t)sizeof(agg_pair_t), agg_drop, agg_retain, FLICK_TAG_LIST
    );
    agg_pair_t *slots = (agg_pair_t *)flick_array_data(arr);
    for (int32_t i = 0; i < 3; ++i) {
        slots[i].label = flick_utf16_prefix_i64("p-", 2u, i);
        slots[i].score = i * 10;
        slots[i].pad = 0;
    }
    flick_array_t *cl = flick_array_clone(arr, FLICK_TAG_LIST);
    flick_array_t *rev = flick_list_reverse(cl);
    flick_array_t *cat = flick_array_concat_owned(cl, rev);
    if (flick_array_len(cat) != 6u) return 20;
    agg_pair_t *cs = (agg_pair_t *)flick_array_data(cat);
    if (cs[0].score != 0 || cs[2].score != 20 || cs[3].score != 20 || cs[5].score != 0) return 21;
    flick_rc_release(&arr->header);
    flick_rc_release(&rev->header);
    flick_rc_release(&cat->header);
    if (flick_alloc_stats().live_allocations != 0u) return 22;

    /* 3. Single-lookup flick_hamt_modify_owned_raw: in-place (rc==1) and COW (rc>1) */
    flick_hamt_t *m = flick_hamt_empty_raw(0);
    flick_hamt_transient_t *tr = flick_hamt_begin_transient(m);
    flick_rc_release((flick_header_t *)m);
    for (int32_t i = 0; i < 64; ++i) {
        flick_utf16_t *k = flick_utf16_prefix_i64("k-", 2u, i);
        (void)flick_hamt_insert_transient_raw(tr, FLICK_VAL_OBJ, (uint64_t)(uintptr_t)k, FLICK_VAL_I32, (uint64_t)(uint32_t)i);
        flick_rc_release(&k->header);
    }
    m = flick_hamt_freeze(tr);
    flick_rc_release((flick_header_t *)tr);
    /* Shared COW check: retain m before modifying k-5 */
    flick_hamt_t *snap = (flick_hamt_t *)flick_rc_retain((flick_header_t *)m);
    flick_utf16_t *k5 = flick_utf16_from_ascii("k-5", 3u);
    m = flick_hamt_modify_owned_raw(m, FLICK_VAL_OBJ, (uint64_t)(uintptr_t)k5, FLICK_VAL_I32, dbl_mod, NULL);
    uint64_t v_snap = 0u, v_mod = 0u;
    if (!flick_hamt_get_raw(snap, FLICK_VAL_OBJ, (uint64_t)(uintptr_t)k5, &v_snap) || (uint32_t)v_snap != 5u) return 30;
    if (!flick_hamt_get_raw(m, FLICK_VAL_OBJ, (uint64_t)(uintptr_t)k5, &v_mod) || (uint32_t)v_mod != 10u) return 31;
    flick_rc_release((flick_header_t *)snap);
    /* Unique in-place check: m now has rc==1 */
    m = flick_hamt_modify_owned_raw(m, FLICK_VAL_OBJ, (uint64_t)(uintptr_t)k5, FLICK_VAL_I32, dbl_mod, NULL);
    if (!flick_hamt_get_raw(m, FLICK_VAL_OBJ, (uint64_t)(uintptr_t)k5, &v_mod) || (uint32_t)v_mod != 20u) return 32;
    flick_rc_release(&k5->header);
    flick_rc_release((flick_header_t *)m);
    if (flick_alloc_stats().live_allocations != 0u) return 33;

    /* 4. Iterative flick_trie_insert_transient + zero-alloc flick_trie_count_filter_raw */
    flick_trie_t *t = flick_trie_empty();
    flick_trie_transient_t *tt = flick_trie_begin_transient(t);
    flick_rc_release((flick_header_t *)t);
    const char *words[5] = { "a", "ab", "abc", "abcd", "abcde" };
    for (int32_t i = 0; i < 5; ++i) {
        flick_utf16_t *w = flick_utf16_from_ascii(words[i], (uint32_t)(i + 1));
        (void)flick_trie_insert_transient_raw(tt, w, FLICK_VAL_I32, (uint64_t)(uint32_t)(i + 1));
        flick_rc_release(&w->header);
    }
    t = flick_trie_freeze(tt);
    flick_rc_release((flick_header_t *)tt);
    /* Lengths 1..5 doubled -> 2,4,6,8,10 -> >=6 matches 3 entries */
    int32_t matched = flick_trie_count_filter_raw(t, 0u, trie_mul2, NULL, 0u, trie_ge6, NULL);
    if (matched != 3) return 40;
    flick_rc_release((flick_header_t *)t);
    if (flick_alloc_stats().live_allocations != 0u) return 41;

    /* 5. Exact flick_utf16_from_f64 fast decimal path + slice zero-copy + u64 */
    if (!check_f64_exact(0.0, "0")) return 50;
    if (!check_f64_exact(0.001, "0.001")) return 51;
    if (!check_f64_exact(0.125, "0.125")) return 52;
    if (!check_f64_exact(0.5, "0.5")) return 53;
    if (!check_f64_exact(-0.375, "-0.375")) return 54;
    if (!check_f64_exact(123.05, "123.05")) return 55;
    if (!check_f64_exact(0.1 + 0.2, "0.30000000000000004")) return 56;
    if (!check_f64_exact(INFINITY, "Infinity")) return 57;
    if (!check_f64_exact(-INFINITY, "-Infinity")) return 58;
    if (!check_f64_exact(NAN, "NaN")) return 59;
    flick_utf16_t *orig = flick_utf16_from_u64(UINT64_C(18446744073709551615));
    flick_utf16_t *whole = flick_utf16_slice_i32(orig, 0, (int32_t)orig->len);
    if (whole != orig) return 60;
    flick_utf16_t *dot = flick_utf16_from_ascii("7", 1u);
    if (flick_utf16_index_of(orig, dot) != 5) return 61;
    flick_rc_release(&dot->header);
    flick_rc_release(&whole->header);
    flick_rc_release(&orig->header);
    if (flick_alloc_stats().live_allocations != 0u) return 62;

    /* 6. Thread-local idle bump arena reuse preserves live_arena_bytes == 0 */
    flick_arena_stats_reset();
    for (int i = 0; i < 16; ++i) {
        flick_bump_arena_t *a = flick_bump_arena_create(8192u, 262144u);
        flick_utf16_t *tmp_s = flick_bump_arena_utf16_from_ascii(a, "abc", 3u);
        if (tmp_s == NULL || tmp_s->len != 3u) return 70;
        flick_bump_arena_destroy(a);
    }
    flick_arena_stats_t as = flick_arena_stats();
    if (as.live_arena_bytes != 0u || as.arenas_created != 16u || as.arenas_destroyed != 16u) return 71;

    flick_rc_pool_drain();
    return flick_alloc_stats().live_allocations == 0u ? 0 : 99;
}
"#;

#[test]
fn native_perf_runtime_invariants_and_zero_leaks() {
    if Command::new("clang").arg("--version").output().is_err() {
        return;
    }
    let mut usage = RuntimeUsage::empty();
    usage.mark_array();
    usage.mark_utf16();
    usage.mark_collections();
    usage.mark_arena();

    let tmp = env::temp_dir().join(format!("flick-perf-rt-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");
    for (rel, body) in usage.selected_files() {
        let p = tmp.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("mkdir rt");
        }
        fs::write(p, body).expect("write rt");
    }

    let drv = tmp.join("driver.c");
    let exe = tmp.join("perf_rt_check");
    fs::write(&drv, PERF_RT_DRIVER_C).expect("write driver");
    let mut cc = Command::new("clang");
    cc.env("NIX_HARDENING_ENABLE", "").args([
        "-O2",
        "-std=c99",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-I",
        tmp.join("runtime/include").to_str().expect("inc"),
        drv.to_str().expect("drv"),
    ]);
    for (rel, _) in usage.selected_files() {
        if Path::new(rel).extension().is_some_and(|e| e == "c") {
            cc.arg(tmp.join(rel));
        }
    }
    cc.args(["-lm", "-o", exe.to_str().expect("exe")]);
    let cc_out = cc.output().expect("clang");
    assert!(
        cc_out.status.success(),
        "clang failed: {}",
        String::from_utf8_lossy(&cc_out.stderr)
    );
    let out = Command::new(&exe).output().expect("run");
    assert!(
        out.status.success(),
        "perf_rt_check failed: {:?}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = fs::remove_dir_all(&tmp);
}
