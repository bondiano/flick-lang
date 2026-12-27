/*
 * C99 runtime consumer testing freestanding persistent + bounded edit-token
 * transient collections (#2563):
 *   1. 10,000 inserts, overwrites, deletions, and forced hash collisions vs persistent ref.
 *   2. Retained midpoint snapshot bit-for-bit unchanged during in-place private edits.
 *   3. HashSet, Trie (with empty key & pruning), and HashRing parity + perf counters.
 *   4. Nested ADT record alias, escaping closure, failing update, use-after-freeze refusal,
 *      explicit abort + RC drop idempotency, and CPS frame cancellation with 0 leaks.
 */
#include <stdio.h>
#include <stdlib.h>

#include "flick_native.h"

static void check(bool cond, const char *msg) {
    if (!cond) {
        fprintf(stderr, "FAIL: %s\n", msg);
        exit(1);
    }
}

static void rel(void *p) { flick_rc_release((flick_header_t *)p); }
static flick_header_t *ret(void *p) { return flick_rc_retain((flick_header_t *)p); }

static uint32_t colliding_hash(flick_val_t key) {
    int32_t k = key.kind == FLICK_VAL_I32 ? key.as.i32 : 0;
    return (uint32_t)(k & 7); /* Force heavy 8-bucket collisions across keys */
}

static void test_hamt_10k_and_collisions(void) {
    flick_alloc_stats_reset();
    flick_coll_stats_reset();

    flick_hamt_t *empty = flick_hamt_empty(false);
    flick_hamt_transient_t *tr = flick_hamt_begin_transient(empty);
    check(tr != NULL, "begin_transient");

    for (int32_t i = 0; i < 10000; ++i) {
        check(
            flick_hamt_insert_transient(tr, flick_val_i32(i), flick_val_i32(i * 3 + 1), NULL, NULL),
            "10k insert"
        );
    }
    check(flick_hamt_transient_size(tr) == 10000u, "size 10000");

    for (int32_t i = 0; i < 10000; ++i) {
        if ((i % 5) == 0) {
            check(flick_hamt_remove_transient(tr, flick_val_i32(i), NULL, NULL), "remove mod 5");
        } else if ((i % 2) == 0) {
            check(
                flick_hamt_insert_transient(tr, flick_val_i32(i), flick_val_i32(i + 77), NULL, NULL),
                "overwrite even"
            );
        }
    }
    flick_hamt_t *frozen = flick_hamt_freeze(tr);
    check(frozen != NULL, "freeze 10k");
    check(flick_hamt_size(frozen) == 8000u, "size 8000 after deletes");

    /* Use-after-freeze MUST refuse safely without mutating frozen map. */
    check(
        !flick_hamt_insert_transient(tr, flick_val_i32(99999), flick_val_i32(1), NULL, NULL),
        "use-after-freeze insert must fail"
    );
    check(
        !flick_hamt_remove_transient(tr, flick_val_i32(1), NULL, NULL),
        "use-after-freeze remove must fail"
    );
    check(flick_hamt_freeze(tr) == NULL, "double freeze must return NULL");

    flick_coll_stats_t cs = flick_coll_stats();
    check(cs.sessions_entered == 1u, "exactly 1 session entered");
    check(cs.in_place_edits > 10000u, "transient 10k did >10k in-place edits");
    check(cs.copied_nodes < cs.in_place_edits / 4u, "copied_nodes << in_place_edits");

    for (int32_t i = 0; i < 10000; ++i) {
        flick_val_t v = flick_val_unit();
        bool found = flick_hamt_get(frozen, flick_val_i32(i), NULL, NULL, &v);
        if ((i % 5) == 0) {
            check(!found, "deleted key absent");
        } else {
            check(found, "live key present");
            int32_t expected = (i % 2) == 0 ? (i + 77) : (i * 3 + 1);
            check(v.kind == FLICK_VAL_I32 && v.as.i32 == expected, "value exact match");
        }
    }

    rel(tr);
    rel(frozen);
    rel(empty);

    /* Forced hash collisions: compare persistent reference vs transient session. */
    flick_hamt_t *pref = flick_hamt_empty(false);
    flick_hamt_t *tbase = flick_hamt_empty(false);
    flick_hamt_transient_t *ct = flick_hamt_begin_transient(tbase);
    for (int32_t i = 0; i < 400; ++i) {
        flick_hamt_t *next = flick_hamt_insert(
            pref, flick_val_i32(i), flick_val_i32(i * 11), colliding_hash, NULL
        );
        rel(pref);
        pref = next;
        check(
            flick_hamt_insert_transient(
                ct, flick_val_i32(i), flick_val_i32(i * 11), colliding_hash, NULL
            ),
            "collision insert"
        );
    }
    for (int32_t i = 0; i < 400; i += 3) {
        flick_hamt_t *next = flick_hamt_remove(pref, flick_val_i32(i), colliding_hash, NULL);
        rel(pref);
        pref = next;
        check(flick_hamt_remove_transient(ct, flick_val_i32(i), colliding_hash, NULL), "col rem");
    }
    for (int32_t i = 1; i < 400; i += 2) {
        flick_hamt_t *next = flick_hamt_insert(
            pref, flick_val_i32(i), flick_val_i32(i + 900), colliding_hash, NULL
        );
        rel(pref);
        pref = next;
        check(
            flick_hamt_insert_transient(
                ct, flick_val_i32(i), flick_val_i32(i + 900), colliding_hash, NULL
            ),
            "col overwrite"
        );
    }
    flick_hamt_t *cf = flick_hamt_freeze(ct);
    check(flick_hamt_size(cf) == flick_hamt_size(pref), "collision size matches persistent ref");
    for (int32_t i = 0; i < 400; ++i) {
        flick_val_t vr = flick_val_unit(), vt = flick_val_unit();
        bool fr = flick_hamt_get(pref, flick_val_i32(i), colliding_hash, NULL, &vr);
        bool ft = flick_hamt_get(cf, flick_val_i32(i), colliding_hash, NULL, &vt);
        check(fr == ft, "collision presence matches ref");
        if (fr) { check(vr.as.i32 == vt.as.i32, "collision value matches ref"); }
    }
    rel(ct);
    rel(cf);
    rel(tbase);
    rel(pref);

    check(flick_coll_stats().live_nodes == 0u, "0 live nodes after 10k + collisions");
    check(flick_alloc_stats().live_allocations == 0u, "0 live allocs after 10k + collisions");
}

static flick_val_t closure_read_map(
    const flick_closure_t *self, flick_val_t arg, flick_error_t *err_out
) {
    (void)err_out;
    const flick_hamt_t *snap = (const flick_hamt_t *)self->env[0].as.obj;
    flick_val_t out = flick_val_unit();
    if (flick_hamt_get(snap, arg, NULL, NULL, &out)) { return out; }
    return flick_val_i32(-1);
}

static void drop_cps_transient_slot(flick_cps_frame_t *frame) {
    uint64_t *slot0 = flick_cps_frame_slot_ptr(frame, 0u);
    if (slot0 != NULL && *slot0 != 0u) {
        flick_rc_release((flick_header_t *)(uintptr_t)(*slot0));
        *slot0 = 0u;
    }
}

static void test_midpoint_snapshot_aliases_and_cps_abort(void) {
    flick_alloc_stats_reset();
    flick_coll_stats_reset();

    flick_hamt_t *empty = flick_hamt_empty(false);
    flick_hamt_transient_t *t1 = flick_hamt_begin_transient(empty);
    for (int32_t i = 0; i < 500; ++i) {
        check(flick_hamt_insert_transient(t1, flick_val_i32(i), flick_val_i32(i), NULL, NULL), "t1");
    }
    flick_hamt_t *mid = flick_hamt_freeze(t1);
    rel(t1);
    rel(empty);

    /* Alias midpoint inside nested ADT record AND escaping closure. */
    flick_val_t rec_field = flick_val_obj(ret(mid));
    flick_adt_t *record = flick_adt_new(1u, 1u, &rec_field);
    flick_val_t cap = flick_val_obj(ret(mid));
    flick_closure_t *getter = flick_closure_new(closure_read_map, 1u, 1u, &cap);

    /* Second transient session on `mid`: must COW shared nodes, then edit private nodes in place. */
    flick_coll_stats_t before = flick_coll_stats();
    flick_hamt_transient_t *t2 = flick_hamt_begin_transient(mid);
    for (int32_t i = 0; i < 1000; ++i) {
        if ((i % 3) == 0 && i < 500) {
            check(flick_hamt_remove_transient(t2, flick_val_i32(i), NULL, NULL), "t2 rem");
        } else {
            check(
                flick_hamt_insert_transient(t2, flick_val_i32(i), flick_val_i32(i + 5000), NULL, NULL),
                "t2 ins"
            );
        }
    }
    flick_hamt_t *after = flick_hamt_freeze(t2);
    flick_coll_stats_t after_st = flick_coll_stats();
    check(after_st.copied_nodes > before.copied_nodes, "shared midpoint nodes copied on first write");
    check(after_st.in_place_edits > before.in_place_edits, "private nodes mutated in place");

    const flick_hamt_t *via_rec = (const flick_hamt_t *)flick_adt_field_borrow(record, 0u).as.obj;
    for (int32_t i = 0; i < 500; ++i) {
        flick_val_t v1 = flick_val_unit(), v2 = flick_val_unit();
        check(flick_hamt_get(mid, flick_val_i32(i), NULL, NULL, &v1) && v1.as.i32 == i, "mid intact");
        check(flick_hamt_get(via_rec, flick_val_i32(i), NULL, NULL, &v2) && v2.as.i32 == i, "rec intact");
        flick_error_t err = flick_error_ok();
        flick_val_t v3 = flick_closure_call(getter, flick_val_i32(i), &err);
        check(err.kind == FLICK_OK && v3.as.i32 == i, "closure snapshot intact");
    }

    /* Failing update + explicit abort + idempotent RC release. */
    flick_hamt_transient_t *t_fail = flick_hamt_begin_transient(mid);
    for (int32_t i = 0; i < 50; ++i) {
        check(flick_hamt_insert_transient(t_fail, flick_val_i32(i), flick_val_i32(-99), NULL, NULL), "fail ins");
    }
    flick_hamt_abort(t_fail);
    check(
        !flick_hamt_insert_transient(t_fail, flick_val_i32(1), flick_val_i32(2), NULL, NULL),
        "insert after abort must fail"
    );
    rel(t_fail);

    /* CPS frame cancellation holding a live transient session in slot 0. */
    flick_hamt_transient_t *t_cps = flick_hamt_begin_transient(mid);
    for (int32_t i = 0; i < 120; ++i) {
        check(flick_hamt_insert_transient(t_cps, flick_val_i32(i), flick_val_i32(888), NULL, NULL), "cps ins");
    }
    flick_cps_frame_t *frame = flick_cps_frame_alloc(NULL, 0u, 1u, drop_cps_transient_slot);
    check(frame != NULL, "cps frame alloc");
    *flick_cps_frame_slot_ptr(frame, 0u) = (uint64_t)(uintptr_t)t_cps;
    flick_cps_frame_drop(frame);

    for (int32_t i = 0; i < 500; ++i) {
        flick_val_t v = flick_val_unit();
        check(flick_hamt_get(mid, flick_val_i32(i), NULL, NULL, &v) && v.as.i32 == i, "mid after abort");
    }

    rel(t2);
    rel(after);
    rel(getter);
    rel(record);
    rel(mid);
    flick_cont_pool_drain();

    check(flick_coll_stats().live_nodes == 0u, "0 live nodes after snapshot/alias/CPS abort");
    check(flick_alloc_stats().live_allocations == 0u, "0 live allocs after snapshot/alias/CPS abort");
}

static void test_hashset_trie_and_hashring(void) {
    flick_alloc_stats_reset();
    flick_coll_stats_reset();

    flick_hamt_t *s0 = flick_hamt_empty(true);
    flick_hamt_transient_t *st = flick_hamt_begin_transient(s0);
    for (int32_t i = 0; i < 500; ++i) {
        check(flick_hamt_insert_transient(st, flick_val_i32(i % 200), flick_val_unit(), NULL, NULL), "set ins");
    }
    for (int32_t i = 0; i < 50; ++i) {
        check(flick_hamt_remove_transient(st, flick_val_i32(i), NULL, NULL), "set rem");
    }
    flick_hamt_t *s1 = flick_hamt_freeze(st);
    check(flick_hamt_size(s1) == 150u, "set size 150");
    check(!flick_hamt_has(s1, flick_val_i32(10), NULL, NULL), "set removed absent");
    check(flick_hamt_has(s1, flick_val_i32(120), NULL, NULL), "set present");
    rel(st);
    rel(s1);
    rel(s0);

    flick_trie_t *tr0 = flick_trie_empty();
    flick_trie_transient_t *tt1 = flick_trie_begin_transient(tr0);
    flick_utf16_t *k_empty = flick_utf16_from_ascii("", 0u);
    flick_utf16_t *k_a = flick_utf16_from_ascii("alpha", 5u);
    flick_utf16_t *k_b = flick_utf16_from_ascii("alpine", 6u);
    flick_utf16_t *k_c = flick_utf16_from_ascii("beta", 4u);
    check(flick_trie_insert_transient(tt1, k_empty, flick_val_i32(1)), "trie empty");
    check(flick_trie_insert_transient(tt1, k_a, flick_val_i32(2)), "trie alpha");
    check(flick_trie_insert_transient(tt1, k_b, flick_val_i32(3)), "trie alpine");
    flick_trie_t *tr_mid = flick_trie_freeze(tt1);
    check(flick_trie_size(tr_mid) == 3u, "trie mid size 3");

    flick_trie_transient_t *tt2 = flick_trie_begin_transient(tr_mid);
    check(flick_trie_insert_transient(tt2, k_a, flick_val_i32(22)), "trie overwrite");
    check(flick_trie_insert_transient(tt2, k_c, flick_val_i32(4)), "trie beta");
    check(flick_trie_remove_transient(tt2, k_b), "trie remove alpine");
    check(flick_trie_remove_transient(tt2, k_empty), "trie remove empty");
    flick_trie_t *tr_end = flick_trie_freeze(tt2);

    flick_val_t v = flick_val_unit();
    check(flick_trie_size(tr_mid) == 3u, "trie mid still 3");
    check(flick_trie_get(tr_mid, k_a, &v) && v.as.i32 == 2, "trie mid alpha untouched");
    check(flick_trie_get(tr_mid, k_b, &v) && v.as.i32 == 3, "trie mid alpine untouched");
    check(flick_trie_size(tr_end) == 2u, "trie end size 2");
    check(flick_trie_get(tr_end, k_a, &v) && v.as.i32 == 22, "trie end alpha updated");
    check(!flick_trie_has(tr_end, k_b), "trie end alpine gone");
    check(!flick_trie_has(tr_end, k_empty), "trie end empty gone");

    rel(tt1); rel(tt2); rel(tr_end); rel(tr_mid); rel(tr0);
    rel(k_empty); rel(k_a); rel(k_b); rel(k_c);

    flick_hashring_t *r0 = flick_hashring_make(16);
    flick_hashring_transient_t *rt1 = flick_hashring_begin_transient(r0);
    flick_utf16_t *n0 = flick_utf16_from_ascii("node-0", 6u);
    flick_utf16_t *n1 = flick_utf16_from_ascii("node-1", 6u);
    flick_utf16_t *n2 = flick_utf16_from_ascii("node-2", 6u);
    flick_utf16_t *probe = flick_utf16_from_ascii("user:42", 7u);
    check(flick_hashring_add_transient(rt1, n0, flick_val_i32(10), 1.0), "ring add n0");
    check(flick_hashring_add_transient(rt1, n1, flick_val_i32(20), 1.0), "ring add n1");
    flick_hashring_t *r_mid = flick_hashring_freeze(rt1);

    flick_hashring_transient_t *rt2 = flick_hashring_begin_transient(r_mid);
    check(flick_hashring_add_transient(rt2, n2, flick_val_i32(30), 2.0), "ring add n2");
    check(flick_hashring_remove_transient(rt2, n0), "ring rem n0");
    flick_hashring_t *r_end = flick_hashring_freeze(rt2);

    flick_hashring_t *rp1 = flick_hashring_add(r0, n1, flick_val_i32(20), 1.0);
    flick_hashring_t *rp2 = flick_hashring_add(rp1, n2, flick_val_i32(30), 2.0);
    flick_val_t vt = flick_val_unit(), vp = flick_val_unit();
    check(flick_hashring_has(r_mid, n0) && !flick_hashring_has(r_end, n0), "ring mid intact");
    check(flick_hashring_get(r_end, probe, &vt), "ring transient get");
    check(flick_hashring_get(rp2, probe, &vp), "ring persistent get");
    check(vt.as.i32 == vp.as.i32, "ring transient matches persistent lookup");

    rel(rt1); rel(rt2); rel(r_end); rel(r_mid); rel(rp2); rel(rp1); rel(r0);
    rel(n0); rel(n1); rel(n2); rel(probe);

    check(flick_coll_stats().live_nodes == 0u, "0 live nodes after set/trie/ring");
    check(flick_alloc_stats().live_allocations == 0u, "0 live allocs after set/trie/ring");
}

int main(void) {
    test_hamt_10k_and_collisions();
    test_midpoint_snapshot_aliases_and_cps_abort();
    test_hashset_trie_and_hashring();
    printf("transients_consumer: PASS\n");
    return 0;
}
