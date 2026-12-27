/*
 * C99 standalone consumer for native Bytes, Array, List, and OwnedArray slices.
 */
#include "flick_native.h"

#include <stdio.h>
#include <stdlib.h>

#define CHECK(cond, msg)                                                      \
    do {                                                                      \
        if (!(cond)) {                                                        \
            fprintf(stderr, "FAIL (%s:%d): %s\n", __FILE__, __LINE__, (msg)); \
            return 1;                                                         \
        }                                                                     \
    } while (0)

static int test_bytes_and_arrays(void) {
    flick_alloc_stats_reset();
    /* UTF-8 roundtrip with emoji surrogate pair (a + U+1F600 + b). */
    const uint16_t units[4] = { 'a', 0xD83Du, 0xDE00u, 'b' };
    flick_utf16_t *s = flick_utf16_from_units(units, 4u);
    flick_bytes_t *b = flick_bytes_encode_utf8(s);
    CHECK(b != NULL && flick_bytes_len(b) == 6u, "UTF-8 encode length mismatch");
    CHECK(flick_bytes_at(b, 0u) == 'a' && flick_bytes_at(b, 5u) == 'b', "UTF-8 bytes mismatch");
    flick_utf16_t *decoded = flick_bytes_decode_utf8(b);
    CHECK(decoded != NULL && flick_utf16_eq(s, decoded), "UTF-8 roundtrip mismatch");

    /* Invalid UTF-8 rejected with NULL. */
    const uint8_t bad_utf8[2] = { 0xC0u, 0xAFu };
    flick_bytes_t *bad = flick_bytes_new(bad_utf8, 2u);
    CHECK(flick_bytes_decode_utf8(bad) == NULL, "overlong UTF-8 must be rejected");

    /* Bytes <-> List<Int> + constant-time eq + slice. */
    flick_array_t *lst = flick_bytes_to_list(b);
    CHECK(lst != NULL && flick_array_len(lst) == 6u, "bytes_to_list length mismatch");
    int32_t err_idx = -1, err_val = -1;
    flick_bytes_t *b2 = flick_bytes_from_list(lst, &err_idx, &err_val);
    CHECK(b2 != NULL && flick_bytes_equal_ct(b, b2), "bytes_from_list roundtrip failed");
    flick_bytes_t *sl = flick_bytes_slice(b, 1, 5);
    CHECK(sl != NULL && flick_bytes_len(sl) == 4u, "bytes_slice failed");

    /* Zero-copy list tail + OwnedArray split/join checks. */
    flick_array_t *tail = flick_array_tail_slice(lst, 2u);
    CHECK(tail != NULL && flick_array_len(tail) == 4u, "tail slice length mismatch");
    flick_array_t *cat = flick_array_concat(lst, tail);
    CHECK(cat != NULL && flick_array_len(cat) == 10u, "array concat length mismatch");

    flick_array_t *backing = flick_array_clone(lst, FLICK_TAG_ARRAY);
    flick_owned_array_t *oa = flick_owned_new(backing, 0u, 6u);
    (void)flick_rc_retain(&backing->header);
    flick_owned_array_t *left = flick_owned_new(backing, 0u, 2u);
    (void)flick_rc_retain(&backing->header);
    flick_owned_array_t *right = flick_owned_new(backing, 2u, 6u);
    CHECK(flick_owned_join_check(left, right) == 0, "adjacent join must succeed");
    CHECK(flick_owned_join_check(right, left) == 3, "reordered join must return 3");

    flick_rc_release(&right->header);
    flick_rc_release(&left->header);
    flick_rc_release(&oa->header);
    flick_rc_release(&cat->header);
    flick_rc_release(&tail->header);
    flick_rc_release(&sl->header);
    flick_rc_release(&b2->header);
    flick_rc_release(&lst->header);
    flick_rc_release(&bad->header);
    flick_rc_release(&decoded->header);
    flick_rc_release(&b->header);
    flick_rc_release(&s->header);
    CHECK(flick_alloc_stats().live_allocations == 0u, "bytes/array test must leak zero objects");
    return 0;
}

int main(void) {
    if (test_bytes_and_arrays() != 0) {
        return 1;
    }
    puts("collections_consumer: PASS");
    return 0;
}
