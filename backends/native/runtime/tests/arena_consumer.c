/*
 * Independent C99 consumer verifying bounded slab bump-pointer arenas (#2564).
 *
 * Exercises:
 * - Fast bump allocation & FLICK_FLAG_ARENA stamping
 * - Zero RC traffic on FLICK_FLAG_ARENA objects + rc_ops_skipped counter
 * - Mixed RC-child & external-resource LIFO finalization (zero leaked RC allocs)
 * - Per-loop reset keeping live_arena_bytes bounded
 * - Large-spike (> 256 KiB) slab reclamation back to retained cap on reset
 * - Small slice promotion from large arena input (reclaiming large input)
 * - Error/abort teardown at every allocation stage without skipping cleanup
 */
#include "flick_native.h"

#include <stdio.h>
#include <string.h>

#define CHECK(cond, msg)                                                           \
    do {                                                                           \
        if (!(cond)) {                                                             \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, (msg));        \
            return 1;                                                              \
        }                                                                          \
    } while (0)

typedef struct mixed_node {
    flick_header_t header;
    int32_t id;
    flick_header_t *rc_child;
    flick_header_t *arena_child;
    int32_t *order_log;
    uint32_t *order_len;
} mixed_node_t;

static void drop_mixed_node(flick_header_t *hdr) {
    mixed_node_t *node = (mixed_node_t *)hdr;
    if (node->order_log != NULL && node->order_len != NULL && *node->order_len < 32u) {
        node->order_log[*node->order_len] = node->id;
        *node->order_len += 1u;
    }
    if (node->rc_child != NULL) {
        flick_rc_release(node->rc_child);
        node->rc_child = NULL;
    }
    if (node->arena_child != NULL) {
        flick_rc_release(node->arena_child);
        node->arena_child = NULL;
    }
}

static void external_resource_close(void *payload) {
    int32_t *closed_count = (int32_t *)payload;
    if (closed_count != NULL) {
        *closed_count += 1;
    }
}

static int test_bump_alloc_and_zero_rc_traffic(void) {
    flick_rc_pool_drain();
    flick_alloc_stats_reset();
    flick_arena_stats_reset();

    flick_bump_arena_t *arena = flick_bump_arena_create(
        FLICK_BUMP_ARENA_INIT_SLAB_BYTES,
        FLICK_BUMP_ARENA_MAX_RETAINED_BYTES
    );
    CHECK(arena != NULL, "arena create failed");
    CHECK(flick_bump_arena_generation(arena) == 1u, "initial generation must be 1");
    CHECK(flick_bump_arena_live_bytes(arena) == FLICK_BUMP_ARENA_INIT_SLAB_BYTES,
          "initial live bytes must match 8 KiB slab");

    flick_header_t *obj = flick_bump_arena_alloc(arena, 64u, FLICK_TAG_ADT, NULL);
    CHECK(obj != NULL, "arena alloc failed");
    CHECK((obj->flags & FLICK_FLAG_ARENA) != 0u, "FLICK_FLAG_ARENA must be stamped");
    CHECK(obj->rc == 1u, "initial arena header rc must be 1");
    CHECK(obj->arena_gen == 1u, "arena_gen must match arena generation");

    /* Retain, release, and uniqueness checks MUST skip all RC traffic in O(1). */
    (void)flick_rc_retain(obj);
    (void)flick_rc_retain(obj);
    CHECK(obj->rc == 1u, "retain must not mutate rc on FLICK_FLAG_ARENA object");
    CHECK(!flick_rc_is_unique(obj), "arena object must never report unique for DropReuse");
    flick_rc_release(obj);
    flick_rc_release(obj);
    CHECK(obj->rc == 1u, "release must not decrement rc on FLICK_FLAG_ARENA object");

    flick_alloc_stats_t rc = flick_alloc_stats();
    flick_arena_stats_t ar = flick_arena_stats();
    CHECK(rc.allocations == 0u && rc.live_allocations == 0u,
          "arena alloc must incur zero RC heap allocations");
    CHECK(ar.arena_allocs == 1u && ar.arena_bytes >= 64u, "arena alloc stats mismatch");
    CHECK(ar.rc_ops_skipped >= 5u, "retain/release/is_unique on arena obj must record skips");

    flick_bump_arena_destroy(arena);
    ar = flick_arena_stats();
    CHECK(ar.live_arena_bytes == 0u, "destroy must free all arena bytes");
    CHECK(ar.arenas_created == 1u && ar.arenas_destroyed == 1u, "create/destroy balance");
    return 0;
}

static int test_mixed_rc_children_lifo_and_external_cleanup(void) {
    flick_alloc_stats_reset();
    flick_arena_stats_reset();

    flick_bump_arena_t *arena = flick_bump_arena_create(4096u, 65536u);
    CHECK(arena != NULL, "arena create failed");

    int32_t order[32];
    uint32_t order_len = 0u;
    int32_t ext_closed = 0;

    flick_utf16_t *rc_s1 = flick_utf16_from_ascii("ordinary-rc-child-1", 19u);
    flick_foreign_box_t *ext_box = flick_foreign_new(&ext_closed, external_resource_close);
    flick_utf16_t *arena_s = flick_bump_arena_utf16_from_ascii(arena, "arena-child", 11u);
    CHECK(rc_s1 != NULL && ext_box != NULL && arena_s != NULL, "setup alloc failed");

    mixed_node_t *n1 = (mixed_node_t *)flick_bump_arena_alloc(
        arena,
        (uint32_t)sizeof(mixed_node_t),
        FLICK_TAG_ADT,
        drop_mixed_node
    );
    n1->id = 10;
    n1->rc_child = &rc_s1->header;
    n1->arena_child = &arena_s->header;
    n1->order_log = order;
    n1->order_len = &order_len;

    mixed_node_t *n2 = (mixed_node_t *)flick_bump_arena_alloc(
        arena,
        (uint32_t)sizeof(mixed_node_t),
        FLICK_TAG_ADT,
        drop_mixed_node
    );
    n2->id = 20;
    n2->rc_child = &ext_box->header;
    n2->arena_child = &n1->header;
    n2->order_log = order;
    n2->order_len = &order_len;

    /* Mixed pointer array inside arena holding an ordinary RC string. */
    flick_array_t *arr = flick_bump_arena_array_new(
        arena,
        2u,
        2u,
        (uint32_t)sizeof(flick_header_t *),
        (uint32_t)FLICK_ELEM_PTR,
        FLICK_TAG_LIST
    );
    flick_utf16_t *rc_s2 = flick_utf16_from_ascii("elem-rc", 7u);
    flick_array_store_ptr(arr, 0u, &rc_s2->header);
    flick_array_store_ptr(arr, 1u, &arena_s->header);

    CHECK(flick_alloc_stats().live_allocations == 3u, "3 RC children should be live before reset");
    CHECK(ext_closed == 0, "external resource must remain open before reset");

    /* Reset runs finalizers in strict LIFO order (arr -> n2 -> n1). */
    flick_bump_arena_reset(arena);
    CHECK(order_len == 2u && order[0] == 20 && order[1] == 10,
          "mixed-child finalizers must run in deterministic LIFO order");
    CHECK(ext_closed == 1, "external resource finalizer must run exactly once on reset");
    CHECK(flick_alloc_stats().live_allocations == 0u,
          "reset must release every ordinary RC child with zero leaks");
    CHECK(flick_bump_arena_generation(arena) == 2u, "reset must advance generation");

    /* Second cycle destroyed directly via destroy() must also finalize cleanly. */
    order_len = 0u;
    flick_foreign_box_t *ext_box2 = flick_foreign_new(&ext_closed, external_resource_close);
    mixed_node_t *n3 = (mixed_node_t *)flick_bump_arena_alloc(
        arena,
        (uint32_t)sizeof(mixed_node_t),
        FLICK_TAG_ADT,
        drop_mixed_node
    );
    n3->id = 30;
    n3->rc_child = &ext_box2->header;
    n3->arena_child = NULL;
    n3->order_log = order;
    n3->order_len = &order_len;

    flick_bump_arena_destroy(arena);
    CHECK(order_len == 1u && order[0] == 30, "destroy must run pending finalizers");
    CHECK(ext_closed == 2, "second external resource must close on destroy");
    CHECK(flick_alloc_stats().live_allocations == 0u, "zero leaked RC allocations after destroy");
    CHECK(flick_arena_stats().live_arena_bytes == 0u, "zero live arena bytes after destroy");
    return 0;
}

static int test_loop_reset_and_spike_recovery(void) {
    flick_alloc_stats_reset();
    flick_arena_stats_reset();

    const uint32_t init_cap = 8192u;
    const uint32_t max_retained = 65536u;
    flick_bump_arena_t *arena = flick_bump_arena_create(init_cap, max_retained);
    CHECK(arena != NULL, "arena create failed");

    /* 1,000 normal request iterations: steady 8 KiB retained slab, zero spike frees. */
    for (uint32_t iter = 0u; iter < 1000u; ++iter) {
        flick_utf16_t *a = flick_bump_arena_utf16_from_ascii(arena, "GET /items/", 11u);
        flick_utf16_t *b = flick_bump_arena_utf16_from_i64(arena, (int64_t)iter);
        flick_utf16_t *full = flick_bump_arena_utf16_concat(arena, a, b);
        CHECK(full != NULL && flick_utf16_len(full) >= 12u, "loop concat failed");
        for (uint32_t k = 0u; k < 8u; ++k) {
            flick_header_t *node = flick_bump_arena_alloc(arena, 48u, FLICK_TAG_ADT, NULL);
            CHECK(node != NULL, "loop node alloc failed");
        }
        flick_bump_arena_reset(arena);
    }
    CHECK(flick_bump_arena_live_bytes(arena) == init_cap,
          "steady small iterations must remain on initial 8 KiB slab");
    CHECK(flick_arena_stats().arena_resets == 1000u, "expected 1000 resets");

    /* Inject a 512 KiB spike (8x above 64 KiB max_retained cap) + many small allocs. */
    uint8_t sample[64];
    memset(sample, 0x5A, sizeof(sample));
    flick_bytes_t *spike = flick_bump_arena_bytes_new(arena, NULL, 524288u);
    CHECK(spike != NULL && flick_bytes_len(spike) == 524288u, "spike alloc failed");
    for (uint32_t k = 0u; k < 2000u; ++k) {
        flick_header_t *extra = flick_bump_arena_alloc(arena, 128u, FLICK_TAG_ADT, NULL);
        CHECK(extra != NULL, "post-spike small alloc failed");
    }
    CHECK(flick_bump_arena_live_bytes(arena) > max_retained,
          "live bytes during spike must exceed retained cap");

    /* Reset MUST immediately free spike and overflow slabs back down to <= max_retained. */
    flick_bump_arena_reset(arena);
    CHECK(flick_bump_arena_live_bytes(arena) <= max_retained,
          "live_arena_bytes must drop back <= max_retained immediately after spike reset");
    CHECK(flick_arena_stats().spike_slabs_freed >= 2u,
          "spike and overflow slabs must be counted as freed");

    /* Sustained normal requests after spike stay bounded <= max_retained. */
    for (uint32_t iter = 0u; iter < 100u; ++iter) {
        flick_bytes_t *small = flick_bump_arena_bytes_new(arena, sample, 64u);
        CHECK(small != NULL && flick_bytes_at(small, 0u) == 0x5A, "post-spike req failed");
        flick_bump_arena_reset(arena);
    }
    CHECK(flick_bump_arena_live_bytes(arena) <= max_retained,
          "sustained post-spike live bytes must stay <= retained cap");

    flick_bump_arena_destroy(arena);
    CHECK(flick_arena_stats().live_arena_bytes == 0u, "zero live arena bytes after destroy");
    CHECK(flick_alloc_stats().live_allocations == 0u, "zero RC leaks");
    return 0;
}

static int test_small_slice_promotion_and_stage_errors(void) {
    flick_alloc_stats_reset();
    flick_arena_stats_reset();

    /* 1. Large 64 KiB arena input -> promote tiny 6-char slice to RC -> destroy arena! */
    flick_bump_arena_t *arena = flick_bump_arena_create(8192u, 32768u);
    CHECK(arena != NULL, "arena create failed");

    const uint32_t big_len = 65536u;
    flick_utf16_t *big_str = flick_bump_arena_utf16_from_units(arena, NULL, big_len);
    CHECK(big_str != NULL, "big arena string failed");
    for (uint32_t i = 0u; i < big_len; ++i) {
        big_str->units[i] = (uint16_t)'x';
    }
    const char *needle = "TOKEN!";
    for (uint32_t i = 0u; i < 6u; ++i) {
        big_str->units[12345u + i] = (uint16_t)needle[i];
    }
    /* Take small arena slice and explicitly promote to RC, plus direct RC slice. */
    flick_utf16_t *arena_sub = flick_bump_arena_utf16_slice_i32(arena, big_str, 12345, 12351);
    flick_utf16_t *promoted = flick_utf16_promote_rc(arena_sub);
    flick_utf16_t *direct_rc = flick_utf16_slice_i32(big_str, 12345, 12351);
    flick_bump_arena_destroy(arena);

    CHECK(flick_arena_stats().live_arena_bytes == 0u,
          "large 64 KiB arena input must be reclaimed immediately on destroy");
    CHECK(flick_utf16_len(promoted) == 6u && flick_utf16_eq(promoted, direct_rc),
          "promoted small slice must match direct RC slice after arena destruction");
    CHECK(flick_alloc_stats().live_bytes < 256u,
          "surviving live RC bytes must hold only tiny promoted slices, not 64 KiB input");
    flick_rc_release(&promoted->header);
    flick_rc_release(&direct_rc->header);
    CHECK(flick_alloc_stats().live_allocations == 0u, "promoted slices must release cleanly");

    /* 2. Error/abort cleanup at every allocation stage (0..3). */
    int32_t cleaned = 0;
    for (uint32_t stage = 0u; stage < 4u; ++stage) {
        flick_bump_arena_t *a = flick_bump_arena_create(4096u, 16384u);
        CHECK(a != NULL, "stage arena create failed");
        if (stage >= 1u) {
            flick_foreign_box_t *fb = flick_foreign_new(&cleaned, external_resource_close);
            mixed_node_t *m = (mixed_node_t *)flick_bump_arena_alloc(
                a, (uint32_t)sizeof(mixed_node_t), FLICK_TAG_ADT, drop_mixed_node
            );
            m->id = (int32_t)stage;
            m->rc_child = &fb->header;
            m->arena_child = NULL;
            m->order_log = NULL;
            m->order_len = NULL;
        }
        if (stage >= 2u) {
            /* Overflow initial slab into second retained slab. */
            (void)flick_bump_arena_alloc(a, 5000u, FLICK_TAG_BYTES, NULL);
        }
        if (stage >= 3u) {
            /* Trigger oversized spike slab before aborting. */
            (void)flick_bump_arena_bytes_new(a, NULL, 40000u);
        }
        flick_bump_arena_destroy(a);
        CHECK(flick_alloc_stats().live_allocations == 0u,
              "abort stage must leave zero live RC objects");
        CHECK(flick_arena_stats().live_arena_bytes == 0u,
              "abort stage must leave zero live arena bytes");
    }
    CHECK(cleaned == 3, "external cleanup must run on every abort stage holding a resource");
    return 0;
}

int main(void) {
    if (test_bump_alloc_and_zero_rc_traffic() != 0) {
        return 1;
    }
    if (test_mixed_rc_children_lifo_and_external_cleanup() != 0) {
        return 2;
    }
    if (test_loop_reset_and_spike_recovery() != 0) {
        return 3;
    }
    if (test_small_slice_promotion_and_stage_errors() != 0) {
        return 4;
    }
    printf("arena_consumer: all #2564 bounded bump-arena checks PASS\n");
    return 0;
}
