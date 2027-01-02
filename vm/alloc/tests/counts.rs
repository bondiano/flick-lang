//! One test, because the counts are those of the process.

use std::hint::black_box;

use flick_vm_alloc::{Counting, Taken, loaded, note_loaded, start_counting, taken};

#[global_allocator]
static COUNTING: Counting = Counting;

const BLOCK: usize = 1 << 20;

#[test]
fn a_block_counts_from_the_start_until_it_is_freed() {
    let before: Vec<u8> = black_box(vec![1; BLOCK]);
    assert_eq!(
        (taken(), loaded()),
        (None, None),
        "nothing asked for a count"
    );

    start_counting();
    let image: Vec<u8> = black_box(vec![2; 4 * BLOCK]);
    drop(black_box(vec![0_u8; 2 * BLOCK]));
    note_loaded();
    let ready = loaded().expect("counting");
    near(ready, 4, 6);

    drop(before);
    let mut grown: Vec<u8> = black_box(Vec::with_capacity(BLOCK));
    grown.reserve_exact(3 * BLOCK);
    // one less than there is: the block from before the start is gone too
    near(taken().expect("counting"), 6, 6);
    drop((image, black_box(grown)));
    near(taken().expect("counting"), 0, 6);
    assert_eq!(loaded(), Some(ready));
}

/// Whole blocks; the rest is the test runner's.
fn near(taken: Taken, now: usize, most: usize) {
    let blocks = |bytes: usize| (bytes + BLOCK / 2) / BLOCK;
    assert_eq!(
        (blocks(taken.now), blocks(taken.most)),
        (now, most),
        "{taken:?}"
    );
}
