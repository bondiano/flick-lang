//! What the heap does around native code, which is played here by [`make`].

use std::iter;

use super::super::layout::{OBJ_FLAG_ORDINARY_TAG, OBJ_TAGGED, pack_word0, word0_refcount};
use super::super::{TAG_OK, TAG_SOME};
use super::*;

/// The size of a constructor with a field.
const CAP: usize = 3;

/// Takes a block of [`CAP`] words as native code does, and makes `Some child` in
/// it or leaves it free.
fn make(heap: &mut FlatHeap, child: Option<FlatVal>) -> FlatVal {
    let at = heap.native.state;
    let log = heap.words[at + state::LOG_NEXT];
    let first = at + state::HEAP_FREE + list_of(CAP);
    heap.words[at + state::LEFT] -= address(CAP);
    let free = heap.words[first] as usize;
    let ptr = if free != 0 && log < heap.words[at + state::LOG_END] {
        heap.words[log as usize / 8] = free as u64;
        heap.words[at + state::LOG_NEXT] += 8;
        heap.words[first] = u64::from(word1_aux_id(heap.words[free + 1]));
        free
    } else {
        let tail = heap.words[at + state::TAIL];
        assert!(tail + address(CAP) <= heap.words[at + state::LIMIT]);
        heap.words[at + state::TAIL] += address(CAP);
        tail as usize / 8
    };
    let words = child.map_or([0, pack_word1(0, 3, 0), 0], |child| {
        let word0 = pack_word0(OBJ_TAGGED, OBJ_FLAG_ORDINARY_TAG, 1, 1);
        [word0, pack_word1(TAG_SOME.raw(), 3, 1), child.raw()]
    });
    // the words past the end are not the heap's yet
    let len = heap.words.len();
    heap.words.extend_committed(len.max(ptr + CAP));
    heap.words[ptr..ptr + CAP].copy_from_slice(&words);
    heap.words.resize(len, 0);
    FlatVal::ptr(ptr as u32, NEW_OBJECT_GEN)
}

/// A heap with an object and `free` free blocks of [`CAP`] words.
fn heap_with(free: i32) -> (FlatHeap, FlatVal) {
    let mut heap = FlatHeap::new();
    assert!(heap.pin_words());
    let kept = heap.construct_tagged(TAG_OK, 1, &[FlatVal::from_int(7)]);
    let blocks: Vec<_> = (0..free)
        .map(|n| heap.construct_tagged(TAG_OK, 1, &[FlatVal::from_int(n)]))
        .collect();
    heap.drop_values(blocks).expect("drop");
    (heap, kept)
}

fn free_blocks(heap: &FlatHeap) -> Vec<u32> {
    let first = heap.free[CAP - HEADER_WORDS];
    iter::successors(Some(first), |&ptr| {
        Some(word1_aux_id(heap.words[ptr as usize + 1]))
    })
    .take_while(|&ptr| ptr != 0)
    .collect()
}

#[test]
fn each_size_of_blocks_has_a_list() {
    let sizes: Vec<_> = (2..=LISTED_WORDS.1 + 1)
        .map(|words| usize::from(FlatHeap::rounded_words(words)))
        .filter(|&words| words <= LISTED_WORDS.1)
        .collect();
    let mut lists: Vec<_> = sizes.iter().map(|&words| list_of(words)).collect();
    lists.dedup();
    assert!(lists.is_sorted_by(|one, next| one < next));
    assert!(lists.iter().all(|&list| list < LISTS));
    assert_eq!(lists, LIST_OF_CLASS);
}

#[test]
fn abandoned_objects_leave_the_heap_as_it_was() {
    let (mut heap, kept) = heap_with(3);
    heap.begin_new_objects().expect("a pinned heap");
    heap.abandon_new_objects();
    let (free, words, stats) = (free_blocks(&heap), heap.words.len(), heap.stats());
    assert_eq!(free.len(), 3);

    for blocks in [2, 5] {
        heap.begin_new_objects().expect("a pinned heap");
        let mut last = kept;
        for _ in 0..blocks {
            last = make(&mut heap, Some(last));
        }
        heap.abandon_new_objects();
        assert_eq!(free_blocks(&heap), free);
        assert_eq!((heap.words.len(), heap.stats()), (words, stats));
        for &ptr in &free {
            assert_eq!(word0_kind(heap.words[ptr as usize]), OBJ_FREE);
        }
    }
    heap.drop_val(kept).expect("drop");
    heap.finish().expect("no leaks");
}

#[test]
fn adopted_objects_are_ordinary_ones() {
    let (mut heap, kept) = heap_with(2);
    heap.begin_new_objects().expect("a pinned heap");
    let start = heap.words.len();
    // two blocks of the heap, then three at its end, of which the last is free
    let inner = make(&mut heap, Some(kept));
    make(&mut heap, None);
    let middle = make(&mut heap, Some(inner));
    let outer = make(&mut heap, Some(middle));
    make(&mut heap, None);
    let mut roots = [outer, kept, FlatVal::from_int(3)];
    heap.adopt_new_objects(&mut roots, &mut Vec::new())
        .expect("roots");

    assert_eq!(roots[1..], [kept, FlatVal::from_int(3)]);
    assert!(!roots[0].is_new_object());
    assert_eq!(heap.words.len(), start + 2 * CAP);
    assert_eq!(free_blocks(&heap).len(), 1);
    assert_eq!(heap.stats().live_objects, 4);
    let mut value = roots[0];
    for _ in 0..3 {
        let ptr = heap.check_ptr(value).expect("a pointer of the heap");
        assert_eq!(word0_refcount(heap.word0(ptr)), 1);
        value = heap.slot(ptr, 0);
    }
    assert_eq!(value, kept);
    // the caller, the root and the innermost object
    let ptr = heap.check_ptr(kept).expect("a pointer of the heap");
    assert_eq!(word0_refcount(heap.word0(ptr)), 3);

    let [outer, again, _] = roots;
    heap.drop_values(vec![outer, again, kept]).expect("drop");
    heap.finish().expect("no leaks");
}

#[test]
fn new_objects_stay_under_a_limit_on_bytes() {
    let (mut heap, kept) = heap_with(2);
    heap.set_byte_limit(Some(heap.live_bytes() + 2 * CAP * 8));
    heap.begin_new_objects().expect("a pinned heap");
    let one = make(&mut heap, Some(kept));
    let two = make(&mut heap, Some(one));
    assert_eq!(heap.words[heap.native.state + state::LEFT], 0);
    let mut roots = [two];
    heap.adopt_new_objects(&mut roots, &mut Vec::new())
        .expect("roots");
    assert!(!heap.byte_limit_hit());
    assert_eq!(heap.live_bytes(), heap.byte_limit().expect("set above"));
    heap.drop_values(vec![roots[0], kept]).expect("drop");
    heap.finish().expect("no leaks");
}
