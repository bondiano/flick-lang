use super::super::layout::{OBJ_BIGINT, pack_word0, pack_word1};
use super::super::native_objects::{NEW_OBJECT_GEN, state};
use super::*;
use crate::flat::FlatVal;

fn left(heap: &FlatHeap) -> u64 {
    heap.words[heap.native.state + state::LEFT]
}

fn heap() -> FlatHeap {
    let mut heap = FlatHeap::new();
    assert!(heap.pin_words());
    heap
}

#[test]
fn abandoned_texts_leave_the_heap_as_it_was() {
    let mut heap = heap();
    let kept = heap.alloc_string("kept".to_owned());
    heap.begin_new_objects().expect("a pinned heap");
    let (stats, before) = (heap.flat_stats, left(&heap));
    let (one, kind) = heap.new_text("one".to_owned()).expect("room");
    assert_eq!(kind, TextKind::Ascii);
    let (two, kind) = heap.new_text("д".to_owned()).expect("room");
    assert_eq!(kind, TextKind::Utf8);
    assert_eq!(heap.extend_text(one, two), Some((one, TextKind::Utf8)));
    assert_eq!(heap.text(one), Some("oneд"));
    heap.free_text(two);
    // the place of a text that is gone is taken again
    assert_eq!(
        heap.new_text("three".to_owned()),
        Some((two, TextKind::Ascii))
    );
    for idx in [one, two] {
        heap.free_text(idx);
    }
    assert_eq!(left(&heap), before);

    heap.new_text("four".to_owned()).expect("room");
    heap.abandon_new_objects();
    assert_eq!(heap.flat_stats, stats);
    assert_eq!((heap.text(one), heap.text(two)), (None, None));
    let again = heap.alloc_string("again".to_owned());
    heap.drop_values(vec![kept, again]).expect("drop");
    heap.finish().expect("no leaks");
}

#[test]
fn only_texts_that_stay_are_counted() {
    let mut heap = heap();
    heap.begin_new_objects().expect("a pinned heap");
    let (one, _) = heap.new_text("one".to_owned()).expect("room");
    heap.free_text(one);
    heap.adopt_new_objects(&mut [], &mut Vec::new())
        .expect("no roots");
    assert_eq!(heap.flat_stats.cold_objects_allocated, 0);
    let kept = heap.alloc_string("kept".to_owned());
    assert_eq!(heap.text(one), Some("kept"));
    heap.drop_val(kept).expect("drop");
    heap.finish().expect("no leaks");
}

#[test]
fn texts_stay_under_a_limit_on_bytes() {
    let mut heap = heap();
    // each text takes 24 bytes more
    heap.set_byte_limit(Some(heap.live_bytes() + 48 + 800));
    heap.begin_new_objects().expect("a pinned heap");
    assert_eq!(heap.new_text("x".repeat(1001)), None);
    let (long, _) = heap.new_text("x".repeat(400)).expect("room");
    let (more, _) = heap.new_text("y".repeat(200)).expect("room");
    assert_eq!(heap.extend_text(long, more), Some((long, TextKind::Ascii)));
    assert_eq!((left(&heap), heap.extend_text(long, more)), (0, None));
    heap.abandon_new_objects();
    heap.finish().expect("no leaks");
}

#[test]
fn halves_of_a_pair_become_a_text_together() {
    let mut heap = heap();
    heap.begin_new_objects().expect("a pinned heap");
    let before = left(&heap);
    let (high, kind) = heap.new_units(vec![0xD83D]).expect("room");
    assert_eq!((kind, heap.text(high)), (TextKind::Utf16, None));
    let (low, _) = heap.new_units(vec![0xDE00]).expect("room");
    let joined = heap.join_texts(high, low).expect("room");
    assert_eq!(joined.1, TextKind::Utf8);
    assert_eq!(heap.join_texts(low, high).expect("room").1, TextKind::Utf16);
    assert_eq!(heap.extend_text(high, low), Some((high, TextKind::Utf8)));
    assert_eq!(heap.text(high), heap.text(joined.0));
    assert_eq!(heap.text_len(high), Some(2));

    for idx in 0..4 {
        heap.free_text(high + idx);
    }
    assert_eq!(left(&heap), before);
    heap.abandon_new_objects();
    heap.finish().expect("no leaks");
}

#[test]
fn the_digits_of_new_numbers_take_bytes() {
    let mut heap = heap();
    let before = (heap.live_bytes(), heap.flat_stats.string_allocations);
    heap.begin_new_objects().expect("a pinned heap");
    let (idx, _) = heap.new_digits("9".repeat(100)).expect("room");
    let tail = heap.native.state + state::TAIL;
    let new = u32::try_from(heap.words[tail] / 8).expect("a word of the heap");
    let ptr = new as usize;
    heap.words[tail] += 16;
    let len = heap.words.len();
    heap.words.extend_committed(len.max(ptr + 2));
    heap.words[ptr] = pack_word0(OBJ_BIGINT, 0, 0, 1);
    heap.words[ptr + 1] = pack_word1(idx, 2, 0);
    heap.words.resize(len, 0);
    let mut roots = [FlatVal::ptr(new, NEW_OBJECT_GEN)];
    heap.adopt_new_objects(&mut roots, &mut Vec::new())
        .expect("one root");
    assert!(heap.live_bytes() > before.0 + 124);
    heap.drop_values(roots.to_vec()).expect("drop");
    assert_eq!(
        (heap.live_bytes(), heap.flat_stats.string_allocations),
        before
    );
    heap.finish().expect("no leaks");
}
