use super::super::native_objects::state;
use super::*;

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
    let (one, is_ascii) = heap.new_text("one".to_owned()).expect("room");
    assert!(is_ascii);
    let (two, is_ascii) = heap.new_text("д".to_owned()).expect("room");
    assert!(!is_ascii);
    assert_eq!(heap.extend_text(one, two), Some((one, false)));
    assert_eq!(heap.text(one), Some("oneд"));
    heap.free_text(two);
    // the place of a text that is gone is taken again
    assert_eq!(heap.new_text("three".to_owned()), Some((two, true)));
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
    heap.adopt_new_objects(&mut []).expect("no roots");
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
    assert_eq!(heap.extend_text(long, more), Some((long, true)));
    assert_eq!((left(&heap), heap.extend_text(long, more)), (0, None));
    heap.abandon_new_objects();
    heap.finish().expect("no leaks");
}
