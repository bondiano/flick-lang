//! What the heap does about cells around native code, which [`write`] plays.

use super::super::layout::{OBJ_CELL, OBJ_VAR_CELL};
use super::*;

/// Writes `value` to `cell` as native code does.
fn write(heap: &mut FlatHeap, cell: FlatVal, value: FlatVal) {
    let ptr = cell.ptr_word_idx().expect("a cell") as usize;
    if heap.words[ptr + CELL_NEXT] == 0 {
        let last = heap.native.state + state::WRITTEN;
        heap.words[ptr + CELL_BEFORE] = heap.words[ptr + HEADER_WORDS];
        heap.words[ptr + CELL_NEXT] = heap.words[last];
        heap.words[last] = ptr as u64 * 8;
    }
    heap.words[ptr + HEADER_WORDS] = value.raw();
}

/// A heap with a value, the cell of a `Ref` with it and that of a variable with
/// the first cell.
fn heap_with_cells() -> (FlatHeap, [FlatVal; 3]) {
    let mut heap = FlatHeap::new();
    assert!(heap.pin_words());
    let text = heap.alloc_string("kept".to_owned());
    let inner = heap.alloc_slot_cell(OBJ_CELL, 1, text);
    let outer = heap.alloc_slot_cell(OBJ_VAR_CELL, 1, inner);
    (heap, [text, inner, outer])
}

fn contents(heap: &FlatHeap, cell: FlatVal) -> FlatVal {
    heap.slot(cell.ptr_word_idx().expect("a cell"), 0)
}

#[test]
fn a_bailout_restores_what_cells_held() {
    let (mut heap, [text, inner, outer]) = heap_with_cells();
    let before = heap.stats();
    for _ in 0..2 {
        heap.begin_new_objects().expect("a pinned heap");
        write(&mut heap, inner, FlatVal::from_int(1));
        write(&mut heap, outer, FlatVal::from_int(2));
        write(&mut heap, inner, TAKEN);
        assert!(heap.has_taken_cell());
        heap.abandon_new_objects();
        assert_eq!(contents(&heap, inner), text);
        assert_eq!(contents(&heap, outer), inner);
        assert_eq!(heap.stats(), before);
    }
    heap.drop_val(outer).expect("drop");
    heap.finish().expect("no leaks");
}

#[test]
fn a_result_keeps_what_was_written() {
    let (mut heap, [text, inner, outer]) = heap_with_cells();
    heap.begin_new_objects().expect("a pinned heap");
    // the first cell loses its last owner only when the call ends
    write(&mut heap, inner, FlatVal::from_int(1));
    write(&mut heap, outer, text);
    write(&mut heap, inner, text);
    assert!(!heap.has_taken_cell());
    heap.adopt_new_objects(&mut [], &mut Vec::new())
        .expect("no roots");
    assert_eq!(contents(&heap, outer), text);
    assert_eq!(heap.stats().live_objects, 2);

    heap.begin_new_objects().expect("a pinned heap");
    assert_eq!(heap.written_cells().count(), 0);
    write(&mut heap, outer, FlatVal::UNIT);
    heap.adopt_new_objects(&mut [], &mut Vec::new())
        .expect("no roots");
    heap.drop_val(outer).expect("drop");
    heap.finish().expect("no leaks");
}
