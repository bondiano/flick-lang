use std::ops::Range;

use super::flat_item_edits::ListOut;
use super::heap::FlatHeap;
use super::interners::{
    ShapeId, TAG_LIST, TAG_SOME, TagId, intern_field, intern_shape, intern_tag,
};
use super::layout::{OBJ_FLAT_LIST, OBJ_LIST, OBJ_RECORD, word0_kind};
use super::val::FlatVal;

fn int(value: i32) -> FlatVal {
    FlatVal::from_int(value)
}

fn shape() -> ShapeId {
    intern_shape(&[intern_field("name"), intern_field("size")])
}

fn row(heap: &mut FlatHeap, size: i32) -> FlatVal {
    let name = heap.alloc_string(format!("row {size}"));
    heap.alloc_record_shaped(shape(), &[name, int(size)])
}

fn rows(heap: &mut FlatHeap, sizes: Range<i32>) -> FlatVal {
    let items: Vec<_> = sizes.map(|size| row(heap, size)).collect();
    heap.alloc_list(&items)
}

fn kind(heap: &FlatHeap, value: FlatVal) -> u8 {
    word0_kind(heap.word0(value.ptr_word_idx().expect("an object")))
}

/// The sizes of the rows `list` shows, read through objects of their own.
fn sizes(heap: &mut FlatHeap, list: FlatVal) -> Vec<i32> {
    let items = heap.items(list).expect("a list");
    let read = |item: &FlatVal| {
        assert_eq!(kind(heap, *item), OBJ_RECORD);
        let ptr = item.ptr_word_idx().expect("a record");
        let size = heap.slot(ptr, 1).as_int().expect("a size");
        let name = heap.string_slice(heap.slot(ptr, 0)).expect("a name");
        assert_eq!(name, format!("row {size}"));
        size
    };
    let sizes = items.iter().map(read).collect();
    heap.drop_values(items).expect("drop");
    sizes
}

fn finish(mut heap: FlatHeap, values: &[FlatVal]) {
    heap.drop_values(values.to_vec()).expect("drop");
    assert_eq!(heap.live_bytes(), 0);
    heap.finish().expect("no leaks");
}

#[test]
fn a_list_of_records_is_one_object() {
    let mut heap = FlatHeap::new();
    let list = rows(&mut heap, 0..100);
    assert_eq!(kind(&heap, list), OBJ_FLAT_LIST);
    // the list and a string for each row
    assert_eq!(heap.stats.live_objects, 101);
    assert_eq!(sizes(&mut heap, list), (0..100).collect::<Vec<_>>());
    finish(heap, &[list]);
}

#[test]
fn the_first_item_picks_the_layout() {
    let mut heap = FlatHeap::new();
    let only = intern_tag("Layout.Line.Line");
    heap.set_sole_tags(Some([only].into()));
    let mut kind_of = |tag: TagId, fields: usize, mixed: bool| {
        let fields = vec![int(1); fields];
        let first = heap.construct_tagged(tag, fields.len(), &fields);
        let second = if mixed {
            int(2)
        } else {
            heap.construct_tagged(tag, fields.len(), &fields)
        };
        let list = heap.alloc_list(&[first, second]);
        let kind = kind(&heap, list);
        heap.drop_val(list).expect("drop");
        kind
    };
    assert_eq!(kind_of(only, 2, false), OBJ_FLAT_LIST);
    assert_eq!(kind_of(only, 8, false), OBJ_FLAT_LIST);
    assert_eq!(kind_of(only, 9, false), OBJ_LIST);
    assert_eq!(kind_of(only, 2, true), OBJ_LIST);
    // another constructor could follow in this type
    assert_eq!(kind_of(TAG_SOME, 1, false), OBJ_LIST);
    assert_eq!(kind_of(TAG_LIST, 2, false), OBJ_LIST);
    finish(heap, &[]);
}

#[test]
fn records_with_a_ref_stay_objects() {
    let mut heap = FlatHeap::new();
    let mut counter = |heap: &mut FlatHeap| {
        let (_, count) = heap.alloc_cell(0, int(1));
        heap.alloc_record_shaped(shape(), &[int(2), count])
    };
    let items = [counter(&mut heap), counter(&mut heap)];
    let list = heap.alloc_list(&items);
    assert_eq!(kind(&heap, list), OBJ_LIST);
    finish(heap, &[list]);
}

#[test]
fn items_something_else_has_are_copied() {
    let mut heap = FlatHeap::new();
    let kept = row(&mut heap, 7);
    let copy = heap.dup(kept).expect("dup");
    let list = heap.alloc_list(&[copy]);
    assert_eq!(sizes(&mut heap, list), [7]);
    heap.drop_val(list).expect("drop");
    let name = heap.slot(kept.ptr_word_idx().expect("a record"), 0);
    assert_eq!(heap.string_slice(name), Ok("row 7"));
    finish(heap, &[kept]);
}

#[test]
fn appending_keeps_the_layout_while_the_items_fit() {
    let mut heap = FlatHeap::new();
    let mut list = rows(&mut heap, 0..1);
    let mut allocated = 0;
    for size in 1..500 {
        let tail = rows(&mut heap, size..size + 1);
        let before = heap.stats.allocations;
        list = heap.list_concat_owned(list, tail).expect("append");
        allocated += heap.stats.allocations - before;
    }
    assert_eq!(kind(&heap, list), OBJ_FLAT_LIST);
    assert_eq!(allocated, 0);
    assert_eq!(sizes(&mut heap, list), (0..500).collect::<Vec<_>>());

    // both lists stay as they are when something else has them
    let kept = [list, list].map(|it| heap.dup(it).expect("dup"));
    let twice = heap.list_concat_owned(kept[0], kept[1]).expect("append");
    assert_eq!(kind(&heap, twice), OBJ_FLAT_LIST);
    let both: Vec<_> = (0..500).chain(0..500).collect();
    assert_eq!(sizes(&mut heap, twice), both);
    assert_eq!(sizes(&mut heap, list), both[..500]);

    // the start of a list goes on in its place
    let start = heap.alloc_list_slice(list, 0, 3);
    let tail = rows(&mut heap, 9..11);
    let joined = heap.list_concat_owned(start, tail).expect("append");
    assert_eq!(joined.ptr_word_idx(), list.ptr_word_idx());
    assert_eq!(sizes(&mut heap, joined), [0, 1, 2, 9, 10]);
    finish(heap, &[twice, joined]);
}

#[test]
fn another_shape_turns_the_list_back() {
    let mut heap = FlatHeap::new();
    let list = rows(&mut heap, 0..5);
    let slice_of = heap.dup(list).expect("dup");
    let slice = heap.alloc_list_slice(slice_of, 1, 3);
    let some = heap.construct_tagged(TAG_SOME, 1, &[int(1)]);
    let tail = heap.alloc_list(&[some]);
    let copy = heap.dup(list).expect("dup");
    let mixed = heap.list_concat_owned(copy, tail).expect("append");
    // the slice sees the same items in the same places
    assert_eq!(kind(&heap, list), OBJ_LIST);
    assert_eq!(sizes(&mut heap, slice), [1, 2, 3]);
    assert_eq!(sizes(&mut heap, list), [0, 1, 2, 3, 4]);
    let (_, _, len) = heap.list_view(mixed).expect("a list");
    assert_eq!(len, 6);
    finish(heap, &[list, slice, mixed]);
}

#[test]
fn changing_every_item_makes_one_object() {
    let mut heap = FlatHeap::new();
    let list = rows(&mut heap, 0..1000);
    let before = heap.stats.allocations;
    let mut spare = FlatVal::UNIT;
    for at in 0..1000 {
        let item = heap.take_item(list, at, &mut spare).expect("an item");
        let ptr = item.ptr_word_idx().expect("a record");
        let size = heap.slot(ptr, 1).as_int().expect("a size");
        heap.set_slot(ptr, 1, int(size));
        heap.put_item(list, at, item, &mut spare).expect("put");
    }
    assert_eq!(heap.stats.allocations - before, 1);
    let read = heap.stats.allocations;
    for at in 0..1000 {
        let ptr = list.ptr_word_idx().expect("a list");
        let item = heap.lend_item(ptr, at, &mut spare).expect("an item");
        heap.drop_val(item).expect("drop");
    }
    assert_eq!(heap.stats.allocations, read);
    heap.drop_val(spare).expect("drop");
    assert_eq!(sizes(&mut heap, list), (0..1000).collect::<Vec<_>>());
    finish(heap, &[list]);
}

#[test]
fn an_item_that_was_kept_does_not_change_with_the_next() {
    let mut heap = FlatHeap::new();
    let list = rows(&mut heap, 0..4);
    let ptr = list.ptr_word_idx().expect("a list");
    let mut spare = FlatVal::UNIT;
    let kept: Vec<_> = (0..4)
        .map(|at| heap.lend_item(ptr, at, &mut spare).expect("an item"))
        .collect();
    heap.drop_val(spare).expect("drop");
    let list_of_kept = heap.alloc_list(&kept);
    assert_eq!(sizes(&mut heap, list_of_kept), [0, 1, 2, 3]);
    finish(heap, &[list, list_of_kept]);
}

#[test]
fn a_list_in_the_making_takes_items_of_any_shape() {
    let mut heap = FlatHeap::new();
    let source = rows(&mut heap, 0..40);
    let from = source.ptr_word_idx().expect("a list");
    let mut out = ListOut::new(0);
    for at in (0..40).step_by(2) {
        out.push_from(&mut heap, from, at).expect("push");
    }
    let odd = row(&mut heap, 99);
    out.push(&mut heap, odd).expect("push");
    let some = heap.construct_tagged(TAG_SOME, 1, &[int(1)]);
    let mut mixed = ListOut::new(3);
    for at in 0..2 {
        mixed.push_from(&mut heap, from, at).expect("push");
    }
    mixed.push(&mut heap, some).expect("push");
    mixed.push_from(&mut heap, from, 2).expect("push");
    let even = out.finish(&mut heap).expect("a list");
    assert_eq!(kind(&heap, even), OBJ_FLAT_LIST);
    let expected: Vec<_> = (0..40).step_by(2).chain([99]).collect();
    assert_eq!(sizes(&mut heap, even), expected);
    let mixed = mixed.finish(&mut heap).expect("a list");
    assert_eq!(kind(&heap, mixed), OBJ_LIST);
    assert_eq!(heap.list_view(mixed).expect("a list").2, 4);
    finish(heap, &[source, even, mixed]);
}

#[test]
fn layouts_and_field_orders_do_not_matter_for_equality() {
    let mut heap = FlatHeap::new();
    let flat = rows(&mut heap, 0..3);
    let same = rows(&mut heap, 0..3);
    let other = rows(&mut heap, 1..4);
    let boxed = heap.dup(same).expect("dup");
    let boxed = heap.list_of_objects(boxed).expect("a list");
    let turned = intern_shape(&[intern_field("size"), intern_field("name")]);
    let turned: Vec<_> = (0..3)
        .map(|size| {
            let name = heap.alloc_string(format!("row {size}"));
            heap.alloc_record_shaped(turned, &[int(size), name])
        })
        .collect();
    let turned = heap.alloc_list(&turned);
    for (list, expected) in [(same, true), (boxed, true), (turned, true), (other, false)] {
        assert_eq!(heap.structural_equal(flat, list), Ok(expected));
        assert_eq!(heap.structural_equal(list, flat), Ok(expected));
    }
    finish(heap, &[flat, same, other, boxed, turned]);
}

#[test]
fn a_long_list_is_dropped_in_steps() {
    let mut heap = FlatHeap::new();
    let list = rows(&mut heap, 0..40_000);
    heap.set_drop_budget(Some(64));
    heap.drop_val(list).expect("drop");
    assert!(heap.has_pending_drops());
    assert!(heap.pending_drop_count() > 30_000);
    let mut spent = 0;
    while heap.has_pending_drops() {
        spent += heap.drain_drops(1000).expect("drain");
    }
    assert!(spent > 70_000, "{spent}");
    assert_eq!(heap.live_bytes(), 0);
    heap.finish().expect("no leaks");
}
