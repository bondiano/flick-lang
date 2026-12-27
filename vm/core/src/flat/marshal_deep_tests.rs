//! Values nested deeper than any stack cross between the heaps.

use super::marshal::{MarshalInState, MarshalOutState, export_value, import_value};
use super::{FlatHeap, FlatVal, intern_tag};
use crate::heap::{Data, Error, Heap, ObjectId, Value};

const LINKS: i32 = 50_000;

/// Copies `value` out and in again, and drops it and the copies.
fn round_trip(flat: &mut FlatHeap, value: FlatVal) -> Result<usize, Error> {
    let mut cold = Heap::new();
    let mut out = MarshalOutState::default();
    let copy = export_value(flat, &mut cold, value, &mut out)?;
    let objects = cold.stats().live_objects;
    let mut other = FlatHeap::new();
    let back = import_value(&cold, &mut other, &copy, &mut MarshalInState::default())?;
    let mut again = MarshalOutState::default();
    let mut third = Heap::new();
    let last = export_value(&other, &mut third, back, &mut again)?;
    assert_eq!(third.stats().live_objects, objects);
    third.drop_value(last)?;
    again.drain_owned(&mut third)?;
    other.drop_val(back)?;
    cold.drop_value(copy)?;
    out.drain_owned(&mut cold)?;
    flat.drop_val(value)?;
    Ok(objects)
}

fn chain(flat: &mut FlatHeap, hold: impl Fn(&mut FlatHeap, FlatVal, i32) -> FlatVal) -> FlatVal {
    (0..LINKS).fold(FlatVal::UNIT, |rest, n| hold(flat, rest, n))
}

#[test]
fn a_chain_longer_than_the_stack_crosses_both_ways() -> Result<(), Error> {
    let mut flat = FlatHeap::new();
    let link = intern_tag("Test.Chain.Link");
    let value = chain(&mut flat, |flat, rest, n| {
        flat.construct_tagged(link, 2, &[FlatVal::from_int(n), rest])
    });
    assert_eq!(round_trip(&mut flat, value)?, LINKS as usize);
    let value = chain(&mut flat, |flat, rest, _| flat.alloc_closure(1, 2, &[rest]));
    assert_eq!(round_trip(&mut flat, value)?, LINKS as usize);
    flat.finish().map(drop)
}

#[test]
fn shared_links_are_copied_once() -> Result<(), Error> {
    let mut flat = FlatHeap::new();
    let both = intern_tag("Test.Tree.Both");
    // as a tree this has 2^50000 leaves
    let value = chain(&mut flat, |flat, rest, _| {
        let same = flat.dup(rest).expect("a live value");
        flat.construct_tagged(both, 2, &[rest, same])
    });
    assert_eq!(round_trip(&mut flat, value)?, LINKS as usize);
    flat.finish().map(drop)
}

#[test]
fn variables_and_cycles_through_them_cross() -> Result<(), Error> {
    let mut flat = FlatHeap::new();
    let link = intern_tag("Test.Chain.Link");
    let first = flat.alloc_var(1, FlatVal::UNIT);
    let end = flat.dup(first)?;
    // each link holds a variable with the rest, and the last one the first
    let mut rest = end;
    for n in 0..LINKS {
        let var = flat.alloc_var(1, rest);
        rest = flat.construct_tagged(link, 2, &[FlatVal::from_int(n), var]);
    }
    let last = flat.dup(rest)?;
    flat.var_set(first, 1, last)?;

    let mut cold = Heap::new();
    let mut out = MarshalOutState::default();
    let copy = export_value(&flat, &mut cold, rest, &mut out)?;
    assert_eq!(cold.stats().live_objects, 2 * LINKS as usize + 1);
    let mut other = FlatHeap::new();
    let back = import_value(&cold, &mut other, &copy, &mut MarshalInState::default())?;
    let mut again = MarshalOutState::default();
    let mut third = Heap::new();
    let last = export_value(&other, &mut third, back, &mut again)?;
    assert_eq!(third.stats().live_objects, 2 * LINKS as usize + 1);

    // around the whole cycle and back to the same link
    let id = last.object_id().expect("a link");
    let mut at = id;
    for n in (0..LINKS).rev() {
        let Data::Tagged { fields, .. } = &third.object(at)?.data else {
            panic!("expected a link");
        };
        assert!(matches!(fields[0], Value::Int(found) if found == n));
        let var = fields[1].object_id().expect("a variable");
        at = held(&third, var)?;
    }
    assert_eq!(held(&third, at)?, id);
    Ok(())
}

fn held(heap: &Heap, var: ObjectId) -> Result<ObjectId, Error> {
    let Data::Var {
        contents: Some(value),
        ..
    } = &heap.object(var)?.data
    else {
        panic!("expected a full variable");
    };
    Ok(value.object_id().expect("an object"))
}
