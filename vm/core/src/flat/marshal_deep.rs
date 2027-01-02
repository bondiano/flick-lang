//! Marshaling of values nested deeper than the stack allows.

use std::collections::HashMap;

use crate::heap::{Data, Error, Heap, ObjectId, Value};
use crate::ref_collection::RefGraph;

use super::heap::FlatHeap;
use super::layout::{OBJ_ARENA, OBJ_CELL, OBJ_LAZY, OBJ_LOCAL_ARRAY, OBJ_VAR_CELL, word0_kind};
use super::marshal::{MarshalInState, MarshalOutState, export_ptr, import_object_id};
use super::marshal_cold::fill_import;
use super::marshal_export::fill_export;
use super::val::FlatVal;

/// How deep marshaling calls itself. Below that it works through a list, as a
/// program can nest values deeper than any stack.
pub(super) const MAX_DEPTH: usize = 64;

/// Whether an object is copied empty and filled last. Every cycle passes
/// through one of these.
pub(super) fn fills_last(flat: &FlatHeap, ptr: u32) -> bool {
    matches!(
        word0_kind(flat.word0(ptr)),
        OBJ_CELL | OBJ_VAR_CELL | OBJ_ARENA | OBJ_LAZY | OBJ_LOCAL_ARRAY
    )
}

/// [`fills_last`] for the other heap.
pub(super) const fn data_fills_last(data: &Data) -> bool {
    matches!(
        data,
        Data::Cell { .. }
            | Data::Var { .. }
            | Data::Arena { .. }
            | Data::Lazy { .. }
            | Data::LocalArray { .. }
    )
}

/// What `root` reaches without passing an object that `skip` names, each
/// object after those it holds.
fn innermost_first(heap: &dyn RefGraph, root: usize, skip: &dyn Fn(usize) -> bool) -> Vec<usize> {
    let mut order = Vec::new();
    let mut entered = HashMap::<usize, usize>::new();
    let mut held = Vec::new();
    let mut work = vec![(root, false)];
    while let Some((key, left)) = work.pop() {
        if left {
            order.push(key);
        } else if !skip(key) && entered.insert(key, 0).is_none() {
            work.push((key, true));
            heap.children(key, &mut held);
            work.extend(held.drain(..).map(|key| (key, false)));
        }
    }
    order
}

/// Exports `ptr` after all it reaches, so that each object finds the copies of
/// those it holds in `state.seen`.
#[inline(never)]
pub(super) fn export_deep(
    flat: &FlatHeap,
    cold: &mut Heap,
    ptr: u32,
    state: &mut MarshalOutState,
) -> Result<Value, Error> {
    let pointer = |key| u32::try_from(key).expect("flat index");
    let order = innermost_first(flat, ptr as usize, &|key| {
        state.seen.contains_key(&pointer(key)) || fills_last(flat, pointer(key))
    });
    // one level for the object itself
    state.depth -= 1;
    let copies: Result<Vec<_>, _> = (order.into_iter())
        .map(|key| export_ptr(flat, cold, pointer(key), state))
        .collect();
    state.depth += 1;
    let mut copies = copies?;
    let root = copies.pop().expect("the root comes last");
    // each holder took a reference of its own
    cold.drop_values(copies)?;
    Ok(root)
}

/// [`export_deep`] in the other direction.
#[inline(never)]
pub(super) fn import_deep(
    cold: &Heap,
    flat: &mut FlatHeap,
    id: ObjectId,
    state: &mut MarshalInState,
) -> Result<FlatVal, Error> {
    let order = innermost_first(cold, id.key(), &|key| {
        let id = cold.id_of_key(key);
        state.seen.contains_key(&id) || cold.object(id).is_ok_and(|o| data_fills_last(&o.data))
    });
    state.depth -= 1;
    let copies: Result<Vec<_>, _> = (order.into_iter())
        .map(|key| import_object_id(cold, flat, cold.id_of_key(key), state))
        .collect();
    state.depth += 1;
    let mut copies = copies?;
    let root = copies.pop().expect("the root comes last");
    flat.drop_values(copies)?;
    Ok(root)
}

/// Fills what the outermost export left empty, and what that leaves empty.
#[inline(never)]
pub(super) fn fill_exported(
    flat: &FlatHeap,
    cold: &mut Heap,
    state: &mut MarshalOutState,
) -> Result<(), Error> {
    // the exports below are not the outermost
    state.depth = 1;
    let mut out = Ok(());
    while out.is_ok()
        && let Some((ptr, id)) = state.empty.pop()
    {
        out = fill_export(flat, cold, ptr, id, state);
    }
    state.depth = 0;
    out
}

/// [`fill_exported`] in the other direction.
#[inline(never)]
pub(super) fn fill_imported(
    cold: &Heap,
    flat: &mut FlatHeap,
    state: &mut MarshalInState,
) -> Result<(), Error> {
    state.depth = 1;
    let mut out = Ok(());
    while out.is_ok()
        && let Some((id, copy)) = state.empty.pop()
    {
        out = fill_import(cold, flat, id, copy, state);
    }
    state.depth = 0;
    out
}
