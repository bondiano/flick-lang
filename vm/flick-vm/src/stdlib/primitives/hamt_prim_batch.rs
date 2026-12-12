//! Canonical primitive batch HAMT operations (`insert_many`, `remove_many`, `union`).

use super::hamt_nodes::NodeUpdate;
use super::hamt_ops::{
    MAP_TAG, SET_TAG, dfs_entry_reps, extract_collection, is_unique_node, to_u32, wrap_collection,
};
use super::hamt_prim::{CollisionPolicy, prim_insert_node, prim_remove_node};
use super::list_ops::slice_reps;
use super::numeric;
use super::{Error, Fuel, Heap, Value, charge, unsupported};

fn insert_step(
    heap: &mut Heap,
    acc_root: &Value,
    hash: u32,
    kr: &Value,
    vr: &Value,
    policy: CollisionPolicy,
    fuel: Fuel<'_>,
) -> Result<(NodeUpdate, bool), Error> {
    let unique = is_unique_node(heap, acc_root)?;
    prim_insert_node(heap, acc_root, 0, hash, kr, vr, policy, unique, fuel)
}

fn remove_step(
    heap: &mut Heap,
    acc_root: &Value,
    kr: &Value,
    fuel: Fuel<'_>,
) -> Result<NodeUpdate, Error> {
    let hash = to_u32(numeric::hash(heap, kr, fuel)?);
    let unique = is_unique_node(heap, acc_root)?;
    prim_remove_node(heap, acc_root, 0, hash, kr, unique, fuel)
}

#[expect(
    clippy::too_many_arguments,
    reason = "shared batch insert fold threading tag, witness, root, size, entries, policy, and fuel"
)]
fn fold_prim_inserts(
    heap: &mut Heap,
    tag: &str,
    w_rep: &Value,
    root_rep: &Value,
    mut size: i32,
    entries: &[(u32, Value, Value)],
    policy: CollisionPolicy,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let mut acc_root = heap.dup(root_rep)?;
    for (hash, kr, vr) in entries {
        match insert_step(heap, &acc_root, *hash, kr, vr, policy, fuel) {
            Ok((NodeUpdate::Unchanged, _)) => {}
            Ok((NodeUpdate::MutatedInPlace, added)) => {
                if added {
                    size = size.wrapping_add(1);
                }
            }
            Ok((NodeUpdate::Replaced(next), added)) => {
                heap.drop_value(acc_root)?;
                acc_root = next;
                if added {
                    size = size.wrapping_add(1);
                }
            }
            Err(err) => {
                let _ = heap.drop_value(acc_root);
                return Err(err);
            }
        }
    }
    wrap_collection(heap, tag, w_rep, acc_root, size)
}

pub(super) fn prim_map_insert_many(
    heap: &mut Heap,
    pairs: &Value,
    map: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (tag, w_rep, root_rep, size) = extract_collection(heap, map)?;
    if tag != MAP_TAG {
        return Err(unsupported("expected HashMap"));
    }
    let item_reps = slice_reps(heap, pairs)?;
    if item_reps.is_empty() {
        return heap.dup(map);
    }
    charge(fuel, item_reps.len())?;
    let mut entries = Vec::with_capacity(item_reps.len());
    for item in &item_reps {
        let k = heap.field(item, 0)?.representation();
        let v = heap.field(item, 1)?.representation();
        let h = to_u32(numeric::hash(heap, &k, fuel)?);
        entries.push((h, k, v));
    }
    fold_prim_inserts(
        heap,
        MAP_TAG,
        &w_rep,
        &root_rep,
        size,
        &entries,
        CollisionPolicy::Replace,
        fuel,
    )
}

pub(super) fn prim_set_insert_many(
    heap: &mut Heap,
    items: &Value,
    set: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (tag, w_rep, root_rep, size) = extract_collection(heap, set)?;
    if tag != SET_TAG {
        return Err(unsupported("expected HashSet"));
    }
    let item_reps = slice_reps(heap, items)?;
    if item_reps.is_empty() {
        return heap.dup(set);
    }
    charge(fuel, item_reps.len())?;
    let mut entries = Vec::with_capacity(item_reps.len());
    for k in item_reps {
        let h = to_u32(numeric::hash(heap, &k, fuel)?);
        entries.push((h, k, Value::Unit));
    }
    fold_prim_inserts(
        heap,
        SET_TAG,
        &w_rep,
        &root_rep,
        size,
        &entries,
        CollisionPolicy::KeepExisting,
        fuel,
    )
}

pub(super) fn prim_map_remove_many(
    heap: &mut Heap,
    keys: &Value,
    map: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (tag, w_rep, root_rep, mut size) = extract_collection(heap, map)?;
    if tag != MAP_TAG {
        return Err(unsupported("expected HashMap"));
    }
    let key_reps = slice_reps(heap, keys)?;
    if key_reps.is_empty() {
        return heap.dup(map);
    }
    charge(fuel, key_reps.len())?;
    let mut acc_root = heap.dup(&root_rep)?;
    for kr in &key_reps {
        match remove_step(heap, &acc_root, kr, fuel) {
            Ok(NodeUpdate::Unchanged) => {}
            Ok(NodeUpdate::MutatedInPlace) => {
                size = size.wrapping_sub(1);
            }
            Ok(NodeUpdate::Replaced(next)) => {
                heap.drop_value(acc_root)?;
                acc_root = next;
                size = size.wrapping_sub(1);
            }
            Err(err) => {
                let _ = heap.drop_value(acc_root);
                return Err(err);
            }
        }
    }
    wrap_collection(heap, MAP_TAG, &w_rep, acc_root, size)
}

pub(super) fn prim_union(
    heap: &mut Heap,
    expected_tag: &str,
    left: &Value,
    right: &Value,
    policy: CollisionPolicy,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (ltag, w_rep, lroot_rep, size) = extract_collection(heap, left)?;
    let (rtag, _, rroot_rep, rsize) = extract_collection(heap, right)?;
    if ltag != expected_tag || rtag != expected_tag {
        return Err(unsupported("HAMT union tag mismatch"));
    }
    if rsize == 0 {
        return heap.dup(left);
    }
    let right_entries = dfs_entry_reps(heap, &rroot_rep, fuel)?;
    fold_prim_inserts(
        heap,
        expected_tag,
        &w_rep,
        &lroot_rep,
        size,
        &right_entries,
        policy,
        fuel,
    )
}
