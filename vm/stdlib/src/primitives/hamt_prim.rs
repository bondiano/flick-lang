//! Canonical primitive fast-path HAMT single and batch operations (`$PrimWitness`).
//!
//! Invoked only when the collection witness was built from one of `Instances`'s
//! primitive `Hash` instances (`Int`, `Int8`..`UInt64`, `Float`, `Float32`,
//! `String`, `Bool`, `BigInt`, `Ordering`), where canonical `Eq`/`Hash` are
//! literally `operators::equal` and `numeric::hash`.

use super::hamt_nodes::{
    NodeUpdate, alloc_option_none, alloc_option_some, inplace_update_collection,
};
use super::hamt_ops::{
    EditMode, MAP_TAG, dfs_entry_reps, extract_collection, find_leaf_id, is_unique_node, to_u32,
    wrap_collection,
};
use super::hamt_tree::{CollisionPolicy, InsertOp, insert_node, remove_node};
use super::list_ops::slice_reps;
use super::numeric;
use super::{Data, Error, Fuel, Heap, Value, charge, equal, unsupported};

fn policy_for_tag(tag: &str) -> CollisionPolicy {
    if tag == MAP_TAG {
        CollisionPolicy::Replace
    } else {
        CollisionPolicy::KeepExisting
    }
}

fn finish_coll_update(
    heap: &mut Heap,
    tag: &str,
    w_rep: &Value,
    coll: &Value,
    coll_unique: bool,
    upd: NodeUpdate,
    next_size: i32,
) -> Result<Value, Error> {
    match upd {
        NodeUpdate::Unchanged => heap.dup(coll),
        NodeUpdate::MutatedInPlace => inplace_update_collection(heap, coll, None, next_size),
        NodeUpdate::Replaced(next_root) => {
            if coll_unique {
                inplace_update_collection(heap, coll, Some(next_root), next_size)
            } else {
                wrap_collection(heap, tag, w_rep, next_root, next_size)
            }
        }
    }
}

fn prim_find_entry(
    heap: &Heap,
    coll: &Value,
    key: &Value,
    fuel: Fuel<'_>,
) -> Result<Option<Value>, Error> {
    let hash = to_u32(numeric::hash(heap, key, fuel)?);
    let (_, _, root_rep, _) = extract_collection(heap, coll)?;
    let Some(leaf_id) = find_leaf_id(heap, &root_rep, hash, fuel)? else {
        return Ok(None);
    };
    let Data::HamtLeaf { entries, .. } = &heap.object(leaf_id)?.data else {
        return Err(unsupported("expected HAMT leaf"));
    };
    for (ek, ev) in entries {
        charge(fuel, 1)?;
        if equal(heap, ek, key)? {
            return Ok(Some(ev.representation()));
        }
    }
    Ok(None)
}

pub(super) fn prim_get(
    heap: &mut Heap,
    coll: &Value,
    key: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    match prim_find_entry(heap, coll, key, fuel)? {
        Some(val_rep) => {
            let owned = heap.dup(&val_rep)?;
            alloc_option_some(heap, owned)
        }
        None => alloc_option_none(heap),
    }
}

pub(super) fn prim_has(
    heap: &Heap,
    coll: &Value,
    key: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    Ok(Value::Bool(
        prim_find_entry(heap, coll, key, fuel)?.is_some(),
    ))
}

pub(super) fn prim_insert_coll(
    heap: &mut Heap,
    coll: &Value,
    key: &Value,
    val: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let hash = to_u32(numeric::hash(heap, key, fuel)?);
    let (tag, w_rep, root_rep, size) = extract_collection(heap, coll)?;
    let coll_unique = is_unique_node(heap, coll)?;
    let op = InsertOp::Prim {
        key,
        val,
        policy: policy_for_tag(tag),
    };
    let (upd, added) = insert_node(
        heap,
        &root_rep,
        0,
        hash,
        op,
        coll_unique,
        EditMode::Persistent,
        fuel,
    )?;
    let next_size = if added { size.wrapping_add(1) } else { size };
    finish_coll_update(heap, tag, &w_rep, coll, coll_unique, upd, next_size)
}

pub(super) fn prim_remove_coll(
    heap: &mut Heap,
    coll: &Value,
    key: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let hash = to_u32(numeric::hash(heap, key, fuel)?);
    let (tag, w_rep, root_rep, size) = extract_collection(heap, coll)?;
    let coll_unique = is_unique_node(heap, coll)?;
    let upd = remove_node(
        heap,
        &root_rep,
        0,
        hash,
        Some(key),
        coll_unique,
        EditMode::Persistent,
        fuel,
    )?;
    finish_coll_update(
        heap,
        tag,
        &w_rep,
        coll,
        coll_unique,
        upd,
        size.wrapping_sub(1),
    )
}

fn fold_prim_inserts(
    heap: &mut Heap,
    tag: &str,
    w_rep: &Value,
    root_rep: &Value,
    mut size: i32,
    entries: &[(u32, Value, Value)],
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let policy = policy_for_tag(tag);
    let tok = heap.next_edit_token();
    heap.record_transient_session();
    let mode = EditMode::Session(tok);
    let mut acc_root = heap.dup(root_rep)?;
    for (hash, kr, vr) in entries {
        let op = InsertOp::Prim {
            key: kr,
            val: vr,
            policy,
        };
        match insert_node(heap, &acc_root, 0, *hash, op, true, mode, fuel) {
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

pub(super) fn prim_insert_many(
    heap: &mut Heap,
    items: &Value,
    coll: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (tag, w_rep, root_rep, size) = extract_collection(heap, coll)?;
    let item_reps = slice_reps(heap, items)?;
    if item_reps.is_empty() {
        return heap.dup(coll);
    }
    charge(fuel, item_reps.len())?;
    let mut entries = Vec::with_capacity(item_reps.len());
    let is_map = tag == MAP_TAG;
    for item in item_reps {
        let (k, v) = if is_map {
            (
                heap.field(&item, 0)?.representation(),
                heap.field(&item, 1)?.representation(),
            )
        } else {
            (item, Value::Unit)
        };
        let h = to_u32(numeric::hash(heap, &k, fuel)?);
        entries.push((h, k, v));
    }
    fold_prim_inserts(heap, tag, &w_rep, &root_rep, size, &entries, fuel)
}

fn remove_step(
    heap: &mut Heap,
    acc_root: &Value,
    kr: &Value,
    mode: EditMode,
    fuel: Fuel<'_>,
) -> Result<NodeUpdate, Error> {
    let hash = to_u32(numeric::hash(heap, kr, fuel)?);
    remove_node(heap, acc_root, 0, hash, Some(kr), true, mode, fuel)
}

pub(super) fn prim_remove_many(
    heap: &mut Heap,
    keys: &Value,
    coll: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (tag, w_rep, root_rep, mut size) = extract_collection(heap, coll)?;
    let key_reps = slice_reps(heap, keys)?;
    if key_reps.is_empty() {
        return heap.dup(coll);
    }
    charge(fuel, key_reps.len())?;
    let tok = heap.next_edit_token();
    heap.record_transient_session();
    let mode = EditMode::Session(tok);
    let mut acc_root = heap.dup(&root_rep)?;
    for kr in &key_reps {
        match remove_step(heap, &acc_root, kr, mode, fuel) {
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
    wrap_collection(heap, tag, &w_rep, acc_root, size)
}

pub(super) fn prim_union(
    heap: &mut Heap,
    left: &Value,
    right: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (ltag, w_rep, lroot_rep, size) = extract_collection(heap, left)?;
    let (rtag, _, rroot_rep, rsize) = extract_collection(heap, right)?;
    if ltag != rtag {
        return Err(unsupported("HAMT union tag mismatch"));
    }
    if rsize == 0 {
        return heap.dup(left);
    }
    let right_entries = dfs_entry_reps(heap, &rroot_rep, fuel)?;
    fold_prim_inserts(heap, ltag, &w_rep, &lroot_rep, size, &right_entries, fuel)
}
