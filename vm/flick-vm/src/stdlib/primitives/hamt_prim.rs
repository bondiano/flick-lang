//! Canonical primitive fast-path HAMT operations (`$PrimWitness`).
//!
//! Invoked only when the collection witness was built from one of `Instances`'s
//! primitive `Hash` instances (`Int`, `Int8`..`UInt64`, `Float`, `Float32`,
//! `String`, `Bool`, `BigInt`, `Ordering`), where canonical `Eq`/`Hash` are
//! literally `operators::equal` and `numeric::hash`.

use flick_core::ir::memory::HamtIntrinsic;

use super::hamt_nodes::{
    NodeUpdate, alloc_option_none, alloc_option_some, alloc_single_leaf, dup_entry_pairs,
    finish_branch_delete, finish_branch_insert, finish_branch_replace, inplace_leaf_push,
    inplace_leaf_remove, inplace_leaf_replace, inplace_update_collection, split_leaves,
};
use super::hamt_ops::{
    FRAG_BITS, MAP_TAG, MAX_SHIFT, SET_TAG, bit_pos, extract_collection, find_leaf_id, frag,
    is_unique_node, slot_index, to_u32, wrap_collection,
};
use super::hamt_prim_batch::{
    prim_map_insert_many, prim_map_remove_many, prim_set_insert_many, prim_union,
};
use super::list_ops::expect_int;
use super::numeric;
use super::{Data, Error, Fuel, Heap, ObjectId, Value, charge, equal, unsupported};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CollisionPolicy {
    Replace,
    KeepExisting,
}

enum InsertStep {
    LeafKeep,
    LeafReplaceUnique(usize),
    LeafPushUnique,
    LeafUpdateShared {
        reps: Vec<(Value, Value)>,
        added: bool,
    },
    LeafSplit(u32),
    BranchAbsent {
        bit: u32,
        idx: usize,
    },
    BranchPresent {
        idx: usize,
        child: Value,
    },
}

enum RemoveStep {
    Absent,
    LeafEmpty,
    LeafShrinkUnique(usize),
    LeafShrinkShared(Vec<(Value, Value)>),
    Branch { bit: u32, idx: usize, child: Value },
}

pub(super) fn run(
    heap: &mut Heap,
    op: HamtIntrinsic,
    args: &[Value],
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    match op {
        HamtIntrinsic::PrimMapInsert => {
            let hash = to_u32(numeric::hash(heap, &args[0], fuel)?);
            prim_insert_coll(
                heap,
                MAP_TAG,
                &args[2],
                hash,
                &args[0],
                &args[1],
                CollisionPolicy::Replace,
                fuel,
            )
        }
        HamtIntrinsic::PrimMapInsertHash => {
            let hash = to_u32(expect_int(&args[1])?);
            prim_insert_coll(
                heap,
                MAP_TAG,
                &args[3],
                hash,
                &args[0],
                &args[2],
                CollisionPolicy::Replace,
                fuel,
            )
        }
        HamtIntrinsic::PrimSetInsert => {
            let hash = to_u32(numeric::hash(heap, &args[0], fuel)?);
            prim_insert_coll(
                heap,
                SET_TAG,
                &args[1],
                hash,
                &args[0],
                &Value::Unit,
                CollisionPolicy::KeepExisting,
                fuel,
            )
        }
        HamtIntrinsic::PrimMapRemove => {
            let hash = to_u32(numeric::hash(heap, &args[0], fuel)?);
            prim_remove_coll(heap, MAP_TAG, &args[1], hash, &args[0], fuel)
        }
        HamtIntrinsic::PrimMapRemoveHash => {
            let hash = to_u32(expect_int(&args[1])?);
            prim_remove_coll(heap, MAP_TAG, &args[2], hash, &args[0], fuel)
        }
        HamtIntrinsic::PrimSetRemove => {
            let hash = to_u32(numeric::hash(heap, &args[0], fuel)?);
            prim_remove_coll(heap, SET_TAG, &args[1], hash, &args[0], fuel)
        }
        HamtIntrinsic::PrimGet => {
            let hash = to_u32(numeric::hash(heap, &args[0], fuel)?);
            prim_get(heap, &args[1], hash, &args[0], fuel)
        }
        HamtIntrinsic::PrimGetHash => {
            let hash = to_u32(expect_int(&args[1])?);
            prim_get(heap, &args[2], hash, &args[0], fuel)
        }
        HamtIntrinsic::PrimHas => {
            let hash = to_u32(numeric::hash(heap, &args[0], fuel)?);
            prim_has(heap, &args[1], hash, &args[0], fuel)
        }
        HamtIntrinsic::PrimHasHash => {
            let hash = to_u32(expect_int(&args[1])?);
            prim_has(heap, &args[2], hash, &args[0], fuel)
        }
        HamtIntrinsic::PrimMapInsertMany => prim_map_insert_many(heap, &args[0], &args[1], fuel),
        HamtIntrinsic::PrimMapRemoveMany => prim_map_remove_many(heap, &args[0], &args[1], fuel),
        HamtIntrinsic::PrimMapUnion => prim_union(
            heap,
            MAP_TAG,
            &args[0],
            &args[1],
            CollisionPolicy::Replace,
            fuel,
        ),
        HamtIntrinsic::PrimSetInsertMany => prim_set_insert_many(heap, &args[0], &args[1], fuel),
        HamtIntrinsic::PrimSetUnion => prim_union(
            heap,
            SET_TAG,
            &args[0],
            &args[1],
            CollisionPolicy::KeepExisting,
            fuel,
        ),
        _ => Err(unsupported("unexpected HAMT primitive op")),
    }
}

fn prim_find_entry(
    heap: &Heap,
    coll: &Value,
    hash: u32,
    key: &Value,
    fuel: Fuel<'_>,
) -> Result<Option<Value>, Error> {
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

fn prim_get(
    heap: &mut Heap,
    coll: &Value,
    hash: u32,
    key: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    match prim_find_entry(heap, coll, hash, key, fuel)? {
        Some(val_rep) => {
            let owned = heap.dup(&val_rep)?;
            alloc_option_some(heap, owned)
        }
        None => alloc_option_none(heap),
    }
}

fn prim_has(
    heap: &Heap,
    coll: &Value,
    hash: u32,
    key: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    Ok(Value::Bool(
        prim_find_entry(heap, coll, hash, key, fuel)?.is_some(),
    ))
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-call insert helper threading collection tag, hash, entry, policy, and fuel"
)]
fn prim_insert_coll(
    heap: &mut Heap,
    expected_tag: &str,
    coll: &Value,
    hash: u32,
    key: &Value,
    val: &Value,
    policy: CollisionPolicy,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (tag, w_rep, root_rep, size) = extract_collection(heap, coll)?;
    if tag != expected_tag {
        return Err(unsupported("HAMT collection tag mismatch"));
    }
    let coll_unique = is_unique_node(heap, coll)?;
    let (upd, added) = prim_insert_node(
        heap,
        &root_rep,
        0,
        hash,
        key,
        val,
        policy,
        coll_unique,
        fuel,
    )?;
    let next_size = if added { size.wrapping_add(1) } else { size };
    match upd {
        NodeUpdate::Unchanged => heap.dup(coll),
        NodeUpdate::MutatedInPlace => inplace_update_collection(heap, coll, None, next_size),
        NodeUpdate::Replaced(next_root) => {
            if coll_unique {
                inplace_update_collection(heap, coll, Some(next_root), next_size)
            } else {
                wrap_collection(heap, tag, &w_rep, next_root, next_size)
            }
        }
    }
}

fn prim_remove_coll(
    heap: &mut Heap,
    expected_tag: &str,
    coll: &Value,
    hash: u32,
    key: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (tag, w_rep, root_rep, size) = extract_collection(heap, coll)?;
    if tag != expected_tag {
        return Err(unsupported("HAMT collection tag mismatch"));
    }
    let coll_unique = is_unique_node(heap, coll)?;
    let next_size = size.wrapping_sub(1);
    match prim_remove_node(heap, &root_rep, 0, hash, key, coll_unique, fuel)? {
        NodeUpdate::Unchanged => heap.dup(coll),
        NodeUpdate::MutatedInPlace => inplace_update_collection(heap, coll, None, next_size),
        NodeUpdate::Replaced(next_root) => {
            if coll_unique {
                inplace_update_collection(heap, coll, Some(next_root), next_size)
            } else {
                wrap_collection(heap, tag, &w_rep, next_root, next_size)
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "node inspection helper for canonical primitive HAMT insert"
)]
fn inspect_insert_step(
    heap: &Heap,
    id: ObjectId,
    shift: u32,
    hash: u32,
    key: &Value,
    val: &Value,
    policy: CollisionPolicy,
    node_unique: bool,
    fuel: Fuel<'_>,
) -> Result<InsertStep, Error> {
    match &heap.object(id)?.data {
        Data::HamtLeaf { hash: h, entries } if *h == hash => {
            let mut found = None;
            for (i, (ek, _)) in entries.iter().enumerate() {
                charge(fuel, 1)?;
                if equal(heap, ek, key)? {
                    found = Some(i);
                    break;
                }
            }
            match (found, policy) {
                (Some(_), CollisionPolicy::KeepExisting) => Ok(InsertStep::LeafKeep),
                (Some(pos), CollisionPolicy::Replace) if node_unique => {
                    Ok(InsertStep::LeafReplaceUnique(pos))
                }
                (Some(pos), CollisionPolicy::Replace) => {
                    let mut reps: Vec<(Value, Value)> = entries
                        .iter()
                        .map(|(k, v)| (k.representation(), v.representation()))
                        .collect();
                    reps[pos] = (key.representation(), val.representation());
                    Ok(InsertStep::LeafUpdateShared { reps, added: false })
                }
                (None, _) if node_unique => Ok(InsertStep::LeafPushUnique),
                (None, _) => {
                    let mut reps = Vec::with_capacity(entries.len() + 1);
                    for (k, v) in entries {
                        reps.push((k.representation(), v.representation()));
                    }
                    reps.push((key.representation(), val.representation()));
                    Ok(InsertStep::LeafUpdateShared { reps, added: true })
                }
            }
        }
        Data::HamtLeaf { hash: h, .. } => Ok(InsertStep::LeafSplit(*h)),
        Data::HamtBranch { bitmap, children } => {
            if shift > MAX_SHIFT {
                return Err(unsupported("corrupt HAMT branch depth"));
            }
            let f = frag(hash, shift);
            let bit = bit_pos(f);
            let idx = slot_index(*bitmap, f);
            if bitmap & bit == 0 {
                Ok(InsertStep::BranchAbsent { bit, idx })
            } else {
                let child = children
                    .get(idx)
                    .ok_or_else(|| unsupported("corrupt HAMT branch child index"))?
                    .representation();
                Ok(InsertStep::BranchPresent { idx, child })
            }
        }
        _ => Err(unsupported("expected HAMT node")),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "recursive HAMT descent threading shift, hash, key, value, policy, uniqueness, and fuel"
)]
pub(super) fn prim_insert_node(
    heap: &mut Heap,
    node: &Value,
    shift: u32,
    hash: u32,
    key: &Value,
    val: &Value,
    policy: CollisionPolicy,
    unique: bool,
    fuel: Fuel<'_>,
) -> Result<(NodeUpdate, bool), Error> {
    charge(fuel, 1)?;
    if matches!(node, Value::Unit) {
        return Ok((
            NodeUpdate::Replaced(alloc_single_leaf(heap, hash, key, val)?),
            true,
        ));
    }
    let Value::Object(tok) = node else {
        return Err(unsupported("expected HAMT node"));
    };
    let node_unique = unique && heap.is_unique_reusable(tok.id)?;
    match inspect_insert_step(
        heap,
        tok.id,
        shift,
        hash,
        key,
        val,
        policy,
        node_unique,
        fuel,
    )? {
        InsertStep::LeafKeep => Ok((NodeUpdate::Unchanged, false)),
        InsertStep::LeafReplaceUnique(pos) => {
            inplace_leaf_replace(heap, tok.id, pos, key, val)?;
            Ok((NodeUpdate::MutatedInPlace, false))
        }
        InsertStep::LeafPushUnique => {
            inplace_leaf_push(heap, tok.id, key, val)?;
            Ok((NodeUpdate::MutatedInPlace, true))
        }
        InsertStep::LeafUpdateShared { reps, added } => {
            let entries = dup_entry_pairs(heap, &reps)?;
            Ok((
                NodeUpdate::Replaced(heap.try_allocate(Data::HamtLeaf { hash, entries })?),
                added,
            ))
        }
        InsertStep::LeafSplit(h1) => {
            let new_leaf = alloc_single_leaf(heap, hash, key, val)?;
            let branch = split_leaves(heap, shift, node, h1, new_leaf, hash, fuel)?;
            Ok((NodeUpdate::Replaced(branch), true))
        }
        InsertStep::BranchAbsent { bit, idx } => {
            let new_leaf = alloc_single_leaf(heap, hash, key, val)?;
            Ok((
                finish_branch_insert(heap, tok.id, node_unique, bit, idx, new_leaf)?,
                true,
            ))
        }
        InsertStep::BranchPresent { idx, child } => {
            let (upd, added) = prim_insert_node(
                heap,
                &child,
                shift + FRAG_BITS,
                hash,
                key,
                val,
                policy,
                node_unique,
                fuel,
            )?;
            match upd {
                NodeUpdate::Unchanged => Ok((NodeUpdate::Unchanged, false)),
                NodeUpdate::MutatedInPlace => Ok((NodeUpdate::MutatedInPlace, added)),
                NodeUpdate::Replaced(updated) => Ok((
                    finish_branch_replace(heap, tok.id, node_unique, idx, updated)?,
                    added,
                )),
            }
        }
    }
}

fn inspect_remove_step(
    heap: &Heap,
    id: ObjectId,
    shift: u32,
    hash: u32,
    key: &Value,
    node_unique: bool,
    fuel: Fuel<'_>,
) -> Result<RemoveStep, Error> {
    match &heap.object(id)?.data {
        Data::HamtLeaf { hash: h, entries } if *h == hash => {
            let mut found = None;
            for (i, (ek, _)) in entries.iter().enumerate() {
                charge(fuel, 1)?;
                if equal(heap, ek, key)? {
                    found = Some(i);
                    break;
                }
            }
            match found {
                None => Ok(RemoveStep::Absent),
                Some(_) if entries.len() == 1 => Ok(RemoveStep::LeafEmpty),
                Some(pos) if node_unique => Ok(RemoveStep::LeafShrinkUnique(pos)),
                Some(pos) => {
                    let reps = entries
                        .iter()
                        .enumerate()
                        .filter(|&(i, _)| i != pos)
                        .map(|(_, (k, v))| (k.representation(), v.representation()))
                        .collect();
                    Ok(RemoveStep::LeafShrinkShared(reps))
                }
            }
        }
        Data::HamtLeaf { .. } => Ok(RemoveStep::Absent),
        Data::HamtBranch { bitmap, children } => {
            if shift > MAX_SHIFT {
                return Err(unsupported("corrupt HAMT branch depth"));
            }
            let f = frag(hash, shift);
            let bit = bit_pos(f);
            if bitmap & bit == 0 {
                Ok(RemoveStep::Absent)
            } else {
                let idx = slot_index(*bitmap, f);
                let child = children
                    .get(idx)
                    .ok_or_else(|| unsupported("corrupt HAMT branch child index"))?
                    .representation();
                Ok(RemoveStep::Branch { bit, idx, child })
            }
        }
        _ => Err(unsupported("expected HAMT node")),
    }
}

pub(super) fn prim_remove_node(
    heap: &mut Heap,
    node: &Value,
    shift: u32,
    hash: u32,
    key: &Value,
    unique: bool,
    fuel: Fuel<'_>,
) -> Result<NodeUpdate, Error> {
    charge(fuel, 1)?;
    if matches!(node, Value::Unit) {
        return Ok(NodeUpdate::Unchanged);
    }
    let Value::Object(tok) = node else {
        return Err(unsupported("expected HAMT node"));
    };
    let node_unique = unique && heap.is_unique_reusable(tok.id)?;
    match inspect_remove_step(heap, tok.id, shift, hash, key, node_unique, fuel)? {
        RemoveStep::Absent => Ok(NodeUpdate::Unchanged),
        RemoveStep::LeafEmpty => Ok(NodeUpdate::Replaced(Value::Unit)),
        RemoveStep::LeafShrinkUnique(pos) => {
            inplace_leaf_remove(heap, tok.id, pos)?;
            Ok(NodeUpdate::MutatedInPlace)
        }
        RemoveStep::LeafShrinkShared(reps) => {
            let entries = dup_entry_pairs(heap, &reps)?;
            Ok(NodeUpdate::Replaced(
                heap.try_allocate(Data::HamtLeaf { hash, entries })?,
            ))
        }
        RemoveStep::Branch { bit, idx, child } => {
            match prim_remove_node(
                heap,
                &child,
                shift + FRAG_BITS,
                hash,
                key,
                node_unique,
                fuel,
            )? {
                NodeUpdate::Unchanged => Ok(NodeUpdate::Unchanged),
                NodeUpdate::MutatedInPlace => Ok(NodeUpdate::MutatedInPlace),
                NodeUpdate::Replaced(updated) => {
                    finish_branch_delete(heap, tok.id, node_unique, bit, idx, updated)
                }
            }
        }
    }
}
