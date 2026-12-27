//! Unified HAMT tree descent (`insert_node`, `remove_node`) and general bucket ops.

use std::mem;

use super::hamt_nodes::{
    NodeUpdate, alloc_list, alloc_option_none, alloc_option_some, alloc_single_leaf, alloc_tuple,
    dup_entry_pairs, finish_branch_delete, finish_branch_insert, finish_branch_replace,
    inplace_leaf_push, inplace_leaf_remove, inplace_leaf_replace, split_leaves,
};
use super::hamt_ops::{
    EditMode, FRAG_BITS, MAX_SHIFT, bit_pos, dup_pair, find_leaf_id, frag, is_unique_node,
    is_writable_node, slot_index, to_u32, wrap_collection,
};
use super::list_ops::{expect_int, slice_reps};
use super::{Data, Error, Fuel, Heap, ObjectId, Value, charge, equal, unsupported};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CollisionPolicy {
    Replace,
    KeepExisting,
}

#[derive(Clone, Copy)]
pub(super) enum InsertOp<'a> {
    Prim {
        key: &'a Value,
        val: &'a Value,
        policy: CollisionPolicy,
    },
    Fresh {
        key: &'a Value,
        val: &'a Value,
    },
    ReplaceEntries(&'a [(Value, Value)]),
}

enum BranchSlot {
    Absent { bit: u32, idx: usize },
    Present { bit: u32, idx: usize, child: Value },
}

enum InsertStep {
    LeafKeep,
    LeafReplaceUnique(usize),
    LeafPushUnique,
    LeafUpdateShared {
        reps: Vec<(Value, Value)>,
        added: bool,
    },
    LeafReplaceAll,
    LeafSplit(u32),
    Branch(BranchSlot),
}

enum RemoveStep {
    Absent,
    LeafEmpty,
    LeafShrinkUnique(usize),
    LeafShrinkShared(Vec<(Value, Value)>),
    Branch { bit: u32, idx: usize, child: Value },
}

fn inspect_branch(
    bitmap: u32,
    children: &[Value],
    shift: u32,
    hash: u32,
) -> Result<BranchSlot, Error> {
    if shift > MAX_SHIFT {
        return Err(unsupported("corrupt HAMT branch depth"));
    }
    let f = frag(hash, shift);
    let bit = bit_pos(f);
    let idx = slot_index(bitmap, f);
    if bitmap & bit == 0 {
        Ok(BranchSlot::Absent { bit, idx })
    } else {
        let child = children
            .get(idx)
            .ok_or_else(|| unsupported("corrupt HAMT branch child index"))?
            .representation();
        Ok(BranchSlot::Present { bit, idx, child })
    }
}

fn find_key_index(
    heap: &Heap,
    entries: &[(Value, Value)],
    key: &Value,
    fuel: Fuel<'_>,
) -> Result<Option<usize>, Error> {
    for (i, (ek, _)) in entries.iter().enumerate() {
        charge(fuel, 1)?;
        if equal(heap, ek, key)? {
            return Ok(Some(i));
        }
    }
    Ok(None)
}

fn alloc_leaf_for_op(
    heap: &mut Heap,
    hash: u32,
    op: InsertOp<'_>,
    mode: EditMode,
) -> Result<Value, Error> {
    match op {
        InsertOp::Prim { key, val, .. } | InsertOp::Fresh { key, val } => {
            alloc_single_leaf(heap, hash, key, val, mode)
        }
        InsertOp::ReplaceEntries(reps) => {
            let entries = dup_entry_pairs(heap, reps)?;
            heap.try_allocate(Data::HamtLeaf {
                hash,
                edit_token: mode.token(),
                entries,
            })
        }
    }
}

fn inspect_insert_step(
    heap: &Heap,
    id: ObjectId,
    shift: u32,
    hash: u32,
    op: InsertOp<'_>,
    node_unique: bool,
    fuel: Fuel<'_>,
) -> Result<InsertStep, Error> {
    match &heap.object(id)?.data {
        Data::HamtLeaf {
            hash: h, entries, ..
        } if *h == hash => match op {
            InsertOp::ReplaceEntries(_) => Ok(InsertStep::LeafReplaceAll),
            InsertOp::Fresh { key, val } => {
                if node_unique {
                    Ok(InsertStep::LeafPushUnique)
                } else {
                    let mut reps = Vec::with_capacity(entries.len() + 1);
                    for (k, v) in entries {
                        reps.push((k.representation(), v.representation()));
                    }
                    reps.push((key.representation(), val.representation()));
                    Ok(InsertStep::LeafUpdateShared { reps, added: true })
                }
            }
            InsertOp::Prim { key, val, policy } => {
                match (find_key_index(heap, entries, key, fuel)?, policy) {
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
        },
        Data::HamtLeaf { hash: h, .. } => Ok(InsertStep::LeafSplit(*h)),
        Data::HamtBranch {
            bitmap, children, ..
        } => Ok(InsertStep::Branch(inspect_branch(
            *bitmap, children, shift, hash,
        )?)),
        _ => Err(unsupported("expected HAMT node")),
    }
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "recursive HAMT descent carries heap, node, shift, hash, op, uniqueness, edit mode, and fuel"
)]
pub(super) fn insert_node(
    heap: &mut Heap,
    node: &Value,
    shift: u32,
    hash: u32,
    op: InsertOp<'_>,
    unique: bool,
    mode: EditMode,
    fuel: Fuel<'_>,
) -> Result<(NodeUpdate, bool), Error> {
    charge(fuel, 1)?;
    if matches!(node, Value::Unit) {
        return Ok((
            NodeUpdate::Replaced(alloc_leaf_for_op(heap, hash, op, mode)?),
            true,
        ));
    }
    let Value::Object(tok) = node else {
        return Err(unsupported("expected HAMT node"));
    };
    let node_unique = unique && is_writable_node(heap, tok.id(), mode)?;
    match inspect_insert_step(heap, tok.id(), shift, hash, op, node_unique, fuel)? {
        InsertStep::LeafKeep => Ok((NodeUpdate::Unchanged, false)),
        InsertStep::LeafReplaceAll => {
            if node_unique {
                let InsertOp::ReplaceEntries(reps) = op else {
                    return Err(unsupported("unexpected replace-all op"));
                };
                let new_entries = dup_entry_pairs(heap, reps)?;
                let old_entries = {
                    let Data::HamtLeaf { entries, .. } = &mut heap.object_mut(tok.id())?.data
                    else {
                        let flat: Vec<Value> =
                            new_entries.into_iter().flat_map(|(a, b)| [a, b]).collect();
                        let _ = heap.drop_values(flat);
                        return Err(unsupported("expected HAMT leaf"));
                    };
                    mem::replace(entries, new_entries)
                };
                let flat: Vec<Value> = old_entries.into_iter().flat_map(|(a, b)| [a, b]).collect();
                heap.drop_values(flat)?;
                heap.refresh_object_bytes(tok.id())?;
                heap.record_reuse();
                if mode.is_session() {
                    heap.record_transient_in_place_edit();
                }
                return Ok((NodeUpdate::MutatedInPlace, false));
            }
            if mode.is_session() {
                heap.record_transient_copied_node();
            }
            Ok((
                NodeUpdate::Replaced(alloc_leaf_for_op(heap, hash, op, mode)?),
                false,
            ))
        }
        InsertStep::LeafReplaceUnique(pos) => {
            let InsertOp::Prim { key, val, .. } = op else {
                return Err(unsupported("unexpected replace-unique op"));
            };
            inplace_leaf_replace(heap, tok.id(), pos, key, val, mode)?;
            Ok((NodeUpdate::MutatedInPlace, false))
        }
        InsertStep::LeafPushUnique => {
            let (InsertOp::Prim { key, val, .. } | InsertOp::Fresh { key, val }) = op else {
                return Err(unsupported("unexpected push-unique op"));
            };
            inplace_leaf_push(heap, tok.id(), key, val, mode)?;
            Ok((NodeUpdate::MutatedInPlace, true))
        }
        InsertStep::LeafUpdateShared { reps, added } => {
            if mode.is_session() {
                heap.record_transient_copied_node();
            }
            let entries = dup_entry_pairs(heap, &reps)?;
            Ok((
                NodeUpdate::Replaced(heap.try_allocate(Data::HamtLeaf {
                    hash,
                    edit_token: mode.token(),
                    entries,
                })?),
                added,
            ))
        }
        InsertStep::LeafSplit(h1) => {
            let new_leaf = alloc_leaf_for_op(heap, hash, op, mode)?;
            let branch = split_leaves(heap, shift, node, h1, new_leaf, hash, mode, fuel)?;
            Ok((NodeUpdate::Replaced(branch), true))
        }
        InsertStep::Branch(BranchSlot::Absent { bit, idx }) => {
            let new_leaf = alloc_leaf_for_op(heap, hash, op, mode)?;
            Ok((
                finish_branch_insert(heap, tok.id(), node_unique, bit, idx, new_leaf, mode)?,
                true,
            ))
        }
        InsertStep::Branch(BranchSlot::Present { idx, child, .. }) => {
            let (upd, added) = insert_node(
                heap,
                &child,
                shift + FRAG_BITS,
                hash,
                op,
                node_unique,
                mode,
                fuel,
            )?;
            match upd {
                NodeUpdate::Unchanged => Ok((NodeUpdate::Unchanged, false)),
                NodeUpdate::MutatedInPlace => Ok((NodeUpdate::MutatedInPlace, added)),
                NodeUpdate::Replaced(updated) => Ok((
                    finish_branch_replace(heap, tok.id(), node_unique, idx, updated, mode)?,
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
    key: Option<&Value>,
    node_unique: bool,
    fuel: Fuel<'_>,
) -> Result<RemoveStep, Error> {
    match &heap.object(id)?.data {
        Data::HamtLeaf {
            hash: h, entries, ..
        } if *h == hash => {
            let Some(key) = key else {
                return Ok(RemoveStep::LeafEmpty);
            };
            match find_key_index(heap, entries, key, fuel)? {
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
        Data::HamtBranch {
            bitmap, children, ..
        } => match inspect_branch(*bitmap, children, shift, hash)? {
            BranchSlot::Absent { .. } => Ok(RemoveStep::Absent),
            BranchSlot::Present { bit, idx, child } => Ok(RemoveStep::Branch { bit, idx, child }),
        },
        _ => Err(unsupported("expected HAMT node")),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "recursive HAMT removal carries heap, node, shift, hash, key, uniqueness, edit mode, and fuel"
)]
pub(super) fn remove_node(
    heap: &mut Heap,
    node: &Value,
    shift: u32,
    hash: u32,
    key: Option<&Value>,
    unique: bool,
    mode: EditMode,
    fuel: Fuel<'_>,
) -> Result<NodeUpdate, Error> {
    charge(fuel, 1)?;
    if matches!(node, Value::Unit) {
        return Ok(NodeUpdate::Unchanged);
    }
    let Value::Object(tok) = node else {
        return Err(unsupported("expected HAMT node"));
    };
    let node_unique = unique && is_writable_node(heap, tok.id(), mode)?;
    match inspect_remove_step(heap, tok.id(), shift, hash, key, node_unique, fuel)? {
        RemoveStep::Absent => Ok(NodeUpdate::Unchanged),
        RemoveStep::LeafEmpty => Ok(NodeUpdate::Replaced(Value::Unit)),
        RemoveStep::LeafShrinkUnique(pos) => {
            inplace_leaf_remove(heap, tok.id(), pos, mode)?;
            Ok(NodeUpdate::MutatedInPlace)
        }
        RemoveStep::LeafShrinkShared(reps) => {
            if mode.is_session() {
                heap.record_transient_copied_node();
            }
            let entries = dup_entry_pairs(heap, &reps)?;
            Ok(NodeUpdate::Replaced(heap.try_allocate(Data::HamtLeaf {
                hash,
                edit_token: mode.token(),
                entries,
            })?))
        }
        RemoveStep::Branch { bit, idx, child } => {
            match remove_node(
                heap,
                &child,
                shift + FRAG_BITS,
                hash,
                key,
                node_unique,
                mode,
                fuel,
            )? {
                NodeUpdate::Unchanged => Ok(NodeUpdate::Unchanged),
                NodeUpdate::MutatedInPlace => Ok(NodeUpdate::MutatedInPlace),
                NodeUpdate::Replaced(updated) => {
                    finish_branch_delete(heap, tok.id(), node_unique, bit, idx, updated, mode)
                }
            }
        }
    }
}

pub(super) fn lookup_bucket_op(
    heap: &mut Heap,
    root: &Value,
    hash_val: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let hash = to_u32(expect_int(hash_val)?);
    let Some(leaf_id) = find_leaf_id(heap, root, hash, fuel)? else {
        return alloc_option_none(heap);
    };
    let entry_reps: Vec<(Value, Value)> = {
        let Data::HamtLeaf { entries, .. } = &heap.object(leaf_id)?.data else {
            return Err(unsupported("expected HAMT leaf"));
        };
        entries
            .iter()
            .map(|(k, v)| (k.representation(), v.representation()))
            .collect()
    };
    charge(fuel, entry_reps.len())?;
    let mut pairs = Vec::with_capacity(entry_reps.len());
    for (kr, vr) in &entry_reps {
        match dup_pair(heap, kr, vr).and_then(|(k, v)| alloc_tuple(heap, vec![k, v])) {
            Ok(pair) => pairs.push(pair),
            Err(err) => {
                heap.drop_values(pairs)?;
                return Err(err);
            }
        }
    }
    let list = alloc_list(heap, pairs)?;
    alloc_option_some(heap, list)
}

pub(super) fn insert_fresh_op(
    heap: &mut Heap,
    root: &Value,
    hash_val: &Value,
    key: &Value,
    val: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let hash = to_u32(expect_int(hash_val)?);
    let unique = is_unique_node(heap, root)?;
    let (upd, _) = insert_node(
        heap,
        root,
        0,
        hash,
        InsertOp::Fresh { key, val },
        unique,
        EditMode::Persistent,
        fuel,
    )?;
    match upd {
        NodeUpdate::Unchanged | NodeUpdate::MutatedInPlace => heap.dup(root),
        NodeUpdate::Replaced(next) => Ok(next),
    }
}

pub(super) fn set_bucket_op(
    heap: &mut Heap,
    root: &Value,
    hash_val: &Value,
    bucket: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let hash = to_u32(expect_int(hash_val)?);
    let item_reps = slice_reps(heap, bucket)?;
    charge(fuel, item_reps.len())?;
    let unique = is_unique_node(heap, root)?;
    let upd = if item_reps.is_empty() {
        remove_node(
            heap,
            root,
            0,
            hash,
            None,
            unique,
            EditMode::Persistent,
            fuel,
        )?
    } else {
        let mut entry_reps = Vec::with_capacity(item_reps.len());
        for item in &item_reps {
            let k = heap.field(item, 0)?.representation();
            let v = heap.field(item, 1)?.representation();
            entry_reps.push((k, v));
        }
        insert_node(
            heap,
            root,
            0,
            hash,
            InsertOp::ReplaceEntries(&entry_reps),
            unique,
            EditMode::Persistent,
            fuel,
        )?
        .0
    };
    match upd {
        NodeUpdate::Unchanged | NodeUpdate::MutatedInPlace => heap.dup(root),
        NodeUpdate::Replaced(next) => Ok(next),
    }
}

pub(super) fn build_collection(
    heap: &mut Heap,
    tag: &str,
    witness: &Value,
    hashed_list: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let item_reps = slice_reps(heap, hashed_list)?;
    charge(fuel, item_reps.len())?;
    let mut triples = Vec::with_capacity(item_reps.len());
    for item in &item_reps {
        let h = to_u32(expect_int(heap.field(item, 0)?)?);
        let k = heap.field(item, 1)?.representation();
        let v = heap.field(item, 2)?.representation();
        triples.push((h, k, v));
    }
    let tok = heap.next_edit_token();
    heap.record_transient_session();
    let mode = EditMode::Session(tok);
    let mut acc_root = Value::Unit;
    for (h, kr, vr) in &triples {
        match insert_node(
            heap,
            &acc_root,
            0,
            *h,
            InsertOp::Fresh { key: kr, val: vr },
            true,
            mode,
            fuel,
        ) {
            Ok((NodeUpdate::Unchanged | NodeUpdate::MutatedInPlace, _)) => {}
            Ok((NodeUpdate::Replaced(next), _)) => {
                heap.drop_value(acc_root)?;
                acc_root = next;
            }
            Err(err) => {
                let _ = heap.drop_value(acc_root);
                return Err(err);
            }
        }
    }
    let size = i32::try_from(triples.len()).unwrap_or(i32::MAX);
    wrap_collection(heap, tag, witness, acc_root, size)
}
