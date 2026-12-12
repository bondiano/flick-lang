//! General witness-agnostic HAMT bucket lookup, mutation, and rebuild ops.

use super::hamt_nodes::{
    NodeUpdate, alloc_list, alloc_option_none, alloc_option_some, alloc_single_leaf, alloc_tuple,
    dup_entry_pairs, finish_branch_delete, finish_branch_insert, finish_branch_replace,
    inplace_leaf_push, split_leaves,
};
use super::hamt_ops::{
    FRAG_BITS, MAX_SHIFT, bit_pos, find_leaf_id, frag, is_unique_node, slot_index, to_u32,
    wrap_collection,
};
use super::list_ops::{expect_int, slice_reps};
use super::{Data, Error, Fuel, Heap, ObjectId, Value, charge, unsupported};

enum FreshStep {
    LeafSameUnique,
    LeafSameShared(Vec<(Value, Value)>),
    LeafDiff(u32),
    BranchAbsent { bit: u32, idx: usize },
    BranchPresent { idx: usize, child: Value },
}

enum PutStep {
    Leaf(u32),
    BranchAbsent { bit: u32, idx: usize },
    BranchPresent { idx: usize, child: Value },
}

enum RemoveStep {
    LeafMatch,
    Absent,
    Branch { bit: u32, idx: usize, child: Value },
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
        let k = match heap.dup(kr) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_values(pairs)?;
                return Err(err);
            }
        };
        let v = match heap.dup(vr) {
            Ok(v) => v,
            Err(err) => {
                heap.drop_value(k)?;
                heap.drop_values(pairs)?;
                return Err(err);
            }
        };
        match alloc_tuple(heap, vec![k, v]) {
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

fn inspect_fresh_step(
    heap: &Heap,
    id: ObjectId,
    shift: u32,
    hash: u32,
    node_unique: bool,
) -> Result<FreshStep, Error> {
    match &heap.object(id)?.data {
        Data::HamtLeaf { hash: h, entries } if *h == hash => {
            if node_unique {
                Ok(FreshStep::LeafSameUnique)
            } else {
                Ok(FreshStep::LeafSameShared(
                    entries
                        .iter()
                        .map(|(k, v)| (k.representation(), v.representation()))
                        .collect(),
                ))
            }
        }
        Data::HamtLeaf { hash: h, .. } => Ok(FreshStep::LeafDiff(*h)),
        Data::HamtBranch { bitmap, children } => {
            if shift > MAX_SHIFT {
                return Err(unsupported("corrupt HAMT branch depth"));
            }
            let f = frag(hash, shift);
            let bit = bit_pos(f);
            let idx = slot_index(*bitmap, f);
            if bitmap & bit == 0 {
                Ok(FreshStep::BranchAbsent { bit, idx })
            } else {
                let child = children
                    .get(idx)
                    .ok_or_else(|| unsupported("corrupt HAMT branch child index"))?
                    .representation();
                Ok(FreshStep::BranchPresent { idx, child })
            }
        }
        _ => Err(unsupported("expected HAMT node")),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "recursive HAMT insert threading shift, hash, key, value, uniqueness, and fuel"
)]
fn insert_fresh_node(
    heap: &mut Heap,
    node: &Value,
    shift: u32,
    hash: u32,
    key: &Value,
    val: &Value,
    unique: bool,
    fuel: Fuel<'_>,
) -> Result<NodeUpdate, Error> {
    charge(fuel, 1)?;
    if matches!(node, Value::Unit) {
        return Ok(NodeUpdate::Replaced(alloc_single_leaf(
            heap, hash, key, val,
        )?));
    }
    let Value::Object(tok) = node else {
        return Err(unsupported("expected HAMT node"));
    };
    let node_unique = unique && heap.is_unique_reusable(tok.id)?;
    match inspect_fresh_step(heap, tok.id, shift, hash, node_unique)? {
        FreshStep::LeafSameUnique => {
            inplace_leaf_push(heap, tok.id, key, val)?;
            Ok(NodeUpdate::MutatedInPlace)
        }
        FreshStep::LeafSameShared(mut reps) => {
            reps.push((key.representation(), val.representation()));
            let entries = dup_entry_pairs(heap, &reps)?;
            Ok(NodeUpdate::Replaced(
                heap.try_allocate(Data::HamtLeaf { hash, entries })?,
            ))
        }
        FreshStep::LeafDiff(h1) => {
            let new_leaf = alloc_single_leaf(heap, hash, key, val)?;
            Ok(NodeUpdate::Replaced(split_leaves(
                heap, shift, node, h1, new_leaf, hash, fuel,
            )?))
        }
        FreshStep::BranchAbsent { bit, idx } => {
            let new_leaf = alloc_single_leaf(heap, hash, key, val)?;
            finish_branch_insert(heap, tok.id, node_unique, bit, idx, new_leaf)
        }
        FreshStep::BranchPresent { idx, child } => match insert_fresh_node(
            heap,
            &child,
            shift + FRAG_BITS,
            hash,
            key,
            val,
            node_unique,
            fuel,
        )? {
            NodeUpdate::Unchanged | NodeUpdate::MutatedInPlace => Ok(NodeUpdate::MutatedInPlace),
            NodeUpdate::Replaced(updated) => {
                finish_branch_replace(heap, tok.id, node_unique, idx, updated)
            }
        },
    }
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
    match insert_fresh_node(heap, root, 0, hash, key, val, unique, fuel)? {
        NodeUpdate::Unchanged | NodeUpdate::MutatedInPlace => heap.dup(root),
        NodeUpdate::Replaced(next) => Ok(next),
    }
}

fn inspect_put_step(heap: &Heap, id: ObjectId, shift: u32, hash: u32) -> Result<PutStep, Error> {
    match &heap.object(id)?.data {
        Data::HamtLeaf { hash: h, .. } => Ok(PutStep::Leaf(*h)),
        Data::HamtBranch { bitmap, children } => {
            if shift > MAX_SHIFT {
                return Err(unsupported("corrupt HAMT branch depth"));
            }
            let f = frag(hash, shift);
            let bit = bit_pos(f);
            let idx = slot_index(*bitmap, f);
            if bitmap & bit == 0 {
                Ok(PutStep::BranchAbsent { bit, idx })
            } else {
                let child = children
                    .get(idx)
                    .ok_or_else(|| unsupported("corrupt HAMT branch child index"))?
                    .representation();
                Ok(PutStep::BranchPresent { idx, child })
            }
        }
        _ => Err(unsupported("expected HAMT node")),
    }
}

fn put_leaf(
    heap: &mut Heap,
    node: &Value,
    shift: u32,
    hash: u32,
    new_leaf: Value,
    unique: bool,
    fuel: Fuel<'_>,
) -> Result<NodeUpdate, Error> {
    if let Err(err) = charge(fuel, 1) {
        let _ = heap.drop_value(new_leaf);
        return Err(err);
    }
    if matches!(node, Value::Unit) {
        return Ok(NodeUpdate::Replaced(new_leaf));
    }
    let Value::Object(tok) = node else {
        let _ = heap.drop_value(new_leaf);
        return Err(unsupported("expected HAMT node"));
    };
    let node_unique = if unique {
        match heap.is_unique_reusable(tok.id) {
            Ok(flag) => flag,
            Err(err) => {
                let _ = heap.drop_value(new_leaf);
                return Err(err);
            }
        }
    } else {
        false
    };
    let step = match inspect_put_step(heap, tok.id, shift, hash) {
        Ok(step) => step,
        Err(err) => {
            let _ = heap.drop_value(new_leaf);
            return Err(err);
        }
    };
    match step {
        PutStep::Leaf(h1) if h1 == hash => Ok(NodeUpdate::Replaced(new_leaf)),
        PutStep::Leaf(h1) => Ok(NodeUpdate::Replaced(split_leaves(
            heap, shift, node, h1, new_leaf, hash, fuel,
        )?)),
        PutStep::BranchAbsent { bit, idx } => {
            finish_branch_insert(heap, tok.id, node_unique, bit, idx, new_leaf)
        }
        PutStep::BranchPresent { idx, child } => match put_leaf(
            heap,
            &child,
            shift + FRAG_BITS,
            hash,
            new_leaf,
            node_unique,
            fuel,
        )? {
            NodeUpdate::Unchanged | NodeUpdate::MutatedInPlace => Ok(NodeUpdate::MutatedInPlace),
            NodeUpdate::Replaced(updated) => {
                finish_branch_replace(heap, tok.id, node_unique, idx, updated)
            }
        },
    }
}

fn inspect_remove_step(
    heap: &Heap,
    id: ObjectId,
    shift: u32,
    hash: u32,
) -> Result<RemoveStep, Error> {
    match &heap.object(id)?.data {
        Data::HamtLeaf { hash: h, .. } if *h == hash => Ok(RemoveStep::LeafMatch),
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

fn remove_leaf(
    heap: &mut Heap,
    node: &Value,
    shift: u32,
    hash: u32,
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
    match inspect_remove_step(heap, tok.id, shift, hash)? {
        RemoveStep::Absent => Ok(NodeUpdate::Unchanged),
        RemoveStep::LeafMatch => Ok(NodeUpdate::Replaced(Value::Unit)),
        RemoveStep::Branch { bit, idx, child } => {
            match remove_leaf(heap, &child, shift + FRAG_BITS, hash, node_unique, fuel)? {
                NodeUpdate::Unchanged => Ok(NodeUpdate::Unchanged),
                NodeUpdate::MutatedInPlace => Ok(NodeUpdate::MutatedInPlace),
                NodeUpdate::Replaced(updated) => {
                    finish_branch_delete(heap, tok.id, node_unique, bit, idx, updated)
                }
            }
        }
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
    if item_reps.is_empty() {
        return match remove_leaf(heap, root, 0, hash, unique, fuel)? {
            NodeUpdate::Unchanged | NodeUpdate::MutatedInPlace => heap.dup(root),
            NodeUpdate::Replaced(next) => Ok(next),
        };
    }
    let mut entry_reps = Vec::with_capacity(item_reps.len());
    for item in &item_reps {
        let k = heap.field(item, 0)?.representation();
        let v = heap.field(item, 1)?.representation();
        entry_reps.push((k, v));
    }
    let entries = dup_entry_pairs(heap, &entry_reps)?;
    let leaf = heap.try_allocate(Data::HamtLeaf { hash, entries })?;
    match put_leaf(heap, root, 0, hash, leaf, unique, fuel)? {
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
    let mut acc_root = Value::Unit;
    for (h, kr, vr) in &triples {
        match insert_fresh_node(heap, &acc_root, 0, *h, kr, vr, true, fuel) {
            Ok(NodeUpdate::Unchanged | NodeUpdate::MutatedInPlace) => {}
            Ok(NodeUpdate::Replaced(next)) => {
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
