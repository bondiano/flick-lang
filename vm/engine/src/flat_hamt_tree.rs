//! Tree descent (`insert_node`, `remove_node`), path copying, and Perceus
//! in-place reuse for native `FlatHeap` persistent 32-way HAMT nodes.

use flick_vm_core::Error;
use flick_vm_core::flat::{FlatHeap, FlatVal};

use super::flat_hamt_hash::{flat_charge, flat_equal, unsupported};

pub(super) const FRAG_BITS: u32 = 5;
const FRAG_MASK: u32 = 31;
pub(super) const MAX_SHIFT: u32 = 30;
const MAX_BRANCH_CHILDREN: usize = 32;

#[inline]
pub(super) const fn frag(hash: u32, shift: u32) -> u32 {
    (hash >> shift) & FRAG_MASK
}

#[inline]
pub(super) const fn bit_pos(fragment: u32) -> u32 {
    1_u32 << fragment
}

#[inline]
pub(super) const fn slot_index(bitmap: u32, fragment: u32) -> usize {
    (bitmap & (bit_pos(fragment) - 1)).count_ones() as usize
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CollisionPolicy {
    Replace,
    KeepExisting,
}

#[derive(Clone, Copy)]
pub(super) enum InsertOp<'a> {
    Prim {
        key: FlatVal,
        val: FlatVal,
        policy: CollisionPolicy,
    },
    Fresh {
        key: FlatVal,
        val: FlatVal,
    },
    ReplaceEntries(&'a [(FlatVal, FlatVal)]),
}

#[derive(Clone, Copy)]
pub(super) enum NodeUpdate {
    Unchanged,
    MutatedInPlace,
    Replaced(FlatVal),
}

enum BranchSlot {
    Absent {
        bit: u32,
        idx: usize,
    },
    Present {
        bit: u32,
        idx: usize,
        child: FlatVal,
    },
}

enum InsertStep {
    LeafKeep,
    LeafReplaceUnique(usize),
    LeafPushUnique,
    LeafUpdateShared {
        reps: Vec<(FlatVal, FlatVal)>,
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
    LeafShrinkShared(Vec<(FlatVal, FlatVal)>),
    Branch {
        bit: u32,
        idx: usize,
        child: FlatVal,
    },
}

fn dup_pair(heap: &mut FlatHeap, k: FlatVal, v: FlatVal) -> Result<(FlatVal, FlatVal), Error> {
    let dk = heap.dup(k)?;
    match heap.dup(v) {
        Ok(dv) => Ok((dk, dv)),
        Err(err) => {
            let _ = heap.drop_val(dk);
            Err(err)
        }
    }
}

fn dup_entry_pairs(
    heap: &mut FlatHeap,
    reps: &[(FlatVal, FlatVal)],
) -> Result<Vec<(FlatVal, FlatVal)>, Error> {
    let mut out = Vec::with_capacity(reps.len());
    for &(kr, vr) in reps {
        match dup_pair(heap, kr, vr) {
            Ok(pair) => out.push(pair),
            Err(err) => {
                let flat: Vec<FlatVal> = out.into_iter().flat_map(|(a, b)| [a, b]).collect();
                let _ = heap.drop_values(flat);
                return Err(err);
            }
        }
    }
    Ok(out)
}

fn alloc_leaf_checked(
    heap: &mut FlatHeap,
    hash: u32,
    entries: Vec<(FlatVal, FlatVal)>,
) -> Result<FlatVal, Error> {
    let leaf = heap.alloc_hamt_leaf(hash, entries);
    if let Err(err) = heap.check_byte_limit() {
        let _ = heap.drop_val(leaf);
        return Err(err);
    }
    Ok(leaf)
}

fn alloc_branch_checked(
    heap: &mut FlatHeap,
    bitmap: u32,
    children: Vec<FlatVal>,
) -> Result<FlatVal, Error> {
    let branch = heap.alloc_hamt_branch(bitmap, children);
    if let Err(err) = heap.check_byte_limit() {
        let _ = heap.drop_val(branch);
        return Err(err);
    }
    Ok(branch)
}

fn alloc_leaf_for_op(heap: &mut FlatHeap, hash: u32, op: InsertOp<'_>) -> Result<FlatVal, Error> {
    match op {
        InsertOp::Prim { key, val, .. } | InsertOp::Fresh { key, val } => {
            let pair = dup_pair(heap, key, val)?;
            alloc_leaf_checked(heap, hash, vec![pair])
        }
        InsertOp::ReplaceEntries(reps) => {
            let entries = dup_entry_pairs(heap, reps)?;
            alloc_leaf_checked(heap, hash, entries)
        }
    }
}

fn inspect_branch(
    bitmap: u32,
    children: &[FlatVal],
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
        let child = *children
            .get(idx)
            .ok_or_else(|| unsupported("corrupt HAMT branch child index"))?;
        Ok(BranchSlot::Present { bit, idx, child })
    }
}

fn find_key_index(
    heap: &mut FlatHeap,
    entries: &[(FlatVal, FlatVal)],
    key: FlatVal,
    fuel: &mut u64,
) -> Result<Option<usize>, Error> {
    for (i, &(ek, _)) in entries.iter().enumerate() {
        flat_charge(fuel, 1)?;
        if flat_equal(heap, ek, key)? {
            return Ok(Some(i));
        }
    }
    Ok(None)
}

fn split_leaves(
    heap: &mut FlatHeap,
    shift: u32,
    existing_leaf: FlatVal,
    h1: u32,
    new_leaf: FlatVal,
    h2: u32,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    if let Err(err) = flat_charge(fuel, 1) {
        let _ = heap.drop_val(new_leaf);
        return Err(err);
    }
    if shift > MAX_SHIFT {
        let _ = heap.drop_val(new_leaf);
        return Err(unsupported("corrupt HAMT split depth"));
    }
    let f1 = frag(h1, shift);
    let f2 = frag(h2, shift);
    if f1 == f2 {
        let kid = split_leaves(
            heap,
            shift + FRAG_BITS,
            existing_leaf,
            h1,
            new_leaf,
            h2,
            fuel,
        )?;
        return alloc_branch_checked(heap, bit_pos(f1), vec![kid]);
    }
    let dup_existing = match heap.dup(existing_leaf) {
        Ok(v) => v,
        Err(err) => {
            let _ = heap.drop_val(new_leaf);
            return Err(err);
        }
    };
    let bitmap = bit_pos(f1) | bit_pos(f2);
    let children = if f1 < f2 {
        vec![dup_existing, new_leaf]
    } else {
        vec![new_leaf, dup_existing]
    };
    alloc_branch_checked(heap, bitmap, children)
}

fn dup_branch_copy(
    heap: &mut FlatHeap,
    branch: FlatVal,
    bitmap_or: u32,
    bitmap_clear: u32,
    skip_idx: Option<usize>,
    inserted: Option<(usize, FlatVal)>,
) -> Result<FlatVal, Error> {
    let (bitmap, child_vals, len): (u32, [FlatVal; MAX_BRANCH_CHILDREN], usize) = {
        let Ok((bm, slice)) = heap.hamt_branch_info(branch) else {
            if let Some((_, val)) = inserted {
                let _ = heap.drop_val(val);
            }
            return Err(unsupported("expected HAMT branch"));
        };
        if slice.len() > MAX_BRANCH_CHILDREN {
            if let Some((_, val)) = inserted {
                let _ = heap.drop_val(val);
            }
            return Err(unsupported("corrupt HAMT branch width"));
        }
        let mut buf = [FlatVal::UNIT; MAX_BRANCH_CHILDREN];
        buf[..slice.len()].copy_from_slice(slice);
        (bm, buf, slice.len())
    };
    let cap = len + usize::from(inserted.is_some()) - usize::from(skip_idx.is_some());
    let mut children = Vec::with_capacity(cap);
    let mut ins = inserted;
    for (i, &c) in child_vals[..len].iter().enumerate() {
        if let Some((ins_idx, _)) = ins
            && i == ins_idx
            && skip_idx != Some(i)
        {
            children.push(FlatVal::UNIT);
        }
        if skip_idx == Some(i) {
            if ins.as_ref().is_some_and(|(ins_idx, _)| *ins_idx == i) {
                children.push(FlatVal::UNIT);
            }
            continue;
        }
        match heap.dup(c) {
            Ok(v) => children.push(v),
            Err(err) => {
                if let Some((_, val)) = ins {
                    children.push(val);
                }
                let _ = heap.drop_values(children);
                return Err(err);
            }
        }
    }
    if let Some((ins_idx, val)) = ins.take() {
        if ins_idx == children.len() {
            children.push(val);
        } else {
            children[ins_idx] = val;
        }
    }
    alloc_branch_checked(heap, (bitmap | bitmap_or) & !bitmap_clear, children)
}

fn finish_branch_insert(
    heap: &mut FlatHeap,
    branch: FlatVal,
    node_unique: bool,
    bit: u32,
    idx: usize,
    inserted: FlatVal,
) -> Result<NodeUpdate, Error> {
    if node_unique {
        heap.hamt_branch_insert_unique(branch, bit, idx, inserted)?;
        return Ok(NodeUpdate::MutatedInPlace);
    }
    Ok(NodeUpdate::Replaced(dup_branch_copy(
        heap,
        branch,
        bit,
        0,
        None,
        Some((idx, inserted)),
    )?))
}

fn finish_branch_replace(
    heap: &mut FlatHeap,
    branch: FlatVal,
    node_unique: bool,
    idx: usize,
    replacement: FlatVal,
) -> Result<NodeUpdate, Error> {
    if node_unique {
        heap.hamt_branch_replace_unique(branch, idx, replacement)?;
        return Ok(NodeUpdate::MutatedInPlace);
    }
    Ok(NodeUpdate::Replaced(dup_branch_copy(
        heap,
        branch,
        0,
        0,
        Some(idx),
        Some((idx, replacement)),
    )?))
}

fn finish_branch_delete(
    heap: &mut FlatHeap,
    branch: FlatVal,
    node_unique: bool,
    bit: u32,
    idx: usize,
    updated_child: FlatVal,
) -> Result<NodeUpdate, Error> {
    let (len, other) = {
        let Ok((_, children)) = heap.hamt_branch_info(branch) else {
            let _ = heap.drop_val(updated_child);
            return Err(unsupported("expected HAMT branch"));
        };
        let other = (children.len() == 2).then(|| children[1 - idx]);
        (children.len(), other)
    };
    if updated_child.is_unit() {
        if len == 1 {
            return Ok(NodeUpdate::Replaced(FlatVal::UNIT));
        }
        if let Some(other_val) = other
            && heap.is_hamt_leaf(other_val)?
        {
            return Ok(NodeUpdate::Replaced(heap.dup(other_val)?));
        }
        if node_unique {
            heap.hamt_branch_remove_unique(branch, bit, idx)?;
            return Ok(NodeUpdate::MutatedInPlace);
        }
        return Ok(NodeUpdate::Replaced(dup_branch_copy(
            heap,
            branch,
            0,
            bit,
            Some(idx),
            None,
        )?));
    }
    if len == 1 && heap.is_hamt_leaf(updated_child)? {
        return Ok(NodeUpdate::Replaced(updated_child));
    }
    finish_branch_replace(heap, branch, node_unique, idx, updated_child)
}

fn inspect_insert_step(
    heap: &mut FlatHeap,
    node: FlatVal,
    shift: u32,
    hash: u32,
    op: InsertOp<'_>,
    node_unique: bool,
    fuel: &mut u64,
) -> Result<InsertStep, Error> {
    if let Ok((h, entries_slice)) = heap.hamt_leaf_info(node) {
        if h != hash {
            return Ok(InsertStep::LeafSplit(h));
        }
        let entries: Vec<(FlatVal, FlatVal)> = entries_slice.to_vec();
        return Ok(match op {
            InsertOp::ReplaceEntries(_) => InsertStep::LeafReplaceAll,
            InsertOp::Fresh { key, val } => {
                if node_unique {
                    InsertStep::LeafPushUnique
                } else {
                    let mut reps = entries;
                    reps.push((key, val));
                    InsertStep::LeafUpdateShared { reps, added: true }
                }
            }
            InsertOp::Prim { key, val, policy } => {
                match (find_key_index(heap, &entries, key, fuel)?, policy) {
                    (Some(_), CollisionPolicy::KeepExisting) => InsertStep::LeafKeep,
                    (Some(pos), CollisionPolicy::Replace) if node_unique => {
                        InsertStep::LeafReplaceUnique(pos)
                    }
                    (Some(pos), CollisionPolicy::Replace) => {
                        let mut reps = entries;
                        reps[pos] = (key, val);
                        InsertStep::LeafUpdateShared { reps, added: false }
                    }
                    (None, _) if node_unique => InsertStep::LeafPushUnique,
                    (None, _) => {
                        let mut reps = entries;
                        reps.push((key, val));
                        InsertStep::LeafUpdateShared { reps, added: true }
                    }
                }
            }
        });
    }
    let Ok((bitmap, children)) = heap.hamt_branch_info(node) else {
        return Err(unsupported("expected HAMT node"));
    };
    Ok(InsertStep::Branch(inspect_branch(
        bitmap, children, shift, hash,
    )?))
}

pub(super) fn insert_node(
    heap: &mut FlatHeap,
    node: FlatVal,
    shift: u32,
    hash: u32,
    op: InsertOp<'_>,
    unique: bool,
    fuel: &mut u64,
) -> Result<(NodeUpdate, bool), Error> {
    flat_charge(fuel, 1)?;
    if node.is_unit() {
        return Ok((
            NodeUpdate::Replaced(alloc_leaf_for_op(heap, hash, op)?),
            true,
        ));
    }
    let node_unique = unique && heap.is_unique_node(node)?;
    match inspect_insert_step(heap, node, shift, hash, op, node_unique, fuel)? {
        InsertStep::LeafKeep => Ok((NodeUpdate::Unchanged, false)),
        InsertStep::LeafReplaceAll => Ok((
            NodeUpdate::Replaced(alloc_leaf_for_op(heap, hash, op)?),
            false,
        )),
        InsertStep::LeafReplaceUnique(pos) => {
            let InsertOp::Prim { key, val, .. } = op else {
                return Err(unsupported("unexpected replace-unique op"));
            };
            let (k, v) = dup_pair(heap, key, val)?;
            heap.hamt_leaf_replace_unique(node, pos, k, v)?;
            Ok((NodeUpdate::MutatedInPlace, false))
        }
        InsertStep::LeafPushUnique => {
            let (InsertOp::Prim { key, val, .. } | InsertOp::Fresh { key, val }) = op else {
                return Err(unsupported("unexpected push-unique op"));
            };
            let (k, v) = dup_pair(heap, key, val)?;
            heap.hamt_leaf_push_unique(node, k, v)?;
            Ok((NodeUpdate::MutatedInPlace, true))
        }
        InsertStep::LeafUpdateShared { reps, added } => {
            let entries = dup_entry_pairs(heap, &reps)?;
            Ok((
                NodeUpdate::Replaced(alloc_leaf_checked(heap, hash, entries)?),
                added,
            ))
        }
        InsertStep::LeafSplit(h1) => {
            let new_leaf = alloc_leaf_for_op(heap, hash, op)?;
            let branch = split_leaves(heap, shift, node, h1, new_leaf, hash, fuel)?;
            Ok((NodeUpdate::Replaced(branch), true))
        }
        InsertStep::Branch(BranchSlot::Absent { bit, idx }) => {
            let new_leaf = alloc_leaf_for_op(heap, hash, op)?;
            Ok((
                finish_branch_insert(heap, node, node_unique, bit, idx, new_leaf)?,
                true,
            ))
        }
        InsertStep::Branch(BranchSlot::Present { idx, child, .. }) => {
            let (upd, added) =
                insert_node(heap, child, shift + FRAG_BITS, hash, op, node_unique, fuel)?;
            match upd {
                NodeUpdate::Unchanged => Ok((NodeUpdate::Unchanged, false)),
                NodeUpdate::MutatedInPlace => Ok((NodeUpdate::MutatedInPlace, added)),
                NodeUpdate::Replaced(updated) => Ok((
                    finish_branch_replace(heap, node, node_unique, idx, updated)?,
                    added,
                )),
            }
        }
    }
}

fn inspect_remove_step(
    heap: &mut FlatHeap,
    node: FlatVal,
    shift: u32,
    hash: u32,
    key: Option<FlatVal>,
    node_unique: bool,
    fuel: &mut u64,
) -> Result<RemoveStep, Error> {
    if let Ok((h, entries_slice)) = heap.hamt_leaf_info(node) {
        if h != hash {
            return Ok(RemoveStep::Absent);
        }
        let Some(k) = key else {
            return Ok(RemoveStep::LeafEmpty);
        };
        let entries: Vec<(FlatVal, FlatVal)> = entries_slice.to_vec();
        return Ok(match find_key_index(heap, &entries, k, fuel)? {
            None => RemoveStep::Absent,
            Some(_) if entries.len() == 1 => RemoveStep::LeafEmpty,
            Some(pos) if node_unique => RemoveStep::LeafShrinkUnique(pos),
            Some(pos) => {
                let reps = entries
                    .into_iter()
                    .enumerate()
                    .filter(|&(i, _)| i != pos)
                    .map(|(_, pair)| pair)
                    .collect();
                RemoveStep::LeafShrinkShared(reps)
            }
        });
    }
    let Ok((bitmap, children)) = heap.hamt_branch_info(node) else {
        return Err(unsupported("expected HAMT node"));
    };
    match inspect_branch(bitmap, children, shift, hash)? {
        BranchSlot::Absent { .. } => Ok(RemoveStep::Absent),
        BranchSlot::Present { bit, idx, child } => Ok(RemoveStep::Branch { bit, idx, child }),
    }
}

pub(super) fn remove_node(
    heap: &mut FlatHeap,
    node: FlatVal,
    shift: u32,
    hash: u32,
    key: Option<FlatVal>,
    unique: bool,
    fuel: &mut u64,
) -> Result<NodeUpdate, Error> {
    flat_charge(fuel, 1)?;
    if node.is_unit() {
        return Ok(NodeUpdate::Unchanged);
    }
    let node_unique = unique && heap.is_unique_node(node)?;
    match inspect_remove_step(heap, node, shift, hash, key, node_unique, fuel)? {
        RemoveStep::Absent => Ok(NodeUpdate::Unchanged),
        RemoveStep::LeafEmpty => Ok(NodeUpdate::Replaced(FlatVal::UNIT)),
        RemoveStep::LeafShrinkUnique(pos) => {
            heap.hamt_leaf_remove_unique(node, pos)?;
            Ok(NodeUpdate::MutatedInPlace)
        }
        RemoveStep::LeafShrinkShared(reps) => {
            let entries = dup_entry_pairs(heap, &reps)?;
            Ok(NodeUpdate::Replaced(alloc_leaf_checked(
                heap, hash, entries,
            )?))
        }
        RemoveStep::Branch { bit, idx, child } => {
            match remove_node(heap, child, shift + FRAG_BITS, hash, key, node_unique, fuel)? {
                NodeUpdate::Unchanged => Ok(NodeUpdate::Unchanged),
                NodeUpdate::MutatedInPlace => Ok(NodeUpdate::MutatedInPlace),
                NodeUpdate::Replaced(updated) => {
                    finish_branch_delete(heap, node, node_unique, bit, idx, updated)
                }
            }
        }
    }
}

pub(super) fn find_leaf(
    heap: &FlatHeap,
    root: FlatVal,
    hash: u32,
    fuel: &mut u64,
) -> Result<Option<FlatVal>, Error> {
    let mut current = root;
    let mut shift = 0_u32;
    loop {
        if current.is_unit() {
            return Ok(None);
        }
        if let Ok((h, _)) = heap.hamt_leaf_info(current) {
            return Ok((h == hash).then_some(current));
        }
        if let Ok((bitmap, children)) = heap.hamt_branch_info(current) {
            flat_charge(fuel, 1)?;
            if shift > MAX_SHIFT {
                return Err(unsupported("corrupt HAMT depth"));
            }
            let f = frag(hash, shift);
            if bitmap & bit_pos(f) == 0 {
                return Ok(None);
            }
            let idx = slot_index(bitmap, f);
            current = *children
                .get(idx)
                .ok_or_else(|| unsupported("corrupt HAMT branch child index"))?;
            shift += FRAG_BITS;
            continue;
        }
        return Err(unsupported("expected HAMT node"));
    }
}

pub(super) fn dfs_entries(
    heap: &FlatHeap,
    root: FlatVal,
    fuel: &mut u64,
) -> Result<Vec<(u32, FlatVal, FlatVal)>, Error> {
    let mut out = Vec::new();
    if root.is_unit() {
        return Ok(out);
    }
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        flat_charge(fuel, 1)?;
        if let Ok((hash, entries)) = heap.hamt_leaf_info(node) {
            flat_charge(fuel, entries.len())?;
            for &(k, v) in entries {
                out.push((hash, k, v));
            }
        } else if let Ok((_, children)) = heap.hamt_branch_info(node) {
            for &c in children.iter().rev() {
                stack.push(c);
            }
        } else {
            return Err(unsupported("expected HAMT node"));
        }
    }
    Ok(out)
}
