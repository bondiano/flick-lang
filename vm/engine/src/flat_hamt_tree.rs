//! Tree descent (`insert_node`, `remove_node`, `find_leaf`, `dfs_entries`)
//! for native `FlatHeap` persistent and edit-token transient 32-way HAMTs.

use flick_vm_core::Error;
use flick_vm_core::flat::{FlatHeap, FlatVal};

use super::flat_hamt_hash::{flat_charge, flat_equal, unsupported};
use super::flat_hamt_nodes::{
    alloc_leaf_checked, alloc_leaf_for_op, dup_entry_pairs, dup_pair, finish_branch_delete,
    finish_branch_insert, finish_branch_replace, split_leaves,
};

pub(super) const FRAG_BITS: u32 = 5;
const FRAG_MASK: u32 = 31;
pub(super) const MAX_SHIFT: u32 = 30;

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
pub(super) enum EditMode {
    Persistent,
    Session(u64),
}

impl EditMode {
    #[inline]
    pub(super) const fn token(self) -> u64 {
        match self {
            Self::Persistent => 0,
            Self::Session(tok) => tok,
        }
    }

    #[inline]
    pub(super) const fn is_session(self) -> bool {
        matches!(self, Self::Session(_))
    }
}

pub(super) fn is_writable_node(
    heap: &FlatHeap,
    node: FlatVal,
    mode: EditMode,
) -> Result<bool, Error> {
    if !heap.is_unique_node(node)? {
        return Ok(false);
    }
    match mode {
        EditMode::Persistent => Ok(true),
        EditMode::Session(tok) => Ok(tok != 0 && heap.hamt_node_edit_token(node)? == tok),
    }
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

#[expect(
    clippy::too_many_arguments,
    reason = "recursive HAMT descent carries heap, node, shift, hash, op, uniqueness, edit mode, and fuel"
)]
pub(super) fn insert_node(
    heap: &mut FlatHeap,
    node: FlatVal,
    shift: u32,
    hash: u32,
    op: InsertOp<'_>,
    unique: bool,
    mode: EditMode,
    fuel: &mut u64,
) -> Result<(NodeUpdate, bool), Error> {
    flat_charge(fuel, 1)?;
    if node.is_unit() {
        return Ok((
            NodeUpdate::Replaced(alloc_leaf_for_op(heap, hash, op, mode)?),
            true,
        ));
    }
    let node_unique = unique && is_writable_node(heap, node, mode)?;
    match inspect_insert_step(heap, node, shift, hash, op, node_unique, fuel)? {
        InsertStep::LeafKeep => Ok((NodeUpdate::Unchanged, false)),
        InsertStep::LeafReplaceAll => {
            if node_unique {
                let InsertOp::ReplaceEntries(reps) = op else {
                    return Err(unsupported("unexpected replace-all op"));
                };
                let new_entries = dup_entry_pairs(heap, reps)?;
                heap.hamt_leaf_replace_all_unique(node, new_entries)?;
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
            let (k, v) = dup_pair(heap, key, val)?;
            heap.hamt_leaf_replace_unique(node, pos, k, v)?;
            if mode.is_session() {
                heap.record_transient_in_place_edit();
            }
            Ok((NodeUpdate::MutatedInPlace, false))
        }
        InsertStep::LeafPushUnique => {
            let (InsertOp::Prim { key, val, .. } | InsertOp::Fresh { key, val }) = op else {
                return Err(unsupported("unexpected push-unique op"));
            };
            let (k, v) = dup_pair(heap, key, val)?;
            heap.hamt_leaf_push_unique(node, k, v)?;
            if mode.is_session() {
                heap.record_transient_in_place_edit();
            }
            Ok((NodeUpdate::MutatedInPlace, true))
        }
        InsertStep::LeafUpdateShared { reps, added } => {
            if mode.is_session() {
                heap.record_transient_copied_node();
            }
            let entries = dup_entry_pairs(heap, &reps)?;
            Ok((
                NodeUpdate::Replaced(alloc_leaf_checked(heap, hash, entries, mode)?),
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
                finish_branch_insert(heap, node, node_unique, bit, idx, new_leaf, mode)?,
                true,
            ))
        }
        InsertStep::Branch(BranchSlot::Present { idx, child, .. }) => {
            let (upd, added) = insert_node(
                heap,
                child,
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
                    finish_branch_replace(heap, node, node_unique, idx, updated, mode)?,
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

#[expect(
    clippy::too_many_arguments,
    reason = "recursive HAMT removal carries heap, node, shift, hash, key, uniqueness, edit mode, and fuel"
)]
pub(super) fn remove_node(
    heap: &mut FlatHeap,
    node: FlatVal,
    shift: u32,
    hash: u32,
    key: Option<FlatVal>,
    unique: bool,
    mode: EditMode,
    fuel: &mut u64,
) -> Result<NodeUpdate, Error> {
    flat_charge(fuel, 1)?;
    if node.is_unit() {
        return Ok(NodeUpdate::Unchanged);
    }
    let node_unique = unique && is_writable_node(heap, node, mode)?;
    match inspect_remove_step(heap, node, shift, hash, key, node_unique, fuel)? {
        RemoveStep::Absent => Ok(NodeUpdate::Unchanged),
        RemoveStep::LeafEmpty => Ok(NodeUpdate::Replaced(FlatVal::UNIT)),
        RemoveStep::LeafShrinkUnique(pos) => {
            heap.hamt_leaf_remove_unique(node, pos)?;
            if mode.is_session() {
                heap.record_transient_in_place_edit();
            }
            Ok(NodeUpdate::MutatedInPlace)
        }
        RemoveStep::LeafShrinkShared(reps) => {
            if mode.is_session() {
                heap.record_transient_copied_node();
            }
            let entries = dup_entry_pairs(heap, &reps)?;
            Ok(NodeUpdate::Replaced(alloc_leaf_checked(
                heap, hash, entries, mode,
            )?))
        }
        RemoveStep::Branch { bit, idx, child } => {
            match remove_node(
                heap,
                child,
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
                    finish_branch_delete(heap, node, node_unique, bit, idx, updated, mode)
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
