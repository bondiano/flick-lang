//! Node allocation, leaf splitting, branch path-copying, and edit-token
//! in-place reuse helpers for `FlatHeap` 32-way HAMT nodes.

use flick_vm_core::Error;
use flick_vm_core::flat::{FlatHeap, FlatVal};

use super::flat_hamt_hash::{flat_charge, unsupported};
use super::flat_hamt_tree::{EditMode, FRAG_BITS, InsertOp, MAX_SHIFT, NodeUpdate, bit_pos, frag};

const MAX_BRANCH_CHILDREN: usize = 32;

pub(super) fn dup_pair(
    heap: &mut FlatHeap,
    k: FlatVal,
    v: FlatVal,
) -> Result<(FlatVal, FlatVal), Error> {
    let dk = heap.dup(k)?;
    match heap.dup(v) {
        Ok(dv) => Ok((dk, dv)),
        Err(err) => {
            let _ = heap.drop_val(dk);
            Err(err)
        }
    }
}

pub(super) fn dup_entry_pairs(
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

pub(super) fn alloc_leaf_checked(
    heap: &mut FlatHeap,
    hash: u32,
    entries: Vec<(FlatVal, FlatVal)>,
    mode: EditMode,
) -> Result<FlatVal, Error> {
    let leaf = heap.alloc_hamt_leaf(hash, mode.token(), entries);
    if let Err(err) = heap.check_byte_limit() {
        let _ = heap.drop_val(leaf);
        return Err(err);
    }
    Ok(leaf)
}

pub(super) fn alloc_branch_checked(
    heap: &mut FlatHeap,
    bitmap: u32,
    children: Vec<FlatVal>,
    mode: EditMode,
) -> Result<FlatVal, Error> {
    let branch = heap.alloc_hamt_branch(bitmap, mode.token(), children);
    if let Err(err) = heap.check_byte_limit() {
        let _ = heap.drop_val(branch);
        return Err(err);
    }
    Ok(branch)
}

pub(super) fn alloc_leaf_for_op(
    heap: &mut FlatHeap,
    hash: u32,
    op: InsertOp<'_>,
    mode: EditMode,
) -> Result<FlatVal, Error> {
    match op {
        InsertOp::Prim { key, val, .. } | InsertOp::Fresh { key, val } => {
            let pair = dup_pair(heap, key, val)?;
            alloc_leaf_checked(heap, hash, vec![pair], mode)
        }
        InsertOp::ReplaceEntries(reps) => {
            let entries = dup_entry_pairs(heap, reps)?;
            alloc_leaf_checked(heap, hash, entries, mode)
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "HAMT leaf splitting carries shift, hashes, leaves, edit mode, and fuel"
)]
pub(super) fn split_leaves(
    heap: &mut FlatHeap,
    shift: u32,
    existing_leaf: FlatVal,
    h1: u32,
    new_leaf: FlatVal,
    h2: u32,
    mode: EditMode,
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
            mode,
            fuel,
        )?;
        return alloc_branch_checked(heap, bit_pos(f1), vec![kid], mode);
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
    alloc_branch_checked(heap, bitmap, children, mode)
}

fn dup_branch_copy(
    heap: &mut FlatHeap,
    branch: FlatVal,
    bitmap_or: u32,
    bitmap_clear: u32,
    skip_idx: Option<usize>,
    inserted: Option<(usize, FlatVal)>,
    mode: EditMode,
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
    if mode.is_session() {
        heap.record_transient_copied_node();
    }
    alloc_branch_checked(heap, (bitmap | bitmap_or) & !bitmap_clear, children, mode)
}

pub(super) fn finish_branch_insert(
    heap: &mut FlatHeap,
    branch: FlatVal,
    node_unique: bool,
    bit: u32,
    idx: usize,
    inserted: FlatVal,
    mode: EditMode,
) -> Result<NodeUpdate, Error> {
    if node_unique {
        heap.hamt_branch_insert_unique(branch, bit, idx, inserted)?;
        if mode.is_session() {
            heap.record_transient_in_place_edit();
        }
        return Ok(NodeUpdate::MutatedInPlace);
    }
    Ok(NodeUpdate::Replaced(dup_branch_copy(
        heap,
        branch,
        bit,
        0,
        None,
        Some((idx, inserted)),
        mode,
    )?))
}

pub(super) fn finish_branch_replace(
    heap: &mut FlatHeap,
    branch: FlatVal,
    node_unique: bool,
    idx: usize,
    replacement: FlatVal,
    mode: EditMode,
) -> Result<NodeUpdate, Error> {
    if node_unique {
        heap.hamt_branch_replace_unique(branch, idx, replacement)?;
        if mode.is_session() {
            heap.record_transient_in_place_edit();
        }
        return Ok(NodeUpdate::MutatedInPlace);
    }
    Ok(NodeUpdate::Replaced(dup_branch_copy(
        heap,
        branch,
        0,
        0,
        Some(idx),
        Some((idx, replacement)),
        mode,
    )?))
}

pub(super) fn finish_branch_delete(
    heap: &mut FlatHeap,
    branch: FlatVal,
    node_unique: bool,
    bit: u32,
    idx: usize,
    updated_child: FlatVal,
    mode: EditMode,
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
            if mode.is_session() {
                heap.record_transient_in_place_edit();
            }
            return Ok(NodeUpdate::MutatedInPlace);
        }
        return Ok(NodeUpdate::Replaced(dup_branch_copy(
            heap,
            branch,
            0,
            bit,
            Some(idx),
            None,
            mode,
        )?));
    }
    if len == 1 && heap.is_hamt_leaf(updated_child)? {
        return Ok(NodeUpdate::Replaced(updated_child));
    }
    finish_branch_replace(heap, branch, node_unique, idx, updated_child, mode)
}
