//! Persistent path-copying and Perceus in-place reuse helpers for HAMT nodes.

use std::mem;

use crate::reference::{VALUE_SLOT_BYTES, value_inline_bytes};

use super::hamt_ops::{FRAG_BITS, MAX_SHIFT, bit_pos, frag, is_leaf};
use super::{Data, Error, Fuel, Heap, ObjectId, ObjectToken, Value, charge, unsupported};

const MAX_BRANCH_CHILDREN: usize = 32;

/// Result of updating a HAMT node, distinguishing in-place Perceus reuse
/// (`references == 1` along the entire ancestor path) from path-copied nodes.
pub(super) enum NodeUpdate {
    Unchanged,
    MutatedInPlace,
    Replaced(Value),
}

fn read_branch_children(
    heap: &Heap,
    branch_id: ObjectId,
) -> Result<(u32, usize, [Option<ObjectId>; MAX_BRANCH_CHILDREN]), Error> {
    let Data::HamtBranch { bitmap, children } = &heap.object(branch_id)?.data else {
        return Err(unsupported("expected HAMT branch"));
    };
    if children.len() > MAX_BRANCH_CHILDREN {
        return Err(unsupported("corrupt HAMT branch width"));
    }
    let mut ids = [None; MAX_BRANCH_CHILDREN];
    for (slot, child) in ids.iter_mut().zip(children.iter()) {
        let Value::Object(tok) = child else {
            return Err(unsupported("corrupt HAMT branch child"));
        };
        *slot = Some(tok.id);
    }
    Ok((*bitmap, children.len(), ids))
}

fn dup_child_id(heap: &mut Heap, id: ObjectId) -> Result<Value, Error> {
    heap.dup(&Value::Object(ObjectToken { id }))
}

pub(super) fn alloc_option_some(heap: &mut Heap, val: Value) -> Result<Value, Error> {
    heap.try_allocate(Data::Tagged {
        tag: "Prelude.Option.Some".to_owned(),
        ordinary_fields: 1,
        fields: vec![val],
        layout: None,
    })
}

pub(super) fn alloc_option_none(heap: &mut Heap) -> Result<Value, Error> {
    heap.try_allocate(Data::Tagged {
        tag: "Prelude.Option.None".to_owned(),
        ordinary_fields: 0,
        fields: Vec::new(),
        layout: None,
    })
}

pub(super) fn alloc_tuple(heap: &mut Heap, fields: Vec<Value>) -> Result<Value, Error> {
    let ordinary_fields = fields.len();
    heap.try_allocate(Data::Tagged {
        tag: "$tuple".to_owned(),
        ordinary_fields,
        fields,
        layout: None,
    })
}

pub(super) fn alloc_list(heap: &mut Heap, fields: Vec<Value>) -> Result<Value, Error> {
    let ordinary_fields = fields.len();
    heap.try_allocate(Data::Tagged {
        tag: "$list".to_owned(),
        ordinary_fields,
        fields,
        layout: None,
    })
}

pub(super) fn alloc_single_leaf(
    heap: &mut Heap,
    hash: u32,
    key: &Value,
    val: &Value,
) -> Result<Value, Error> {
    let k = heap.dup(key)?;
    let v = match heap.dup(val) {
        Ok(v) => v,
        Err(err) => {
            let _ = heap.drop_value(k);
            return Err(err);
        }
    };
    heap.try_allocate(Data::HamtLeaf {
        hash,
        entries: vec![(k, v)],
    })
}

pub(super) fn split_leaves(
    heap: &mut Heap,
    shift: u32,
    existing_leaf: &Value,
    h1: u32,
    new_leaf: Value,
    h2: u32,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    if let Err(err) = charge(fuel, 1) {
        let _ = heap.drop_value(new_leaf);
        return Err(err);
    }
    if shift > MAX_SHIFT {
        let _ = heap.drop_value(new_leaf);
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
        return heap.try_allocate(Data::HamtBranch {
            bitmap: bit_pos(f1),
            children: vec![kid],
        });
    }
    let dup_existing = match heap.dup(existing_leaf) {
        Ok(v) => v,
        Err(err) => {
            let _ = heap.drop_value(new_leaf);
            return Err(err);
        }
    };
    let bitmap = bit_pos(f1) | bit_pos(f2);
    let children = if f1 < f2 {
        vec![dup_existing, new_leaf]
    } else {
        vec![new_leaf, dup_existing]
    };
    heap.try_allocate(Data::HamtBranch { bitmap, children })
}

pub(super) fn dup_branch_insert(
    heap: &mut Heap,
    branch_id: ObjectId,
    bit: u32,
    idx: usize,
    inserted: Value,
) -> Result<Value, Error> {
    let (bitmap, len, ids) = match read_branch_children(heap, branch_id) {
        Ok(snap) => snap,
        Err(err) => {
            let _ = heap.drop_value(inserted);
            return Err(err);
        }
    };
    let mut children = Vec::with_capacity(len + 1);
    for (i, slot) in ids[..len].iter().enumerate() {
        if i == idx {
            children.push(Value::Unit);
        }
        let Some(cid) = slot else {
            children.push(inserted);
            let _ = heap.drop_values(children);
            return Err(unsupported("corrupt HAMT branch child"));
        };
        match dup_child_id(heap, *cid) {
            Ok(v) => children.push(v),
            Err(err) => {
                children.push(inserted);
                let _ = heap.drop_values(children);
                return Err(err);
            }
        }
    }
    if idx == len {
        children.push(inserted);
    } else {
        children[idx] = inserted;
    }
    heap.try_allocate(Data::HamtBranch {
        bitmap: bitmap | bit,
        children,
    })
}

pub(super) fn dup_branch_replace(
    heap: &mut Heap,
    branch_id: ObjectId,
    idx: usize,
    replacement: Value,
) -> Result<Value, Error> {
    let (bitmap, len, ids) = match read_branch_children(heap, branch_id) {
        Ok(snap) => snap,
        Err(err) => {
            let _ = heap.drop_value(replacement);
            return Err(err);
        }
    };
    let mut children = Vec::with_capacity(len);
    for (i, slot) in ids[..len].iter().enumerate() {
        if i == idx {
            children.push(Value::Unit);
            continue;
        }
        let Some(cid) = slot else {
            children.push(replacement);
            let _ = heap.drop_values(children);
            return Err(unsupported("corrupt HAMT branch child"));
        };
        match dup_child_id(heap, *cid) {
            Ok(v) => children.push(v),
            Err(err) => {
                children.push(replacement);
                let _ = heap.drop_values(children);
                return Err(err);
            }
        }
    }
    children[idx] = replacement;
    heap.try_allocate(Data::HamtBranch { bitmap, children })
}

fn rebuild_branch_after_delete(
    heap: &mut Heap,
    branch_id: ObjectId,
    bit: u32,
    idx: usize,
    updated_child: Value,
) -> Result<Value, Error> {
    let (bitmap, len, ids) = match read_branch_children(heap, branch_id) {
        Ok(snap) => snap,
        Err(err) => {
            let _ = heap.drop_value(updated_child);
            return Err(err);
        }
    };
    if matches!(updated_child, Value::Unit) {
        if len == 1 {
            return Ok(Value::Unit);
        }
        if len == 2 {
            let other_id = ids[1 - idx].ok_or_else(|| unsupported("corrupt HAMT branch child"))?;
            let other_val = Value::Object(ObjectToken { id: other_id });
            if is_leaf(heap, &other_val)? {
                return heap.dup(&other_val);
            }
            let owned_other = heap.dup(&other_val)?;
            return heap.try_allocate(Data::HamtBranch {
                bitmap: bitmap & !bit,
                children: vec![owned_other],
            });
        }
        let mut children = Vec::with_capacity(len - 1);
        for (i, slot) in ids[..len].iter().enumerate() {
            if i == idx {
                continue;
            }
            let cid = slot.ok_or_else(|| unsupported("corrupt HAMT branch child"))?;
            match dup_child_id(heap, cid) {
                Ok(v) => children.push(v),
                Err(err) => {
                    let _ = heap.drop_values(children);
                    return Err(err);
                }
            }
        }
        return heap.try_allocate(Data::HamtBranch {
            bitmap: bitmap & !bit,
            children,
        });
    }
    if len == 1 && is_leaf(heap, &updated_child)? {
        return Ok(updated_child);
    }
    dup_branch_replace(heap, branch_id, idx, updated_child)
}

pub(super) fn dup_entry_pairs(
    heap: &mut Heap,
    reps: &[(Value, Value)],
) -> Result<Vec<(Value, Value)>, Error> {
    let mut out = Vec::with_capacity(reps.len());
    for (kr, vr) in reps {
        let k = match heap.dup(kr) {
            Ok(v) => v,
            Err(err) => {
                let flat: Vec<Value> = out.into_iter().flat_map(|(a, b)| [a, b]).collect();
                let _ = heap.drop_values(flat);
                return Err(err);
            }
        };
        let v = match heap.dup(vr) {
            Ok(v) => v,
            Err(err) => {
                let mut flat: Vec<Value> = out.into_iter().flat_map(|(a, b)| [a, b]).collect();
                flat.push(k);
                let _ = heap.drop_values(flat);
                return Err(err);
            }
        };
        out.push((k, v));
    }
    Ok(out)
}

pub(super) fn finish_branch_insert(
    heap: &mut Heap,
    branch_id: ObjectId,
    node_unique: bool,
    bit: u32,
    idx: usize,
    inserted: Value,
) -> Result<NodeUpdate, Error> {
    if node_unique {
        inplace_branch_insert(heap, branch_id, bit, idx, inserted)?;
        Ok(NodeUpdate::MutatedInPlace)
    } else {
        Ok(NodeUpdate::Replaced(dup_branch_insert(
            heap, branch_id, bit, idx, inserted,
        )?))
    }
}

pub(super) fn finish_branch_replace(
    heap: &mut Heap,
    branch_id: ObjectId,
    node_unique: bool,
    idx: usize,
    replacement: Value,
) -> Result<NodeUpdate, Error> {
    if node_unique {
        inplace_branch_replace(heap, branch_id, idx, replacement)?;
        Ok(NodeUpdate::MutatedInPlace)
    } else {
        Ok(NodeUpdate::Replaced(dup_branch_replace(
            heap,
            branch_id,
            idx,
            replacement,
        )?))
    }
}

pub(super) fn finish_branch_delete(
    heap: &mut Heap,
    branch_id: ObjectId,
    node_unique: bool,
    bit: u32,
    idx: usize,
    updated_child: Value,
) -> Result<NodeUpdate, Error> {
    if node_unique {
        let (len, other_rep) = {
            let Data::HamtBranch { children, .. } = &heap.object(branch_id)?.data else {
                let _ = heap.drop_value(updated_child);
                return Err(unsupported("expected HAMT branch"));
            };
            let other = (children.len() == 2).then(|| children[1 - idx].representation());
            (children.len(), other)
        };
        if matches!(updated_child, Value::Unit) {
            if len == 1 {
                return Ok(NodeUpdate::Replaced(Value::Unit));
            }
            if let Some(other) = other_rep
                && is_leaf(heap, &other)?
            {
                return Ok(NodeUpdate::Replaced(heap.dup(&other)?));
            }
            inplace_branch_remove_slot(heap, branch_id, bit, idx)?;
            return Ok(NodeUpdate::MutatedInPlace);
        }
        if len == 1 && is_leaf(heap, &updated_child)? {
            return Ok(NodeUpdate::Replaced(updated_child));
        }
        inplace_branch_replace(heap, branch_id, idx, updated_child)?;
        return Ok(NodeUpdate::MutatedInPlace);
    }
    let rebuilt = rebuild_branch_after_delete(heap, branch_id, bit, idx, updated_child)?;
    Ok(NodeUpdate::Replaced(rebuilt))
}

pub(super) fn inplace_branch_insert(
    heap: &mut Heap,
    branch_id: ObjectId,
    bit: u32,
    idx: usize,
    inserted: Value,
) -> Result<(), Error> {
    if let Err(err) = heap.reserve_growth_bytes(VALUE_SLOT_BYTES) {
        let _ = heap.drop_value(inserted);
        return Err(err);
    }
    let Data::HamtBranch { bitmap, children } = &mut heap.object_mut(branch_id)?.data else {
        let _ = heap.drop_value(inserted);
        return Err(unsupported("expected HAMT branch"));
    };
    *bitmap |= bit;
    children.insert(idx, inserted);
    heap.refresh_object_bytes(branch_id)?;
    heap.record_reuse();
    Ok(())
}

pub(super) fn inplace_branch_replace(
    heap: &mut Heap,
    branch_id: ObjectId,
    idx: usize,
    replacement: Value,
) -> Result<(), Error> {
    let old_child = {
        let Data::HamtBranch { children, .. } = &mut heap.object_mut(branch_id)?.data else {
            let _ = heap.drop_value(replacement);
            return Err(unsupported("expected HAMT branch"));
        };
        mem::replace(&mut children[idx], replacement)
    };
    heap.drop_value(old_child)?;
    heap.refresh_object_bytes(branch_id)?;
    heap.record_reuse();
    Ok(())
}

fn inplace_branch_remove_slot(
    heap: &mut Heap,
    branch_id: ObjectId,
    bit: u32,
    idx: usize,
) -> Result<(), Error> {
    let old_child = {
        let Data::HamtBranch { bitmap, children } = &mut heap.object_mut(branch_id)?.data else {
            return Err(unsupported("expected HAMT branch"));
        };
        *bitmap &= !bit;
        children.remove(idx)
    };
    heap.drop_value(old_child)?;
    heap.refresh_object_bytes(branch_id)?;
    heap.record_reuse();
    Ok(())
}

pub(super) fn inplace_leaf_push(
    heap: &mut Heap,
    leaf_id: ObjectId,
    key: &Value,
    val: &Value,
) -> Result<(), Error> {
    let extra = value_inline_bytes(key).saturating_add(value_inline_bytes(val));
    heap.reserve_growth_bytes(extra)?;
    let k = heap.dup(key)?;
    let v = match heap.dup(val) {
        Ok(v) => v,
        Err(err) => {
            let _ = heap.drop_value(k);
            return Err(err);
        }
    };
    let Data::HamtLeaf { entries, .. } = &mut heap.object_mut(leaf_id)?.data else {
        let _ = heap.drop_values(vec![k, v]);
        return Err(unsupported("expected HAMT leaf"));
    };
    entries.push((k, v));
    heap.refresh_object_bytes(leaf_id)?;
    heap.record_reuse();
    Ok(())
}

pub(super) fn inplace_leaf_replace(
    heap: &mut Heap,
    leaf_id: ObjectId,
    idx: usize,
    key: &Value,
    val: &Value,
) -> Result<(), Error> {
    let old_bytes = {
        let Data::HamtLeaf { entries, .. } = &heap.object(leaf_id)?.data else {
            return Err(unsupported("expected HAMT leaf"));
        };
        let (ok, ov) = &entries[idx];
        value_inline_bytes(ok).saturating_add(value_inline_bytes(ov))
    };
    let new_bytes = value_inline_bytes(key).saturating_add(value_inline_bytes(val));
    heap.reserve_growth_bytes(new_bytes.saturating_sub(old_bytes))?;
    let k = heap.dup(key)?;
    let v = match heap.dup(val) {
        Ok(v) => v,
        Err(err) => {
            let _ = heap.drop_value(k);
            return Err(err);
        }
    };
    let (old_k, old_v) = {
        let Data::HamtLeaf { entries, .. } = &mut heap.object_mut(leaf_id)?.data else {
            let _ = heap.drop_values(vec![k, v]);
            return Err(unsupported("expected HAMT leaf"));
        };
        mem::replace(&mut entries[idx], (k, v))
    };
    heap.drop_value(old_k)?;
    heap.drop_value(old_v)?;
    heap.refresh_object_bytes(leaf_id)?;
    heap.record_reuse();
    Ok(())
}

pub(super) fn inplace_leaf_remove(
    heap: &mut Heap,
    leaf_id: ObjectId,
    idx: usize,
) -> Result<(), Error> {
    let (old_k, old_v) = {
        let Data::HamtLeaf { entries, .. } = &mut heap.object_mut(leaf_id)?.data else {
            return Err(unsupported("expected HAMT leaf"));
        };
        entries.remove(idx)
    };
    heap.drop_value(old_k)?;
    heap.drop_value(old_v)?;
    heap.refresh_object_bytes(leaf_id)?;
    heap.record_reuse();
    Ok(())
}

pub(super) fn inplace_update_collection(
    heap: &mut Heap,
    coll: &Value,
    new_root: Option<Value>,
    new_size: i32,
) -> Result<Value, Error> {
    let Value::Object(tok) = coll else {
        if let Some(root) = new_root {
            let _ = heap.drop_value(root);
        }
        return Err(unsupported("expected unique collection object"));
    };
    let old_root = {
        let Data::Tagged { fields, .. } = &mut heap.object_mut(tok.id)?.data else {
            if let Some(root) = new_root {
                let _ = heap.drop_value(root);
            }
            return Err(unsupported("expected tagged collection"));
        };
        fields[2] = Value::Int(new_size);
        new_root.map(|r| mem::replace(&mut fields[1], r))
    };
    if let Some(old) = old_root {
        heap.drop_value(old)?;
    }
    heap.record_reuse();
    heap.dup(coll)
}
