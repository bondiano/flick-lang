//! Engine `FlatHeap` bounded edit-token transient sessions for `HashMap` and `HashSet`.

use std::mem;

use flick_vm_core::Error;
use flick_vm_core::flat::transient_session::FlatTransientSessionData;
use flick_vm_core::flat::{FlatHeap, FlatVal, intern_tag};

use super::flat_hamt::lookup_bucket;
use super::flat_hamt_hash::{
    MAP_TAG_NAME, SET_TAG_NAME, alloc_option_none, alloc_option_some, alloc_tagged_checked,
    extract_collection, flat_charge, flat_equal, flat_hash, read_tuple_2, slice_vals, to_u32,
    unsupported,
};
use super::flat_hamt_tree::{
    CollisionPolicy, EditMode, InsertOp, NodeUpdate, find_leaf, insert_node, remove_node,
};

const PRIM_WITNESS_TAG_NAME: &str = "EqHash.EqHash.$PrimWitness";

fn is_prim_witness(heap: &FlatHeap, witness: FlatVal) -> bool {
    heap.aggregate_info(witness)
        .is_ok_and(|(wtag, ord, total, _)| {
            wtag.as_str() == PRIM_WITNESS_TAG_NAME && ord == 2 && total == 2
        })
}

fn active_meta(heap: &FlatHeap, sess: FlatVal) -> Result<(u64, bool, bool, FlatVal, i32), Error> {
    let FlatTransientSessionData::Hamt {
        active,
        token,
        is_set,
        is_prim,
        root,
        size,
        ..
    } = heap.transient_session_ref(sess)?
    else {
        return Err(unsupported("expected transient HAMT session"));
    };
    if !*active || *token == 0 {
        return Err(unsupported("transient HAMT session already closed"));
    }
    Ok((*token, *is_set, *is_prim, *root, *size))
}

fn apply_update(
    heap: &mut FlatHeap,
    sess: FlatVal,
    upd: NodeUpdate,
    next_size: i32,
) -> Result<(), Error> {
    let old_root = {
        let FlatTransientSessionData::Hamt {
            active, root, size, ..
        } = heap.transient_session_mut(sess)?
        else {
            if let NodeUpdate::Replaced(next) = upd {
                let _ = heap.drop_val(next);
            }
            return Err(unsupported("expected transient HAMT session"));
        };
        if !*active {
            if let NodeUpdate::Replaced(next) = upd {
                let _ = heap.drop_val(next);
            }
            return Err(unsupported("transient HAMT session already closed"));
        }
        *size = next_size;
        match upd {
            NodeUpdate::Unchanged | NodeUpdate::MutatedInPlace => None,
            NodeUpdate::Replaced(next) => Some(mem::replace(root, next)),
        }
    };
    if let Some(old) = old_root {
        heap.drop_val(old)?;
    }
    Ok(())
}

pub(super) fn session_begin(heap: &mut FlatHeap, coll: FlatVal) -> Result<FlatVal, Error> {
    let (_, tag_name, w_rep, root_rep, size) = extract_collection(heap, coll)?;
    let is_set = tag_name == SET_TAG_NAME;
    let is_prim = is_prim_witness(heap, w_rep);
    let witness = heap.dup(w_rep)?;
    let root = match heap.dup(root_rep) {
        Ok(r) => r,
        Err(err) => {
            let _ = heap.drop_val(witness);
            return Err(err);
        }
    };
    let token = heap.next_edit_token();
    heap.record_transient_session();
    heap.alloc_transient_session(FlatTransientSessionData::Hamt {
        active: true,
        token,
        is_set,
        is_prim,
        witness,
        root,
        size,
    })
}

pub(super) fn session_is_prim(heap: &FlatHeap, sess: FlatVal) -> Result<FlatVal, Error> {
    let (_, _, is_prim, _, _) = active_meta(heap, sess)?;
    Ok(FlatVal::from_bool(is_prim))
}

pub(super) fn session_witness(heap: &mut FlatHeap, sess: FlatVal) -> Result<FlatVal, Error> {
    let w = {
        let FlatTransientSessionData::Hamt {
            active,
            token,
            witness,
            ..
        } = heap.transient_session_ref(sess)?
        else {
            return Err(unsupported("expected transient HAMT session"));
        };
        if !*active || *token == 0 {
            return Err(unsupported("transient HAMT session already closed"));
        }
        *witness
    };
    heap.dup(w)
}

pub(super) fn session_prim_insert(
    heap: &mut FlatHeap,
    key: FlatVal,
    val: FlatVal,
    sess: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let (token, is_set, _, root, size) = active_meta(heap, sess)?;
    let hash = to_u32(flat_hash(heap, key, fuel)?);
    let policy = if is_set {
        CollisionPolicy::KeepExisting
    } else {
        CollisionPolicy::Replace
    };
    let op = InsertOp::Prim { key, val, policy };
    let (upd, added) = insert_node(
        heap,
        root,
        0,
        hash,
        op,
        true,
        EditMode::Session(token),
        fuel,
    )?;
    let next_size = if added { size.wrapping_add(1) } else { size };
    apply_update(heap, sess, upd, next_size)?;
    Ok(FlatVal::UNIT)
}

pub(super) fn session_prim_remove(
    heap: &mut FlatHeap,
    key: FlatVal,
    sess: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let (token, _, _, root, size) = active_meta(heap, sess)?;
    let hash = to_u32(flat_hash(heap, key, fuel)?);
    let upd = remove_node(
        heap,
        root,
        0,
        hash,
        Some(key),
        true,
        EditMode::Session(token),
        fuel,
    )?;
    let next_size = if matches!(upd, NodeUpdate::Unchanged) {
        size
    } else {
        size.wrapping_sub(1)
    };
    apply_update(heap, sess, upd, next_size)?;
    Ok(FlatVal::UNIT)
}

pub(super) fn session_prim_get(
    heap: &mut FlatHeap,
    key: FlatVal,
    sess: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let (_, _, _, root, _) = active_meta(heap, sess)?;
    let hash = to_u32(flat_hash(heap, key, fuel)?);
    let Some(leaf) = find_leaf(heap, root, hash, fuel)? else {
        return alloc_option_none(heap);
    };
    let len = heap.hamt_leaf_info(leaf)?.1.len();
    for i in 0..len {
        let (ek, ev) = heap.hamt_leaf_info(leaf)?.1[i];
        flat_charge(fuel, 1)?;
        if flat_equal(heap, ek, key)? {
            let owned = heap.dup(ev)?;
            return alloc_option_some(heap, owned);
        }
    }
    alloc_option_none(heap)
}

pub(super) fn session_lookup_bucket(
    heap: &mut FlatHeap,
    hash_val: FlatVal,
    sess: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let (_, _, _, root, _) = active_meta(heap, sess)?;
    lookup_bucket(heap, root, hash_val, fuel)
}

pub(super) fn session_insert_fresh(
    heap: &mut FlatHeap,
    hash_val: FlatVal,
    key: FlatVal,
    val: FlatVal,
    sess: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let (token, _, _, root, size) = active_meta(heap, sess)?;
    let hash = to_u32(hash_val.as_int().ok_or(Error::ExpectedInt)?);
    let (upd, _) = insert_node(
        heap,
        root,
        0,
        hash,
        InsertOp::Fresh { key, val },
        true,
        EditMode::Session(token),
        fuel,
    )?;
    apply_update(heap, sess, upd, size.wrapping_add(1))?;
    Ok(FlatVal::UNIT)
}

pub(super) fn session_set_bucket(
    heap: &mut FlatHeap,
    hash_val: FlatVal,
    bucket: FlatVal,
    delta_val: FlatVal,
    sess: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let (token, _, _, root, size) = active_meta(heap, sess)?;
    let hash = to_u32(hash_val.as_int().ok_or(Error::ExpectedInt)?);
    let delta = delta_val.as_int().ok_or(Error::ExpectedInt)?;
    let items = slice_vals(heap, bucket)?;
    flat_charge(fuel, items.len())?;
    let upd = if items.is_empty() {
        remove_node(
            heap,
            root,
            0,
            hash,
            None,
            true,
            EditMode::Session(token),
            fuel,
        )?
    } else {
        let mut pairs = Vec::with_capacity(items.len());
        for item in items {
            pairs.push(read_tuple_2(heap, item)?);
        }
        insert_node(
            heap,
            root,
            0,
            hash,
            InsertOp::ReplaceEntries(&pairs),
            true,
            EditMode::Session(token),
            fuel,
        )?
        .0
    };
    apply_update(heap, sess, upd, size.wrapping_add(delta))?;
    Ok(FlatVal::UNIT)
}

pub(super) fn session_freeze(heap: &mut FlatHeap, sess: FlatVal) -> Result<FlatVal, Error> {
    let (is_set, witness, root, size) = {
        let FlatTransientSessionData::Hamt {
            active,
            token,
            is_set,
            witness,
            root,
            size,
            ..
        } = heap.transient_session_mut(sess)?
        else {
            return Err(unsupported("expected transient HAMT session"));
        };
        if !*active || *token == 0 {
            return Err(unsupported("transient HAMT session already closed"));
        }
        *active = false;
        *token = 0;
        let w = mem::replace(witness, FlatVal::UNIT);
        let r = mem::replace(root, FlatVal::UNIT);
        (*is_set, w, r, *size)
    };
    let tag_name = if is_set { SET_TAG_NAME } else { MAP_TAG_NAME };
    alloc_tagged_checked(
        heap,
        intern_tag(tag_name),
        &[witness, root, FlatVal::from_int(size)],
    )
}

pub(super) fn session_abort(heap: &mut FlatHeap, sess: FlatVal) -> Result<FlatVal, Error> {
    let (witness, root) = {
        let FlatTransientSessionData::Hamt {
            active,
            token,
            witness,
            root,
            ..
        } = heap.transient_session_mut(sess)?
        else {
            return Err(unsupported("expected transient HAMT session"));
        };
        *active = false;
        *token = 0;
        (
            mem::replace(witness, FlatVal::UNIT),
            mem::replace(root, FlatVal::UNIT),
        )
    };
    heap.drop_values(vec![witness, root])?;
    Ok(FlatVal::UNIT)
}
