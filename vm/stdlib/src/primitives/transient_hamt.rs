//! Reference-tier (`Heap`) bounded edit-token transient sessions for `HashMap` and `HashSet`.

use std::mem;

use flick_vm_core::TransientSessionData;

use super::hamt_nodes::{NodeUpdate, alloc_option_none, alloc_option_some, alloc_tagged};
use super::hamt_ops::{
    EditMode, MAP_TAG, SET_TAG, extract_collection, find_leaf_id, is_prim_witness, to_u32,
};
use super::hamt_tree::{CollisionPolicy, InsertOp, insert_node, lookup_bucket_op, remove_node};
use super::list_ops::{expect_int, slice_reps};
use super::numeric;
use super::{Data, Error, Fuel, Heap, ObjectId, Value, charge, equal, unsupported};

fn session_id(val: &Value) -> Result<ObjectId, Error> {
    let Value::Object(tok) = val else {
        return Err(unsupported("expected transient HAMT session"));
    };
    Ok(tok.id())
}

fn active_hamt_meta(heap: &Heap, id: ObjectId) -> Result<(u64, bool, bool, Value, i32), Error> {
    let Data::TransientSession(sess) = &heap.object(id)?.data else {
        return Err(unsupported("expected transient HAMT session"));
    };
    let TransientSessionData::Hamt {
        active,
        token,
        is_set,
        is_prim,
        root,
        size,
        ..
    } = sess.as_ref()
    else {
        return Err(unsupported("expected transient HAMT session"));
    };
    if !*active || *token == 0 {
        return Err(unsupported("transient HAMT session already closed"));
    }
    Ok((*token, *is_set, *is_prim, root.representation(), *size))
}

fn apply_hamt_update(
    heap: &mut Heap,
    id: ObjectId,
    upd: NodeUpdate,
    next_size: i32,
) -> Result<(), Error> {
    let old_root = {
        let Data::TransientSession(sess) = &mut heap.object_mut(id)?.data else {
            if let NodeUpdate::Replaced(next) = upd {
                let _ = heap.drop_value(next);
            }
            return Err(unsupported("expected transient HAMT session"));
        };
        let TransientSessionData::Hamt {
            active, root, size, ..
        } = sess.as_mut()
        else {
            if let NodeUpdate::Replaced(next) = upd {
                let _ = heap.drop_value(next);
            }
            return Err(unsupported("expected transient HAMT session"));
        };
        if !*active {
            if let NodeUpdate::Replaced(next) = upd {
                let _ = heap.drop_value(next);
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
        heap.drop_value(old)?;
    }
    heap.refresh_object_bytes(id)?;
    Ok(())
}

pub(super) fn session_begin(heap: &mut Heap, coll: &Value) -> Result<Value, Error> {
    let (tag, w_rep, root_rep, size) = extract_collection(heap, coll)?;
    let is_set = tag == SET_TAG;
    let is_prim = is_prim_witness(heap, &w_rep);
    let witness = heap.dup(&w_rep)?;
    let root = match heap.dup(&root_rep) {
        Ok(r) => r,
        Err(err) => {
            let _ = heap.drop_value(witness);
            return Err(err);
        }
    };
    let token = heap.next_edit_token();
    heap.record_transient_session();
    heap.try_allocate(Data::TransientSession(Box::new(
        TransientSessionData::Hamt {
            active: true,
            token,
            is_set,
            is_prim,
            witness,
            root,
            size,
        },
    )))
}

pub(super) fn session_is_prim(heap: &Heap, sess: &Value) -> Result<Value, Error> {
    let id = session_id(sess)?;
    let (_, _, is_prim, _, _) = active_hamt_meta(heap, id)?;
    Ok(Value::Bool(is_prim))
}

pub(super) fn session_witness(heap: &mut Heap, sess: &Value) -> Result<Value, Error> {
    let id = session_id(sess)?;
    let w_rep = {
        let Data::TransientSession(data) = &heap.object(id)?.data else {
            return Err(unsupported("expected transient HAMT session"));
        };
        let TransientSessionData::Hamt {
            active,
            token,
            witness,
            ..
        } = data.as_ref()
        else {
            return Err(unsupported("expected transient HAMT session"));
        };
        if !*active || *token == 0 {
            return Err(unsupported("transient HAMT session already closed"));
        }
        witness.representation()
    };
    heap.dup(&w_rep)
}

pub(super) fn session_prim_insert(
    heap: &mut Heap,
    key: &Value,
    val: &Value,
    sess: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let id = session_id(sess)?;
    let (token, is_set, _, root_rep, size) = active_hamt_meta(heap, id)?;
    let hash = to_u32(numeric::hash(heap, key, fuel)?);
    let policy = if is_set {
        CollisionPolicy::KeepExisting
    } else {
        CollisionPolicy::Replace
    };
    let op = InsertOp::Prim { key, val, policy };
    let (upd, added) = insert_node(
        heap,
        &root_rep,
        0,
        hash,
        op,
        true,
        EditMode::Session(token),
        fuel,
    )?;
    let next_size = if added { size.wrapping_add(1) } else { size };
    apply_hamt_update(heap, id, upd, next_size)?;
    Ok(Value::Unit)
}

pub(super) fn session_prim_remove(
    heap: &mut Heap,
    key: &Value,
    sess: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let id = session_id(sess)?;
    let (token, _, _, root_rep, size) = active_hamt_meta(heap, id)?;
    let hash = to_u32(numeric::hash(heap, key, fuel)?);
    let upd = remove_node(
        heap,
        &root_rep,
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
    apply_hamt_update(heap, id, upd, next_size)?;
    Ok(Value::Unit)
}

pub(super) fn session_prim_get(
    heap: &mut Heap,
    key: &Value,
    sess: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let id = session_id(sess)?;
    let (_, _, _, root_rep, _) = active_hamt_meta(heap, id)?;
    let hash = to_u32(numeric::hash(heap, key, fuel)?);
    let Some(leaf_id) = find_leaf_id(heap, &root_rep, hash, fuel)? else {
        return alloc_option_none(heap);
    };
    let found = {
        let Data::HamtLeaf { entries, .. } = &heap.object(leaf_id)?.data else {
            return Err(unsupported("expected HAMT leaf"));
        };
        let mut res = None;
        for (ek, ev) in entries {
            charge(fuel, 1)?;
            if equal(heap, ek, key)? {
                res = Some(ev.representation());
                break;
            }
        }
        res
    };
    match found {
        Some(val_rep) => {
            let owned = heap.dup(&val_rep)?;
            alloc_option_some(heap, owned)
        }
        None => alloc_option_none(heap),
    }
}

pub(super) fn session_lookup_bucket(
    heap: &mut Heap,
    hash_val: &Value,
    sess: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let id = session_id(sess)?;
    let (_, _, _, root_rep, _) = active_hamt_meta(heap, id)?;
    lookup_bucket_op(heap, &root_rep, hash_val, fuel)
}

pub(super) fn session_insert_fresh(
    heap: &mut Heap,
    hash_val: &Value,
    key: &Value,
    val: &Value,
    sess: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let id = session_id(sess)?;
    let (token, _, _, root_rep, size) = active_hamt_meta(heap, id)?;
    let hash = to_u32(expect_int(hash_val)?);
    let (upd, _) = insert_node(
        heap,
        &root_rep,
        0,
        hash,
        InsertOp::Fresh { key, val },
        true,
        EditMode::Session(token),
        fuel,
    )?;
    apply_hamt_update(heap, id, upd, size.wrapping_add(1))?;
    Ok(Value::Unit)
}

pub(super) fn session_set_bucket(
    heap: &mut Heap,
    hash_val: &Value,
    bucket: &Value,
    delta_val: &Value,
    sess: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let id = session_id(sess)?;
    let (token, _, _, root_rep, size) = active_hamt_meta(heap, id)?;
    let hash = to_u32(expect_int(hash_val)?);
    let delta = expect_int(delta_val)?;
    let item_reps = slice_reps(heap, bucket)?;
    charge(fuel, item_reps.len())?;
    let upd = if item_reps.is_empty() {
        remove_node(
            heap,
            &root_rep,
            0,
            hash,
            None,
            true,
            EditMode::Session(token),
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
            &root_rep,
            0,
            hash,
            InsertOp::ReplaceEntries(&entry_reps),
            true,
            EditMode::Session(token),
            fuel,
        )?
        .0
    };
    apply_hamt_update(heap, id, upd, size.wrapping_add(delta))?;
    Ok(Value::Unit)
}

pub(super) fn session_freeze(heap: &mut Heap, sess: &Value) -> Result<Value, Error> {
    let id = session_id(sess)?;
    let (is_set, witness, root, size) = {
        let Data::TransientSession(data) = &mut heap.object_mut(id)?.data else {
            return Err(unsupported("expected transient HAMT session"));
        };
        let TransientSessionData::Hamt {
            active,
            token,
            is_set,
            witness,
            root,
            size,
            ..
        } = data.as_mut()
        else {
            return Err(unsupported("expected transient HAMT session"));
        };
        if !*active || *token == 0 {
            return Err(unsupported("transient HAMT session already closed"));
        }
        *active = false;
        *token = 0;
        let w = mem::replace(witness, Value::Unit);
        let r = mem::replace(root, Value::Unit);
        (*is_set, w, r, *size)
    };
    heap.refresh_object_bytes(id)?;
    let tag = if is_set { SET_TAG } else { MAP_TAG };
    alloc_tagged(heap, tag, vec![witness, root, Value::Int(size)])
}

pub(super) fn session_abort(heap: &mut Heap, sess: &Value) -> Result<Value, Error> {
    let id = session_id(sess)?;
    let (witness, root) = {
        let Data::TransientSession(data) = &mut heap.object_mut(id)?.data else {
            return Err(unsupported("expected transient HAMT session"));
        };
        let TransientSessionData::Hamt {
            active,
            token,
            witness,
            root,
            ..
        } = data.as_mut()
        else {
            return Err(unsupported("expected transient HAMT session"));
        };
        *active = false;
        *token = 0;
        (
            mem::replace(witness, Value::Unit),
            mem::replace(root, Value::Unit),
        )
    };
    heap.drop_values(vec![witness, root])?;
    heap.refresh_object_bytes(id)?;
    Ok(Value::Unit)
}
