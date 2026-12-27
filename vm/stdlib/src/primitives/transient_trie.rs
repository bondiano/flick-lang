//! Reference-tier (`Heap`) bounded edit-token transient sessions for `Trie`:
//! session begin, lazy COW insert/remove, and in-session get.

use std::mem;

use flick_vm_core::{TransientSessionData, TrieChild, TrieSessNode};

use super::hamt_nodes::{alloc_option_none, alloc_option_some};
use super::hamt_ops::dup_pair;
use super::list_ops::expect_int;
use super::transient_trie_ops::{
    TRIE_TAG, check_active_trie, cow_orig_node, dup_trie_child, find_in_session, session_id,
    units_to_vec, unwrap_option_rep,
};
pub(super) use super::transient_trie_ops::{session_abort, session_freeze};
use super::{Data, Error, Fuel, Heap, ObjectId, Value, charge, unsupported};

enum SlotRef {
    Root,
    Left(usize),
    Mid(usize),
    Right(usize),
}

fn read_slot<'a>(root: &'a TrieChild, nodes: &'a [TrieSessNode], slot: &SlotRef) -> &'a TrieChild {
    match *slot {
        SlotRef::Root => root,
        SlotRef::Left(i) => &nodes[i].left,
        SlotRef::Mid(i) => &nodes[i].mid,
        SlotRef::Right(i) => &nodes[i].right,
    }
}

fn write_slot(
    root: &mut TrieChild,
    nodes: &mut [TrieSessNode],
    slot: &SlotRef,
    val: TrieChild,
) -> TrieChild {
    match *slot {
        SlotRef::Root => mem::replace(root, val),
        SlotRef::Left(i) => mem::replace(&mut nodes[i].left, val),
        SlotRef::Mid(i) => mem::replace(&mut nodes[i].mid, val),
        SlotRef::Right(i) => mem::replace(&mut nodes[i].right, val),
    }
}

fn ensure_owned(heap: &mut Heap, id: ObjectId, slot: &SlotRef) -> Result<Option<usize>, Error> {
    let orig_to_cow: Option<Value> = {
        let Data::TransientSession(data) = &heap.object(id)?.data else {
            return Err(unsupported("expected transient Trie session"));
        };
        let TransientSessionData::Trie { nodes, root, .. } = data.as_ref() else {
            return Err(unsupported("expected transient Trie session"));
        };
        match read_slot(root, nodes, slot) {
            TrieChild::Orig(v) => Some(v.representation()),
            TrieChild::Owned(idx) => return Ok(Some(*idx)),
            TrieChild::Tip => return Ok(None),
        }
    };
    let orig_rep = orig_to_cow.expect("Orig branch");
    let copied = cow_orig_node(heap, &orig_rep)?;
    let (idx, old_child) = {
        let Data::TransientSession(data) = &mut heap.object_mut(id)?.data else {
            return Err(unsupported("expected transient Trie session"));
        };
        let TransientSessionData::Trie { nodes, root, .. } = data.as_mut() else {
            return Err(unsupported("expected transient Trie session"));
        };
        let idx = nodes.len();
        nodes.push(copied);
        let prev = write_slot(root, nodes, slot, TrieChild::Owned(idx));
        (idx, prev)
    };
    if let TrieChild::Orig(v) = old_child {
        heap.drop_value(v)?;
    }
    Ok(Some(idx))
}

pub(super) fn session_begin(heap: &mut Heap, trie: &Value) -> Result<Value, Error> {
    if heap.tag(trie)? != TRIE_TAG {
        return Err(unsupported("expected Trie.Trie.Trie"));
    }
    let rec = heap.field(trie, 0)?;
    let blank_rep = unwrap_option_rep(heap, heap.named_field(rec, "blank")?)?;
    let root_rep = heap.named_field(rec, "root")?.representation();
    let count = expect_int(heap.named_field(rec, "count")?)?;
    let blank = match blank_rep {
        Some(v) => Some(heap.dup(&v)?),
        None => None,
    };
    let root = match dup_trie_child(heap, &root_rep) {
        Ok(c) => c,
        Err(err) => {
            if let Some(b) = blank {
                let _ = heap.drop_value(b);
            }
            return Err(err);
        }
    };
    let token = heap.next_edit_token();
    heap.record_transient_session();
    heap.try_allocate(Data::TransientSession(Box::new(
        TransientSessionData::Trie {
            active: true,
            token,
            blank,
            nodes: Vec::new(),
            root,
            count,
        },
    )))
}

#[expect(
    clippy::too_many_lines,
    reason = "iterative ternary search tree insertion with lazy COW node materialization"
)]
pub(super) fn session_insert(
    heap: &mut Heap,
    key: &Value,
    val: &Value,
    sess: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let id = session_id(sess)?;
    check_active_trie(heap, id)?;
    let units = units_to_vec(heap.string_units(key)?);
    charge(fuel, units.len().max(1))?;
    if units.is_empty() {
        let nv = heap.dup(val)?;
        let old = {
            let Data::TransientSession(data) = &mut heap.object_mut(id)?.data else {
                let _ = heap.drop_value(nv);
                return Err(unsupported("expected transient Trie session"));
            };
            let TransientSessionData::Trie { blank, count, .. } = data.as_mut() else {
                let _ = heap.drop_value(nv);
                return Err(unsupported("expected transient Trie session"));
            };
            let prev = blank.replace(nv);
            if prev.is_none() {
                *count = count.wrapping_add(1);
            }
            prev
        };
        if let Some(o) = old {
            heap.drop_value(o)?;
        }
        heap.record_transient_in_place_edit();
        heap.refresh_object_bytes(id)?;
        return Ok(Value::Unit);
    }
    let mut slot = SlotRef::Root;
    let mut at = 0usize;
    loop {
        charge(fuel, 1)?;
        let code = i32::from(units[at]);
        let Some(idx) = ensure_owned(heap, id, &slot)? else {
            let (dk, dv) = dup_pair(heap, key, val)?;
            let Data::TransientSession(data) = &mut heap.object_mut(id)?.data else {
                let _ = heap.drop_values(vec![dk, dv]);
                return Err(unsupported("expected transient Trie session"));
            };
            let TransientSessionData::Trie {
                nodes, root, count, ..
            } = data.as_mut()
            else {
                let _ = heap.drop_values(vec![dk, dv]);
                return Err(unsupported("expected transient Trie session"));
            };
            let mut cur_slot = slot;
            for (offset, &u) in units[at..].iter().enumerate() {
                let is_last = at + offset + 1 == units.len();
                let new_idx = nodes.len();
                nodes.push(TrieSessNode {
                    code: i32::from(u),
                    entry: None,
                    left: TrieChild::Tip,
                    mid: TrieChild::Tip,
                    right: TrieChild::Tip,
                });
                write_slot(root, nodes, &cur_slot, TrieChild::Owned(new_idx));
                if is_last {
                    nodes[new_idx].entry = Some((dk, dv));
                    break;
                }
                cur_slot = SlotRef::Mid(new_idx);
            }
            *count = count.wrapping_add(1);
            heap.record_transient_in_place_edit();
            heap.refresh_object_bytes(id)?;
            return Ok(Value::Unit);
        };
        let node_code = {
            let Data::TransientSession(data) = &heap.object(id)?.data else {
                return Err(unsupported("expected transient Trie session"));
            };
            let TransientSessionData::Trie { nodes, .. } = data.as_ref() else {
                return Err(unsupported("expected transient Trie session"));
            };
            nodes[idx].code
        };
        if code < node_code {
            slot = SlotRef::Left(idx);
        } else if code > node_code {
            slot = SlotRef::Right(idx);
        } else if at + 1 == units.len() {
            let (dk, dv) = dup_pair(heap, key, val)?;
            let old = {
                let Data::TransientSession(data) = &mut heap.object_mut(id)?.data else {
                    let _ = heap.drop_values(vec![dk, dv]);
                    return Err(unsupported("expected transient Trie session"));
                };
                let TransientSessionData::Trie { nodes, count, .. } = data.as_mut() else {
                    let _ = heap.drop_values(vec![dk, dv]);
                    return Err(unsupported("expected transient Trie session"));
                };
                let prev = nodes[idx].entry.replace((dk, dv));
                if prev.is_none() {
                    *count = count.wrapping_add(1);
                }
                prev
            };
            if let Some((ok, ov)) = old {
                heap.drop_values(vec![ok, ov])?;
            }
            heap.record_transient_in_place_edit();
            heap.refresh_object_bytes(id)?;
            return Ok(Value::Unit);
        } else {
            at += 1;
            slot = SlotRef::Mid(idx);
        }
    }
}

pub(super) fn session_remove(
    heap: &mut Heap,
    key: &Value,
    sess: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let id = session_id(sess)?;
    check_active_trie(heap, id)?;
    let units = units_to_vec(heap.string_units(key)?);
    charge(fuel, units.len().max(1))?;
    if units.is_empty() {
        let old = {
            let Data::TransientSession(data) = &mut heap.object_mut(id)?.data else {
                return Err(unsupported("expected transient Trie session"));
            };
            let TransientSessionData::Trie { blank, count, .. } = data.as_mut() else {
                return Err(unsupported("expected transient Trie session"));
            };
            let prev = blank.take();
            if prev.is_some() {
                *count = count.wrapping_sub(1);
            }
            prev
        };
        if let Some(o) = old {
            heap.drop_value(o)?;
            heap.record_transient_in_place_edit();
            heap.refresh_object_bytes(id)?;
        }
        return Ok(Value::Unit);
    }
    if find_in_session(heap, id, &units, fuel)?.is_none() {
        return Ok(Value::Unit);
    }
    let mut trail: Vec<(SlotRef, usize)> = Vec::new();
    let mut slot = SlotRef::Root;
    let mut at = 0usize;
    loop {
        charge(fuel, 1)?;
        let code = i32::from(units[at]);
        let Some(idx) = ensure_owned(heap, id, &slot)? else {
            return Ok(Value::Unit);
        };
        let node_code = {
            let Data::TransientSession(data) = &heap.object(id)?.data else {
                return Err(unsupported("expected transient Trie session"));
            };
            let TransientSessionData::Trie { nodes, .. } = data.as_ref() else {
                return Err(unsupported("expected transient Trie session"));
            };
            nodes[idx].code
        };
        trail.push((slot, idx));
        if code < node_code {
            slot = SlotRef::Left(idx);
        } else if code > node_code {
            slot = SlotRef::Right(idx);
        } else if at + 1 == units.len() {
            let old = {
                let Data::TransientSession(data) = &mut heap.object_mut(id)?.data else {
                    return Err(unsupported("expected transient Trie session"));
                };
                let TransientSessionData::Trie {
                    nodes, root, count, ..
                } = data.as_mut()
                else {
                    return Err(unsupported("expected transient Trie session"));
                };
                let prev = nodes[idx].entry.take();
                if prev.is_some() {
                    *count = count.wrapping_sub(1);
                    for (parent_slot, nidx) in trail.into_iter().rev() {
                        let n = &nodes[nidx];
                        let empty = n.entry.is_none()
                            && matches!(n.left, TrieChild::Tip)
                            && matches!(n.mid, TrieChild::Tip)
                            && matches!(n.right, TrieChild::Tip);
                        if empty {
                            write_slot(root, nodes, &parent_slot, TrieChild::Tip);
                        } else {
                            break;
                        }
                    }
                }
                prev
            };
            if let Some((ok, ov)) = old {
                heap.drop_values(vec![ok, ov])?;
                heap.record_transient_in_place_edit();
                heap.refresh_object_bytes(id)?;
            }
            return Ok(Value::Unit);
        } else {
            at += 1;
            slot = SlotRef::Mid(idx);
        }
    }
}

pub(super) fn session_get(
    heap: &mut Heap,
    key: &Value,
    sess: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let id = session_id(sess)?;
    check_active_trie(heap, id)?;
    let units = units_to_vec(heap.string_units(key)?);
    charge(fuel, units.len().max(1))?;
    match find_in_session(heap, id, &units, fuel)? {
        Some(vr) => {
            let owned = heap.dup(&vr)?;
            alloc_option_some(heap, owned)
        }
        None => alloc_option_none(heap),
    }
}
