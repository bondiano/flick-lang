//! Engine `FlatHeap` bounded edit-token transient sessions for `Trie`:
//! session begin, lazy COW insert/remove, and in-session get.

use std::mem;

use flick_vm_core::Error;
use flick_vm_core::flat::transient_session::{
    FlatTransientSessionData, FlatTrieChild, FlatTrieSessNode,
};
use flick_vm_core::flat::{FlatHeap, FlatVal, intern_field};

use super::flat_hamt_hash::{alloc_option_none, alloc_option_some, flat_charge, unsupported};
use super::flat_transient_trie_ops::{
    TRIE_TAG, check_active, cow_orig_node, find_in_session, is_tip, read_tagged_field0,
    units_to_vec, unwrap_option_owned,
};
pub(super) use super::flat_transient_trie_ops::{session_abort, session_freeze};

enum SlotRef {
    Root,
    Left(usize),
    Mid(usize),
    Right(usize),
}

fn read_slot(root: FlatTrieChild, nodes: &[FlatTrieSessNode], slot: &SlotRef) -> FlatTrieChild {
    match *slot {
        SlotRef::Root => root,
        SlotRef::Left(i) => nodes[i].left,
        SlotRef::Mid(i) => nodes[i].mid,
        SlotRef::Right(i) => nodes[i].right,
    }
}

fn write_slot(
    root: &mut FlatTrieChild,
    nodes: &mut [FlatTrieSessNode],
    slot: &SlotRef,
    val: FlatTrieChild,
) -> FlatTrieChild {
    match *slot {
        SlotRef::Root => mem::replace(root, val),
        SlotRef::Left(i) => mem::replace(&mut nodes[i].left, val),
        SlotRef::Mid(i) => mem::replace(&mut nodes[i].mid, val),
        SlotRef::Right(i) => mem::replace(&mut nodes[i].right, val),
    }
}

fn ensure_owned(
    heap: &mut FlatHeap,
    sess: FlatVal,
    slot: &SlotRef,
) -> Result<Option<usize>, Error> {
    let cur = {
        let FlatTransientSessionData::Trie { nodes, root, .. } =
            heap.transient_session_ref(sess)?
        else {
            return Err(unsupported("expected transient Trie session"));
        };
        read_slot(*root, nodes, slot)
    };
    match cur {
        FlatTrieChild::Tip => Ok(None),
        FlatTrieChild::Owned(idx) => Ok(Some(idx)),
        FlatTrieChild::Orig(orig) => {
            let copied = cow_orig_node(heap, orig)?;
            let (idx, prev) = {
                let FlatTransientSessionData::Trie { nodes, root, .. } =
                    heap.transient_session_mut(sess)?
                else {
                    return Err(unsupported("expected transient Trie session"));
                };
                let idx = nodes.len();
                nodes.push(copied);
                let prev = write_slot(root, nodes, slot, FlatTrieChild::Owned(idx));
                (idx, prev)
            };
            if let FlatTrieChild::Orig(v) = prev {
                heap.drop_val(v)?;
            }
            Ok(Some(idx))
        }
    }
}

pub(super) fn session_begin(heap: &mut FlatHeap, trie: FlatVal) -> Result<FlatVal, Error> {
    let (tag, _, _) = heap.tagged_info(trie)?;
    if tag.as_str() != TRIE_TAG {
        return Err(unsupported("expected Trie.Trie.Trie"));
    }
    let rec = read_tagged_field0(heap, trie)?;
    let blank_opt = heap.record_field_by_id(rec, intern_field("blank"), None)?;
    let blank = unwrap_option_owned(heap, blank_opt)?;
    heap.drop_val(blank_opt)?;
    let root_v = heap.record_field_by_id(rec, intern_field("root"), None)?;
    let root = if is_tip(heap, root_v)? {
        heap.drop_val(root_v)?;
        FlatTrieChild::Tip
    } else {
        FlatTrieChild::Orig(root_v)
    };
    let count_v = heap.record_field_by_id(rec, intern_field("count"), None)?;
    let count = count_v.as_int().ok_or(Error::ExpectedInt)?;
    let token = heap.next_edit_token();
    heap.record_transient_session();
    heap.alloc_transient_session(FlatTransientSessionData::Trie {
        active: true,
        token,
        blank,
        nodes: Vec::new(),
        root,
        count,
    })
}

#[expect(
    clippy::too_many_lines,
    reason = "iterative ternary search tree insertion with lazy COW node materialization"
)]
pub(super) fn session_insert(
    heap: &mut FlatHeap,
    key: FlatVal,
    val: FlatVal,
    sess: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    check_active(heap, sess)?;
    let units = units_to_vec(heap.string_units(key)?);
    flat_charge(fuel, units.len().max(1))?;
    if units.is_empty() {
        let nv = heap.dup(val)?;
        let prev = {
            let FlatTransientSessionData::Trie { blank, count, .. } =
                heap.transient_session_mut(sess)?
            else {
                let _ = heap.drop_val(nv);
                return Err(unsupported("expected transient Trie session"));
            };
            let p = blank.replace(nv);
            if p.is_none() {
                *count = count.wrapping_add(1);
            }
            p
        };
        if let Some(old) = prev {
            heap.drop_val(old)?;
        }
        heap.record_transient_in_place_edit();
        return Ok(FlatVal::UNIT);
    }
    let mut slot = SlotRef::Root;
    let mut at = 0usize;
    loop {
        flat_charge(fuel, 1)?;
        let code = i32::from(units[at]);
        let Some(idx) = ensure_owned(heap, sess, &slot)? else {
            let dk = heap.dup(key)?;
            let dv = match heap.dup(val) {
                Ok(v) => v,
                Err(err) => {
                    let _ = heap.drop_val(dk);
                    return Err(err);
                }
            };
            let FlatTransientSessionData::Trie {
                nodes, root, count, ..
            } = heap.transient_session_mut(sess)?
            else {
                let _ = heap.drop_values(vec![dk, dv]);
                return Err(unsupported("expected transient Trie session"));
            };
            let mut cur_slot = slot;
            for (offset, &u) in units[at..].iter().enumerate() {
                let is_last = at + offset + 1 == units.len();
                let new_idx = nodes.len();
                nodes.push(FlatTrieSessNode {
                    code: i32::from(u),
                    entry: None,
                    left: FlatTrieChild::Tip,
                    mid: FlatTrieChild::Tip,
                    right: FlatTrieChild::Tip,
                });
                write_slot(root, nodes, &cur_slot, FlatTrieChild::Owned(new_idx));
                if is_last {
                    nodes[new_idx].entry = Some((dk, dv));
                    break;
                }
                cur_slot = SlotRef::Mid(new_idx);
            }
            *count = count.wrapping_add(1);
            heap.record_transient_in_place_edit();
            return Ok(FlatVal::UNIT);
        };
        let node_code = {
            let FlatTransientSessionData::Trie { nodes, .. } = heap.transient_session_ref(sess)?
            else {
                return Err(unsupported("expected transient Trie session"));
            };
            nodes[idx].code
        };
        if code < node_code {
            slot = SlotRef::Left(idx);
        } else if code > node_code {
            slot = SlotRef::Right(idx);
        } else if at + 1 == units.len() {
            let dk = heap.dup(key)?;
            let dv = match heap.dup(val) {
                Ok(v) => v,
                Err(err) => {
                    let _ = heap.drop_val(dk);
                    return Err(err);
                }
            };
            let prev = {
                let FlatTransientSessionData::Trie { nodes, count, .. } =
                    heap.transient_session_mut(sess)?
                else {
                    let _ = heap.drop_values(vec![dk, dv]);
                    return Err(unsupported("expected transient Trie session"));
                };
                let p = nodes[idx].entry.replace((dk, dv));
                if p.is_none() {
                    *count = count.wrapping_add(1);
                }
                p
            };
            if let Some((ok, ov)) = prev {
                heap.drop_values(vec![ok, ov])?;
            }
            heap.record_transient_in_place_edit();
            return Ok(FlatVal::UNIT);
        } else {
            at += 1;
            slot = SlotRef::Mid(idx);
        }
    }
}

pub(super) fn session_remove(
    heap: &mut FlatHeap,
    key: FlatVal,
    sess: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    check_active(heap, sess)?;
    let units = units_to_vec(heap.string_units(key)?);
    flat_charge(fuel, units.len().max(1))?;
    if units.is_empty() {
        let prev = {
            let FlatTransientSessionData::Trie { blank, count, .. } =
                heap.transient_session_mut(sess)?
            else {
                return Err(unsupported("expected transient Trie session"));
            };
            let p = blank.take();
            if p.is_some() {
                *count = count.wrapping_sub(1);
            }
            p
        };
        if let Some(old) = prev {
            heap.drop_val(old)?;
            heap.record_transient_in_place_edit();
        }
        return Ok(FlatVal::UNIT);
    }
    if let Some(found) = find_in_session(heap, sess, &units, fuel)? {
        heap.drop_val(found)?;
    } else {
        return Ok(FlatVal::UNIT);
    }
    let mut trail: Vec<(SlotRef, usize)> = Vec::new();
    let mut slot = SlotRef::Root;
    let mut at = 0usize;
    loop {
        flat_charge(fuel, 1)?;
        let code = i32::from(units[at]);
        let Some(idx) = ensure_owned(heap, sess, &slot)? else {
            return Ok(FlatVal::UNIT);
        };
        let node_code = {
            let FlatTransientSessionData::Trie { nodes, .. } = heap.transient_session_ref(sess)?
            else {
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
            let prev = {
                let FlatTransientSessionData::Trie {
                    nodes, root, count, ..
                } = heap.transient_session_mut(sess)?
                else {
                    return Err(unsupported("expected transient Trie session"));
                };
                let p = nodes[idx].entry.take();
                if p.is_some() {
                    *count = count.wrapping_sub(1);
                    for (parent_slot, nidx) in trail.into_iter().rev() {
                        let n = &nodes[nidx];
                        let empty = n.entry.is_none()
                            && matches!(n.left, FlatTrieChild::Tip)
                            && matches!(n.mid, FlatTrieChild::Tip)
                            && matches!(n.right, FlatTrieChild::Tip);
                        if empty {
                            write_slot(root, nodes, &parent_slot, FlatTrieChild::Tip);
                        } else {
                            break;
                        }
                    }
                }
                p
            };
            if let Some((ok, ov)) = prev {
                heap.drop_values(vec![ok, ov])?;
                heap.record_transient_in_place_edit();
            }
            return Ok(FlatVal::UNIT);
        } else {
            at += 1;
            slot = SlotRef::Mid(idx);
        }
    }
}

pub(super) fn session_get(
    heap: &mut FlatHeap,
    key: FlatVal,
    sess: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    check_active(heap, sess)?;
    let units = units_to_vec(heap.string_units(key)?);
    flat_charge(fuel, units.len().max(1))?;
    match find_in_session(heap, sess, &units, fuel)? {
        Some(v) => alloc_option_some(heap, v),
        None => alloc_option_none(heap),
    }
}
