//! Engine `FlatHeap` bounded edit-token transient `Trie` helpers:
//! COW node cloning, lookup, freeze materialization, and abort cleanup.

use std::mem;

use flick_vm_core::flat::cold::ColdObject;
use flick_vm_core::flat::layout::{
    OBJ_AGGREGATE, OBJ_FLAG_COLD_PAYLOAD, OBJ_TAGGED, word0_flags, word0_kind, word1_aux_id,
};
use flick_vm_core::flat::transient_session::{
    FlatTransientSessionData, FlatTrieChild, FlatTrieSessNode,
};
use flick_vm_core::flat::{FlatHeap, FlatVal, TAG_NONE, TAG_SOME, intern_field, intern_tag};
use flick_vm_core::{Error, StringUnits};

use super::flat_hamt_hash::{
    alloc_option_none, alloc_option_some, alloc_tagged_checked, alloc_tuple, flat_charge,
    read_tuple_2, unsupported,
};

pub(super) const TRIE_TAG: &str = "Trie.Trie.Trie";
pub(super) const NODE_TIP_TAG: &str = "Trie.Node.Node.Tip";
pub(super) const NODE_NODE_TAG: &str = "Trie.Node.Node.Node";

pub(super) fn units_to_vec(units: StringUnits<'_>) -> Vec<u16> {
    match units {
        StringUnits::Ascii(bytes) => bytes.iter().map(|&b| u16::from(b)).collect(),
        StringUnits::Utf16(u) => u.to_vec(),
    }
}

pub(super) fn read_tagged_field0(heap: &FlatHeap, val: FlatVal) -> Result<FlatVal, Error> {
    let ptr = heap.check_ptr(val)?;
    let w0 = heap.word0(ptr);
    let kind = word0_kind(w0);
    if kind != OBJ_TAGGED && kind != OBJ_AGGREGATE {
        return Err(Error::ExpectedObject);
    }
    if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
        Ok(heap.slot(ptr, 0))
    } else if let Some(ColdObject::LargeAggregate { fields, .. }) =
        heap.cold_get(word1_aux_id(heap.word1(ptr)))
    {
        Ok(fields[0])
    } else {
        Err(Error::ExpectedObject)
    }
}

pub(super) fn is_tip(heap: &FlatHeap, val: FlatVal) -> Result<bool, Error> {
    let (tag, _, _) = heap.tagged_info(val)?;
    Ok(tag.as_str() == NODE_TIP_TAG)
}

pub(super) fn unwrap_option_owned(
    heap: &mut FlatHeap,
    opt: FlatVal,
) -> Result<Option<FlatVal>, Error> {
    let (tag, _, _) = heap.tagged_info(opt)?;
    if tag == TAG_SOME {
        let inner = read_tagged_field0(heap, opt)?;
        let owned = heap.dup(inner)?;
        Ok(Some(owned))
    } else if tag == TAG_NONE {
        Ok(None)
    } else {
        Err(unsupported("expected Option"))
    }
}

pub(super) fn cow_orig_node(heap: &mut FlatHeap, orig: FlatVal) -> Result<FlatTrieSessNode, Error> {
    let (tag, _, _) = heap.tagged_info(orig)?;
    if tag.as_str() != NODE_NODE_TAG {
        return Err(unsupported("expected Trie.Node.Node"));
    }
    let rec = read_tagged_field0(heap, orig)?;
    let code_v = heap.record_field_by_id(rec, intern_field("code"), None)?;
    let code = code_v.as_int().ok_or(Error::ExpectedInt)?;
    let entry_opt = heap.record_field_by_id(rec, intern_field("entry"), None)?;
    let entry = {
        let res = match unwrap_option_owned(heap, entry_opt)? {
            Some(pair) => {
                let (k, v) = read_tuple_2(heap, pair)?;
                let dk = heap.dup(k)?;
                let dv = match heap.dup(v) {
                    Ok(dv) => dv,
                    Err(err) => {
                        let _ = heap.drop_values(vec![dk, pair, entry_opt]);
                        return Err(err);
                    }
                };
                heap.drop_val(pair)?;
                Some((dk, dv))
            }
            None => None,
        };
        heap.drop_val(entry_opt)?;
        res
    };
    let left_v = heap.record_field_by_id(rec, intern_field("left"), None)?;
    let left = if is_tip(heap, left_v)? {
        heap.drop_val(left_v)?;
        FlatTrieChild::Tip
    } else {
        FlatTrieChild::Orig(left_v)
    };
    let mid_v = heap.record_field_by_id(rec, intern_field("mid"), None)?;
    let mid = if is_tip(heap, mid_v)? {
        heap.drop_val(mid_v)?;
        FlatTrieChild::Tip
    } else {
        FlatTrieChild::Orig(mid_v)
    };
    let right_v = heap.record_field_by_id(rec, intern_field("right"), None)?;
    let right = if is_tip(heap, right_v)? {
        heap.drop_val(right_v)?;
        FlatTrieChild::Tip
    } else {
        FlatTrieChild::Orig(right_v)
    };
    heap.record_transient_copied_node();
    Ok(FlatTrieSessNode {
        code,
        entry,
        left,
        mid,
        right,
    })
}

pub(super) fn check_active(heap: &FlatHeap, sess: FlatVal) -> Result<(), Error> {
    let FlatTransientSessionData::Trie { active, token, .. } = heap.transient_session_ref(sess)?
    else {
        return Err(unsupported("expected transient Trie session"));
    };
    if !*active || *token == 0 {
        return Err(unsupported("transient Trie session already closed"));
    }
    Ok(())
}

fn find_in_orig(
    heap: &mut FlatHeap,
    orig: FlatVal,
    units: &[u16],
    mut at: usize,
    fuel: &mut u64,
) -> Result<Option<FlatVal>, Error> {
    let mut cur = heap.dup(orig)?;
    loop {
        flat_charge(fuel, 1)?;
        if is_tip(heap, cur)? {
            heap.drop_val(cur)?;
            return Ok(None);
        }
        let rec = read_tagged_field0(heap, cur)?;
        let code_v = heap.record_field_by_id(rec, intern_field("code"), None)?;
        let code = code_v.as_int().ok_or(Error::ExpectedInt)?;
        let wanted = i32::from(units[at]);
        if wanted < code {
            let next = heap.record_field_by_id(rec, intern_field("left"), None)?;
            heap.drop_val(cur)?;
            cur = next;
        } else if wanted > code {
            let next = heap.record_field_by_id(rec, intern_field("right"), None)?;
            heap.drop_val(cur)?;
            cur = next;
        } else if at + 1 == units.len() {
            let entry_opt = heap.record_field_by_id(rec, intern_field("entry"), None)?;
            let out = match unwrap_option_owned(heap, entry_opt)? {
                Some(pair) => {
                    let (_, v) = read_tuple_2(heap, pair)?;
                    let dv = heap.dup(v)?;
                    heap.drop_val(pair)?;
                    Some(dv)
                }
                None => None,
            };
            heap.drop_values(vec![entry_opt, cur])?;
            return Ok(out);
        } else {
            let next = heap.record_field_by_id(rec, intern_field("mid"), None)?;
            heap.drop_val(cur)?;
            cur = next;
            at += 1;
        }
    }
}

pub(super) fn find_in_session(
    heap: &mut FlatHeap,
    sess: FlatVal,
    units: &[u16],
    fuel: &mut u64,
) -> Result<Option<FlatVal>, Error> {
    if units.is_empty() {
        let blank_opt = {
            let FlatTransientSessionData::Trie { blank, .. } = heap.transient_session_ref(sess)?
            else {
                return Err(unsupported("expected transient Trie session"));
            };
            *blank
        };
        return match blank_opt {
            Some(v) => Ok(Some(heap.dup(v)?)),
            None => Ok(None),
        };
    }
    let mut cur = {
        let FlatTransientSessionData::Trie { root, .. } = heap.transient_session_ref(sess)? else {
            return Err(unsupported("expected transient Trie session"));
        };
        *root
    };
    let mut at = 0usize;
    loop {
        flat_charge(fuel, 1)?;
        match cur {
            FlatTrieChild::Tip => return Ok(None),
            FlatTrieChild::Orig(v) => return find_in_orig(heap, v, units, at, fuel),
            FlatTrieChild::Owned(idx) => {
                let (code, entry, left, mid, right) = {
                    let FlatTransientSessionData::Trie { nodes, .. } =
                        heap.transient_session_ref(sess)?
                    else {
                        return Err(unsupported("expected transient Trie session"));
                    };
                    let n = &nodes[idx];
                    (n.code, n.entry, n.left, n.mid, n.right)
                };
                let wanted = i32::from(units[at]);
                if wanted < code {
                    cur = left;
                } else if wanted > code {
                    cur = right;
                } else if at + 1 == units.len() {
                    return match entry {
                        Some((_, v)) => Ok(Some(heap.dup(v)?)),
                        None => Ok(None),
                    };
                } else {
                    at += 1;
                    cur = mid;
                }
            }
        }
    }
}

fn drain_nodes(nodes: Vec<FlatTrieSessNode>, out: &mut Vec<FlatVal>) {
    for n in nodes {
        if let Some((k, v)) = n.entry {
            out.extend([k, v]);
        }
        if let FlatTrieChild::Orig(v) = n.left {
            out.push(v);
        }
        if let FlatTrieChild::Orig(v) = n.mid {
            out.push(v);
        }
        if let FlatTrieChild::Orig(v) = n.right {
            out.push(v);
        }
    }
}

fn materialize_child(
    heap: &mut FlatHeap,
    nodes: &mut [FlatTrieSessNode],
    child: FlatTrieChild,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    flat_charge(fuel, 1)?;
    match child {
        FlatTrieChild::Tip => alloc_tagged_checked(heap, intern_tag(NODE_TIP_TAG), &[]),
        FlatTrieChild::Orig(v) => Ok(v),
        FlatTrieChild::Owned(idx) => {
            let code = nodes[idx].code;
            let entry = nodes[idx].entry.take();
            let left_c = mem::replace(&mut nodes[idx].left, FlatTrieChild::Tip);
            let mid_c = mem::replace(&mut nodes[idx].mid, FlatTrieChild::Tip);
            let right_c = mem::replace(&mut nodes[idx].right, FlatTrieChild::Tip);
            let left = materialize_child(heap, nodes, left_c, fuel)?;
            let mid = match materialize_child(heap, nodes, mid_c, fuel) {
                Ok(v) => v,
                Err(err) => {
                    let mut drop = vec![left];
                    if let Some((k, v)) = entry {
                        drop.extend([k, v]);
                    }
                    if let FlatTrieChild::Orig(v) = right_c {
                        drop.push(v);
                    }
                    let _ = heap.drop_values(drop);
                    return Err(err);
                }
            };
            let right = match materialize_child(heap, nodes, right_c, fuel) {
                Ok(v) => v,
                Err(err) => {
                    let mut drop = vec![left, mid];
                    if let Some((k, v)) = entry {
                        drop.extend([k, v]);
                    }
                    let _ = heap.drop_values(drop);
                    return Err(err);
                }
            };
            let entry_opt = match entry {
                Some((k, v)) => {
                    let pair = match alloc_tuple(heap, &[k, v]) {
                        Ok(p) => p,
                        Err(err) => {
                            let _ = heap.drop_values(vec![left, mid, right]);
                            return Err(err);
                        }
                    };
                    match alloc_option_some(heap, pair) {
                        Ok(o) => o,
                        Err(err) => {
                            let _ = heap.drop_values(vec![left, mid, right]);
                            return Err(err);
                        }
                    }
                }
                None => match alloc_option_none(heap) {
                    Ok(o) => o,
                    Err(err) => {
                        let _ = heap.drop_values(vec![left, mid, right]);
                        return Err(err);
                    }
                },
            };
            let rec = heap.alloc_record_named(vec![
                (intern_field("code"), FlatVal::from_int(code)),
                (intern_field("entry"), entry_opt),
                (intern_field("left"), left),
                (intern_field("mid"), mid),
                (intern_field("right"), right),
            ]);
            alloc_tagged_checked(heap, intern_tag(NODE_NODE_TAG), &[rec])
        }
    }
}

pub(super) fn session_freeze(
    heap: &mut FlatHeap,
    sess: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let (blank, mut nodes, root, count) = {
        let FlatTransientSessionData::Trie {
            active,
            token,
            blank,
            nodes,
            root,
            count,
        } = heap.transient_session_mut(sess)?
        else {
            return Err(unsupported("expected transient Trie session"));
        };
        if !*active || *token == 0 {
            return Err(unsupported("transient Trie session already closed"));
        }
        *active = false;
        *token = 0;
        (
            blank.take(),
            mem::take(nodes),
            mem::replace(root, FlatTrieChild::Tip),
            *count,
        )
    };
    let root_val = match materialize_child(heap, &mut nodes, root, fuel) {
        Ok(v) => v,
        Err(err) => {
            let mut drop = Vec::new();
            if let Some(b) = blank {
                drop.push(b);
            }
            drain_nodes(nodes, &mut drop);
            let _ = heap.drop_values(drop);
            return Err(err);
        }
    };
    let mut leftover = Vec::new();
    drain_nodes(nodes, &mut leftover);
    if !leftover.is_empty() {
        heap.drop_values(leftover)?;
    }
    let blank_opt = match blank {
        Some(v) => match alloc_option_some(heap, v) {
            Ok(o) => o,
            Err(err) => {
                let _ = heap.drop_val(root_val);
                return Err(err);
            }
        },
        None => match alloc_option_none(heap) {
            Ok(o) => o,
            Err(err) => {
                let _ = heap.drop_val(root_val);
                return Err(err);
            }
        },
    };
    let rec = heap.alloc_record_named(vec![
        (intern_field("blank"), blank_opt),
        (intern_field("root"), root_val),
        (intern_field("count"), FlatVal::from_int(count)),
    ]);
    alloc_tagged_checked(heap, intern_tag(TRIE_TAG), &[rec])
}

pub(super) fn session_abort(heap: &mut FlatHeap, sess: FlatVal) -> Result<FlatVal, Error> {
    let mut drop = Vec::new();
    {
        let FlatTransientSessionData::Trie {
            active,
            token,
            blank,
            nodes,
            root,
            ..
        } = heap.transient_session_mut(sess)?
        else {
            return Err(unsupported("expected transient Trie session"));
        };
        *active = false;
        *token = 0;
        if let Some(b) = blank.take() {
            drop.push(b);
        }
        if let FlatTrieChild::Orig(v) = mem::replace(root, FlatTrieChild::Tip) {
            drop.push(v);
        }
        drain_nodes(mem::take(nodes), &mut drop);
    }
    if !drop.is_empty() {
        heap.drop_values(drop)?;
    }
    Ok(FlatVal::UNIT)
}
