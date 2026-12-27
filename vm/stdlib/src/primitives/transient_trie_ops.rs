//! Reference-tier (`Heap`) bounded edit-token transient `Trie` helpers:
//! COW node cloning, lookup, freeze materialization, and abort cleanup.

use std::mem;

use flick_vm_core::{StringUnits, TransientSessionData, TrieChild, TrieSessNode};

use super::hamt_nodes::{alloc_option_none, alloc_option_some, alloc_tagged, alloc_tuple};
use super::hamt_ops::dup_pair;
use super::list_ops::expect_int;
use super::{Data, Error, Fuel, Heap, ObjectId, Value, charge, unsupported};

pub(super) const TRIE_TAG: &str = "Trie.Trie.Trie";
pub(super) const NODE_TIP_TAG: &str = "Trie.Node.Node.Tip";
pub(super) const NODE_NODE_TAG: &str = "Trie.Node.Node.Node";

pub(super) fn units_to_vec(units: StringUnits<'_>) -> Vec<u16> {
    match units {
        StringUnits::Ascii(bytes) => bytes.iter().map(|&b| u16::from(b)).collect(),
        StringUnits::Utf16(u) => u.to_vec(),
    }
}

pub(super) fn session_id(val: &Value) -> Result<ObjectId, Error> {
    let Value::Object(tok) = val else {
        return Err(unsupported("expected transient Trie session"));
    };
    Ok(tok.id())
}

pub(super) fn is_tip(heap: &Heap, val: &Value) -> Result<bool, Error> {
    Ok(heap.tag(val)? == NODE_TIP_TAG)
}

pub(super) fn unwrap_option_rep(heap: &Heap, opt: &Value) -> Result<Option<Value>, Error> {
    match heap.tag(opt)? {
        "Prelude.Option.Some" => Ok(Some(heap.field(opt, 0)?.representation())),
        "Prelude.Option.None" => Ok(None),
        _ => Err(unsupported("expected Option")),
    }
}

pub(super) type OrigNodeReps = (i32, Option<(Value, Value)>, Value, Value, Value);

pub(super) fn extract_orig_node_reps(heap: &Heap, node: &Value) -> Result<OrigNodeReps, Error> {
    if heap.tag(node)? != NODE_NODE_TAG {
        return Err(unsupported("expected Trie.Node.Node"));
    }
    let rec = heap.field(node, 0)?;
    let code = expect_int(heap.named_field(rec, "code")?)?;
    let entry_opt = heap.named_field(rec, "entry")?;
    let entry = match unwrap_option_rep(heap, entry_opt)? {
        Some(pair) => Some((
            heap.field(&pair, 0)?.representation(),
            heap.field(&pair, 1)?.representation(),
        )),
        None => None,
    };
    let left = heap.named_field(rec, "left")?.representation();
    let mid = heap.named_field(rec, "mid")?.representation();
    let right = heap.named_field(rec, "right")?.representation();
    Ok((code, entry, left, mid, right))
}

pub(super) fn dup_trie_child(heap: &mut Heap, val_rep: &Value) -> Result<TrieChild, Error> {
    if is_tip(heap, val_rep)? {
        Ok(TrieChild::Tip)
    } else {
        Ok(TrieChild::Orig(heap.dup(val_rep)?))
    }
}

pub(super) fn cow_orig_node(heap: &mut Heap, orig_rep: &Value) -> Result<TrieSessNode, Error> {
    let (code, entry_rep, left_rep, mid_rep, right_rep) = extract_orig_node_reps(heap, orig_rep)?;
    let entry = match entry_rep {
        Some((kr, vr)) => Some(dup_pair(heap, &kr, &vr)?),
        None => None,
    };
    let left = match dup_trie_child(heap, &left_rep) {
        Ok(c) => c,
        Err(err) => {
            if let Some((k, v)) = entry {
                let _ = heap.drop_values(vec![k, v]);
            }
            return Err(err);
        }
    };
    let mid = match dup_trie_child(heap, &mid_rep) {
        Ok(c) => c,
        Err(err) => {
            let mut drop = Vec::new();
            if let Some((k, v)) = entry {
                drop.extend([k, v]);
            }
            if let TrieChild::Orig(v) = left {
                drop.push(v);
            }
            let _ = heap.drop_values(drop);
            return Err(err);
        }
    };
    let right = match dup_trie_child(heap, &right_rep) {
        Ok(c) => c,
        Err(err) => {
            let mut drop = Vec::new();
            if let Some((k, v)) = entry {
                drop.extend([k, v]);
            }
            if let TrieChild::Orig(v) = left {
                drop.push(v);
            }
            if let TrieChild::Orig(v) = mid {
                drop.push(v);
            }
            let _ = heap.drop_values(drop);
            return Err(err);
        }
    };
    heap.record_transient_copied_node();
    Ok(TrieSessNode {
        code,
        entry,
        left,
        mid,
        right,
    })
}

pub(super) fn check_active_trie(heap: &Heap, id: ObjectId) -> Result<(), Error> {
    let Data::TransientSession(data) = &heap.object(id)?.data else {
        return Err(unsupported("expected transient Trie session"));
    };
    let TransientSessionData::Trie { active, token, .. } = data.as_ref() else {
        return Err(unsupported("expected transient Trie session"));
    };
    if !*active || *token == 0 {
        return Err(unsupported("transient Trie session already closed"));
    }
    Ok(())
}

fn find_in_orig(
    heap: &Heap,
    orig: &Value,
    units: &[u16],
    mut at: usize,
    fuel: Fuel<'_>,
) -> Result<Option<Value>, Error> {
    let mut cur = orig.representation();
    loop {
        charge(fuel, 1)?;
        if is_tip(heap, &cur)? {
            return Ok(None);
        }
        let (code, entry, left, mid, right) = extract_orig_node_reps(heap, &cur)?;
        let wanted = i32::from(units[at]);
        if wanted < code {
            cur = left;
        } else if wanted > code {
            cur = right;
        } else if at + 1 == units.len() {
            return Ok(entry.map(|(_, v)| v));
        } else {
            at += 1;
            cur = mid;
        }
    }
}

pub(super) fn find_in_session(
    heap: &Heap,
    id: ObjectId,
    units: &[u16],
    fuel: Fuel<'_>,
) -> Result<Option<Value>, Error> {
    let Data::TransientSession(data) = &heap.object(id)?.data else {
        return Err(unsupported("expected transient Trie session"));
    };
    let TransientSessionData::Trie {
        blank, nodes, root, ..
    } = data.as_ref()
    else {
        return Err(unsupported("expected transient Trie session"));
    };
    if units.is_empty() {
        return Ok(blank.as_ref().map(Value::representation));
    }
    let mut cur = root;
    let mut at = 0usize;
    loop {
        charge(fuel, 1)?;
        match cur {
            TrieChild::Tip => return Ok(None),
            TrieChild::Orig(v) => return find_in_orig(heap, v, units, at, fuel),
            TrieChild::Owned(idx) => {
                let n = &nodes[*idx];
                let wanted = i32::from(units[at]);
                if wanted < n.code {
                    cur = &n.left;
                } else if wanted > n.code {
                    cur = &n.right;
                } else if at + 1 == units.len() {
                    return Ok(n.entry.as_ref().map(|(_, v)| v.representation()));
                } else {
                    at += 1;
                    cur = &n.mid;
                }
            }
        }
    }
}

fn drain_nodes(nodes: Vec<TrieSessNode>, out: &mut Vec<Value>) {
    for n in nodes {
        if let Some((k, v)) = n.entry {
            out.extend([k, v]);
        }
        if let TrieChild::Orig(v) = n.left {
            out.push(v);
        }
        if let TrieChild::Orig(v) = n.mid {
            out.push(v);
        }
        if let TrieChild::Orig(v) = n.right {
            out.push(v);
        }
    }
}

fn materialize_child(
    heap: &mut Heap,
    nodes: &mut [TrieSessNode],
    child: TrieChild,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    charge(fuel, 1)?;
    match child {
        TrieChild::Tip => alloc_tagged(heap, NODE_TIP_TAG, Vec::new()),
        TrieChild::Orig(v) => Ok(v),
        TrieChild::Owned(idx) => {
            let code = nodes[idx].code;
            let entry = nodes[idx].entry.take();
            let left_c = mem::replace(&mut nodes[idx].left, TrieChild::Tip);
            let mid_c = mem::replace(&mut nodes[idx].mid, TrieChild::Tip);
            let right_c = mem::replace(&mut nodes[idx].right, TrieChild::Tip);
            let left = materialize_child(heap, nodes, left_c, fuel)?;
            let mid = match materialize_child(heap, nodes, mid_c, fuel) {
                Ok(v) => v,
                Err(err) => {
                    let mut drop = vec![left];
                    if let Some((k, v)) = entry {
                        drop.extend([k, v]);
                    }
                    if let TrieChild::Orig(v) = right_c {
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
                    let pair = match alloc_tuple(heap, vec![k, v]) {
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
            let rec = heap.record(vec![
                ("code".into(), Value::Int(code)),
                ("entry".into(), entry_opt),
                ("left".into(), left),
                ("mid".into(), mid),
                ("right".into(), right),
            ])?;
            alloc_tagged(heap, NODE_NODE_TAG, vec![rec])
        }
    }
}

pub(super) fn session_freeze(
    heap: &mut Heap,
    sess: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let id = session_id(sess)?;
    let (blank, mut nodes, root, count) = {
        let Data::TransientSession(data) = &mut heap.object_mut(id)?.data else {
            return Err(unsupported("expected transient Trie session"));
        };
        let TransientSessionData::Trie {
            active,
            token,
            blank,
            nodes,
            root,
            count,
        } = data.as_mut()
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
            mem::replace(root, TrieChild::Tip),
            *count,
        )
    };
    heap.refresh_object_bytes(id)?;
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
                let _ = heap.drop_value(root_val);
                return Err(err);
            }
        },
        None => match alloc_option_none(heap) {
            Ok(o) => o,
            Err(err) => {
                let _ = heap.drop_value(root_val);
                return Err(err);
            }
        },
    };
    let rec = heap.record(vec![
        ("blank".into(), blank_opt),
        ("root".into(), root_val),
        ("count".into(), Value::Int(count)),
    ])?;
    alloc_tagged(heap, TRIE_TAG, vec![rec])
}

pub(super) fn session_abort(heap: &mut Heap, sess: &Value) -> Result<Value, Error> {
    let id = session_id(sess)?;
    let mut drop = Vec::new();
    {
        let Data::TransientSession(data) = &mut heap.object_mut(id)?.data else {
            return Err(unsupported("expected transient Trie session"));
        };
        let TransientSessionData::Trie {
            active,
            token,
            blank,
            nodes,
            root,
            ..
        } = data.as_mut()
        else {
            return Err(unsupported("expected transient Trie session"));
        };
        *active = false;
        *token = 0;
        if let Some(b) = blank.take() {
            drop.push(b);
        }
        if let TrieChild::Orig(v) = mem::replace(root, TrieChild::Tip) {
            drop.push(v);
        }
        drain_nodes(mem::take(nodes), &mut drop);
    }
    if !drop.is_empty() {
        heap.drop_values(drop)?;
    }
    heap.refresh_object_bytes(id)?;
    Ok(Value::Unit)
}
