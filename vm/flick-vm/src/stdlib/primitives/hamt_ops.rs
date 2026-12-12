//! Shared persistent 32-way HAMT primitives, bit indexing, and dispatch.
//!
//! Uses 5-bit LSB-first fragments (`shift = 0, 5, ..., 30`) matching `HashMap.Trie`,
//! JS, and Go node-for-node so traversal order is identical across all targets.

use flick_core::ir::memory::HamtIntrinsic;

use super::hamt_nodes::{alloc_list, alloc_tuple};
use super::hamt_prim;
use super::hamt_tree;
use super::list_ops::expect_int;
use super::{Data, Error, Fuel, Heap, ObjectId, Value, charge, unsupported};

#[derive(Clone, Copy)]
pub(super) enum CollectMode {
    Pairs,
    Keys,
    Values,
    HashedTriples,
}

pub(super) const MAP_TAG: &str = "HashMap.HashMap.$Map";
pub(super) const SET_TAG: &str = "HashSet.HashSet.$Set";
pub(super) const FRAG_BITS: u32 = 5;
const FRAG_MASK: u32 = 31;
pub(super) const MAX_SHIFT: u32 = 30;
const PRIM_HASH_DICT_KEY: &str = "$prim_hash";

#[inline]
pub(super) const fn to_u32(hash: i32) -> u32 {
    u32::from_ne_bytes(hash.to_ne_bytes())
}

#[inline]
pub(super) const fn to_i32(hash: u32) -> i32 {
    i32::from_ne_bytes(hash.to_ne_bytes())
}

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

pub(super) fn run(
    heap: &mut Heap,
    op: HamtIntrinsic,
    args: &[Value],
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    charge(fuel, 1)?;
    match op {
        HamtIntrinsic::IsPrimDict => is_prim_dict(heap, &args[0]),
        HamtIntrinsic::LookupBucket => hamt_tree::lookup_bucket_op(heap, &args[0], &args[1], fuel),
        HamtIntrinsic::InsertFresh => {
            hamt_tree::insert_fresh_op(heap, &args[0], &args[1], &args[2], &args[3], fuel)
        }
        HamtIntrinsic::SetBucket => {
            hamt_tree::set_bucket_op(heap, &args[0], &args[1], &args[2], fuel)
        }
        HamtIntrinsic::Size => {
            let (_, _, _, size) = extract_collection(heap, &args[0])?;
            Ok(Value::Int(size))
        }
        HamtIntrinsic::IsEmpty => {
            let (_, _, _, size) = extract_collection(heap, &args[0])?;
            Ok(Value::Bool(size == 0))
        }
        HamtIntrinsic::ToList => collect_entries(heap, &args[0], CollectMode::Pairs, fuel),
        HamtIntrinsic::Keys => collect_entries(heap, &args[0], CollectMode::Keys, fuel),
        HamtIntrinsic::Values => collect_entries(heap, &args[0], CollectMode::Values, fuel),
        HamtIntrinsic::ToHashedEntries => {
            collect_entries(heap, &args[0], CollectMode::HashedTriples, fuel)
        }
        HamtIntrinsic::BuildMap => {
            hamt_tree::build_collection(heap, MAP_TAG, &args[0], &args[1], fuel)
        }
        HamtIntrinsic::BuildSet => {
            hamt_tree::build_collection(heap, SET_TAG, &args[0], &args[1], fuel)
        }
        _ => hamt_prim::run(heap, op, args, fuel),
    }
}

fn is_prim_dict(heap: &Heap, dict: &Value) -> Result<Value, Error> {
    let Value::Object(tok) = dict else {
        return Ok(Value::Bool(false));
    };
    let Data::Dictionary(entries) = &heap.object(tok.id)?.data else {
        return Ok(Value::Bool(false));
    };
    Ok(Value::Bool(
        entries
            .iter()
            .any(|(label, _)| *label == PRIM_HASH_DICT_KEY),
    ))
}

pub(super) fn extract_collection(
    heap: &Heap,
    val: &Value,
) -> Result<(&'static str, Value, Value, i32), Error> {
    let (tag_str, fields): (&str, &[Value]) = match val {
        Value::Object(tok) => match &heap.object(tok.id)?.data {
            Data::Tagged {
                tag,
                ordinary_fields,
                fields,
                ..
            } if *ordinary_fields == 3 && fields.len() == 3 => (tag.as_str(), fields.as_slice()),
            _ => return Err(unsupported("expected HashMap or HashSet")),
        },
        Value::Aggregate {
            tag,
            ordinary_fields,
            fields,
        } if *ordinary_fields == 3 && fields.len() == 3 => (tag.as_str(), fields.as_slice()),
        _ => return Err(unsupported("expected HashMap or HashSet")),
    };
    let tag = match tag_str {
        MAP_TAG => MAP_TAG,
        SET_TAG => SET_TAG,
        _ => return Err(unsupported("expected HashMap or HashSet")),
    };
    Ok((
        tag,
        fields[0].representation(),
        fields[1].representation(),
        expect_int(&fields[2])?,
    ))
}

pub(super) fn wrap_collection(
    heap: &mut Heap,
    tag: &str,
    witness_rep: &Value,
    root: Value,
    size: i32,
) -> Result<Value, Error> {
    let witness = match heap.dup(witness_rep) {
        Ok(w) => w,
        Err(err) => {
            let _ = heap.drop_value(root);
            return Err(err);
        }
    };
    heap.try_allocate(Data::Tagged {
        tag: tag.to_owned(),
        ordinary_fields: 3,
        fields: vec![witness, root, Value::Int(size)],
        layout: None,
    })
}

pub(super) fn extract_root_rep(heap: &Heap, val: &Value) -> Result<Value, Error> {
    if matches!(val, Value::Unit) {
        return Ok(Value::Unit);
    }
    if let Value::Object(tok) = val {
        match &heap.object(tok.id)?.data {
            Data::HamtLeaf { .. } | Data::HamtBranch { .. } => return Ok(val.representation()),
            Data::Tagged { tag, .. } if tag == MAP_TAG || tag == SET_TAG => {
                return Ok(heap.field(val, 1)?.representation());
            }
            _ => {}
        }
    } else if matches!(val, Value::Aggregate { tag, .. } if tag == MAP_TAG || tag == SET_TAG) {
        return Ok(heap.field(val, 1)?.representation());
    }
    Err(unsupported("expected HAMT root or collection"))
}

pub(super) fn is_leaf(heap: &Heap, node: &Value) -> Result<bool, Error> {
    let Value::Object(tok) = node else {
        return Ok(false);
    };
    Ok(matches!(heap.object(tok.id)?.data, Data::HamtLeaf { .. }))
}

pub(super) fn is_unique_node(heap: &Heap, val: &Value) -> Result<bool, Error> {
    let Value::Object(tok) = val else {
        return Ok(false);
    };
    heap.is_unique_reusable(tok.id)
}

pub(super) fn find_leaf_id(
    heap: &Heap,
    root: &Value,
    hash: u32,
    fuel: Fuel<'_>,
) -> Result<Option<ObjectId>, Error> {
    let mut current = root;
    let mut shift = 0_u32;
    loop {
        match current {
            Value::Unit => return Ok(None),
            Value::Object(tok) => match &heap.object(tok.id)?.data {
                Data::HamtLeaf { hash: h, .. } => return Ok((*h == hash).then_some(tok.id)),
                Data::HamtBranch { bitmap, children } => {
                    charge(fuel, 1)?;
                    if shift > MAX_SHIFT {
                        return Err(unsupported("corrupt HAMT depth"));
                    }
                    let f = frag(hash, shift);
                    let bit = bit_pos(f);
                    if bitmap & bit == 0 {
                        return Ok(None);
                    }
                    let idx = slot_index(*bitmap, f);
                    current = children
                        .get(idx)
                        .ok_or_else(|| unsupported("corrupt HAMT branch child index"))?;
                    shift += FRAG_BITS;
                }
                _ => return Err(unsupported("expected HAMT node")),
            },
            _ => return Err(unsupported("expected HAMT node")),
        }
    }
}

pub(super) fn dfs_entry_reps(
    heap: &Heap,
    root: &Value,
    fuel: Fuel<'_>,
) -> Result<Vec<(u32, Value, Value)>, Error> {
    let mut out = Vec::new();
    let Value::Object(root_tok) = root else {
        if matches!(root, Value::Unit) {
            return Ok(out);
        }
        return Err(unsupported("expected HAMT root"));
    };
    let mut stack = vec![root_tok.id];
    while let Some(id) = stack.pop() {
        charge(fuel, 1)?;
        match &heap.object(id)?.data {
            Data::HamtLeaf { hash, entries } => {
                charge(fuel, entries.len())?;
                for (k, v) in entries {
                    out.push((*hash, k.representation(), v.representation()));
                }
            }
            Data::HamtBranch { children, .. } => {
                for child in children.iter().rev() {
                    let Value::Object(ctok) = child else {
                        return Err(unsupported("corrupt HAMT branch child"));
                    };
                    stack.push(ctok.id);
                }
            }
            _ => return Err(unsupported("expected HAMT node")),
        }
    }
    Ok(out)
}

pub(super) fn collect_entries(
    heap: &mut Heap,
    source: &Value,
    mode: CollectMode,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let root_rep = extract_root_rep(heap, source)?;
    let entries = dfs_entry_reps(heap, &root_rep, fuel)?;
    let mut out = Vec::with_capacity(entries.len());
    for (hash, kr, vr) in &entries {
        let item = match mode {
            CollectMode::Keys => heap.dup(kr),
            CollectMode::Values => heap.dup(vr),
            CollectMode::Pairs => {
                let k = match heap.dup(kr) {
                    Ok(v) => v,
                    Err(err) => {
                        heap.drop_values(out)?;
                        return Err(err);
                    }
                };
                let v = match heap.dup(vr) {
                    Ok(v) => v,
                    Err(err) => {
                        heap.drop_value(k)?;
                        heap.drop_values(out)?;
                        return Err(err);
                    }
                };
                alloc_tuple(heap, vec![k, v])
            }
            CollectMode::HashedTriples => {
                let k = match heap.dup(kr) {
                    Ok(v) => v,
                    Err(err) => {
                        heap.drop_values(out)?;
                        return Err(err);
                    }
                };
                let v = match heap.dup(vr) {
                    Ok(v) => v,
                    Err(err) => {
                        heap.drop_value(k)?;
                        heap.drop_values(out)?;
                        return Err(err);
                    }
                };
                alloc_tuple(heap, vec![Value::Int(to_i32(*hash)), k, v])
            }
        };
        match item {
            Ok(val) => out.push(val),
            Err(err) => {
                heap.drop_values(out)?;
                return Err(err);
            }
        }
    }
    alloc_list(heap, out)
}
