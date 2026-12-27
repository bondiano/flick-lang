//! Shared persistent 32-way HAMT primitives, bit indexing, and dispatch.
//!
//! Uses 5-bit LSB-first fragments (`shift = 0, 5, ..., 30`) matching `HashMap.Trie`,
//! JS, and Go node-for-node so traversal order is identical across all targets.

use flick_core::ir::memory::HamtIntrinsic;

use super::hamt_nodes::{alloc_list, alloc_tagged, alloc_tuple};
use super::hamt_prim;
use super::hamt_tree;
use super::list_ops::expect_int;
use super::transient_hamt;
use super::transient_ring;
use super::transient_trie;
use super::{Data, Error, Fuel, Heap, ObjectId, Value, charge, unsupported};

pub(super) const MAP_TAG: &str = "HashMap.HashMap.$Map";
pub(super) const SET_TAG: &str = "HashSet.HashSet.$Set";
pub(super) const PRIM_WITNESS_TAG: &str = "EqHash.EqHash.$PrimWitness";
pub(super) const FRAG_BITS: u32 = 5;
const FRAG_MASK: u32 = 31;
pub(super) const MAX_SHIFT: u32 = 30;
const PRIM_HASH_DICT_KEY: &str = "$prim_hash";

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

#[inline(never)]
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
        HamtIntrinsic::Collect => {
            let mode = expect_int(&args[0])?;
            collect_entries(heap, &args[1], mode, fuel)
        }
        HamtIntrinsic::Build => {
            let Value::Bool(is_set) = args[0] else {
                return Err(unsupported("expected Bool for Hamt.Build"));
            };
            let tag = if is_set { SET_TAG } else { MAP_TAG };
            hamt_tree::build_collection(heap, tag, &args[1], &args[2], fuel)
        }
        HamtIntrinsic::PrimInsert => {
            hamt_prim::prim_insert_coll(heap, &args[2], &args[0], &args[1], fuel)
        }
        HamtIntrinsic::PrimRemove => hamt_prim::prim_remove_coll(heap, &args[1], &args[0], fuel),
        HamtIntrinsic::PrimGet => hamt_prim::prim_get(heap, &args[1], &args[0], fuel),
        HamtIntrinsic::PrimHas => hamt_prim::prim_has(heap, &args[1], &args[0], fuel),
        HamtIntrinsic::PrimInsertMany => {
            hamt_prim::prim_insert_many(heap, &args[0], &args[1], fuel)
        }
        HamtIntrinsic::PrimRemoveMany => {
            hamt_prim::prim_remove_many(heap, &args[0], &args[1], fuel)
        }
        HamtIntrinsic::PrimUnion => hamt_prim::prim_union(heap, &args[0], &args[1], fuel),
        HamtIntrinsic::SessionBegin => transient_hamt::session_begin(heap, &args[0]),
        HamtIntrinsic::SessionIsPrim => transient_hamt::session_is_prim(heap, &args[0]),
        HamtIntrinsic::SessionWitness => transient_hamt::session_witness(heap, &args[0]),
        HamtIntrinsic::SessionPrimInsert => {
            transient_hamt::session_prim_insert(heap, &args[0], &args[1], &args[2], fuel)
        }
        HamtIntrinsic::SessionPrimRemove => {
            transient_hamt::session_prim_remove(heap, &args[0], &args[1], fuel)
        }
        HamtIntrinsic::SessionPrimGet => {
            transient_hamt::session_prim_get(heap, &args[0], &args[1], fuel)
        }
        HamtIntrinsic::SessionLookupBucket => {
            transient_hamt::session_lookup_bucket(heap, &args[0], &args[1], fuel)
        }
        HamtIntrinsic::SessionInsertFresh => {
            transient_hamt::session_insert_fresh(heap, &args[0], &args[1], &args[2], &args[3], fuel)
        }
        HamtIntrinsic::SessionSetBucket => {
            transient_hamt::session_set_bucket(heap, &args[0], &args[1], &args[2], &args[3], fuel)
        }
        HamtIntrinsic::SessionFreeze => transient_hamt::session_freeze(heap, &args[0]),
        HamtIntrinsic::SessionAbort => transient_hamt::session_abort(heap, &args[0]),
        HamtIntrinsic::TrieSessionBegin => transient_trie::session_begin(heap, &args[0]),
        HamtIntrinsic::TrieSessionInsert => {
            transient_trie::session_insert(heap, &args[0], &args[1], &args[2], fuel)
        }
        HamtIntrinsic::TrieSessionRemove => {
            transient_trie::session_remove(heap, &args[0], &args[1], fuel)
        }
        HamtIntrinsic::TrieSessionGet => {
            transient_trie::session_get(heap, &args[0], &args[1], fuel)
        }
        HamtIntrinsic::TrieSessionFreeze => transient_trie::session_freeze(heap, &args[0], fuel),
        HamtIntrinsic::TrieSessionAbort => transient_trie::session_abort(heap, &args[0]),
        HamtIntrinsic::HashRingSessionBegin => transient_ring::session_begin(heap, &args[0], fuel),
        HamtIntrinsic::HashRingSessionKey => transient_ring::session_key(heap, &args[0]),
        HamtIntrinsic::HashRingSessionAdd => {
            transient_ring::session_add(heap, &args[0], &args[1], &args[2], &args[3], fuel)
        }
        HamtIntrinsic::HashRingSessionRemove => {
            transient_ring::session_remove(heap, &args[0], &args[1], fuel)
        }
        HamtIntrinsic::HashRingSessionFreeze => {
            transient_ring::session_freeze(heap, &args[0], fuel)
        }
        HamtIntrinsic::HashRingSessionAbort => transient_ring::session_abort(heap, &args[0]),
    }
}

fn is_prim_dict(heap: &Heap, dict: &Value) -> Result<Value, Error> {
    let Value::Object(tok) = dict else {
        return Ok(Value::Bool(false));
    };
    let Data::Dictionary(entries) = &heap.object(tok.id())?.data else {
        return Ok(Value::Bool(false));
    };
    Ok(Value::Bool(
        entries
            .iter()
            .any(|(label, _)| *label == PRIM_HASH_DICT_KEY),
    ))
}

pub(super) fn dup_pair(heap: &mut Heap, key: &Value, val: &Value) -> Result<(Value, Value), Error> {
    let k = heap.dup(key)?;
    match heap.dup(val) {
        Ok(v) => Ok((k, v)),
        Err(err) => {
            let _ = heap.drop_value(k);
            Err(err)
        }
    }
}

pub(super) fn extract_collection(
    heap: &Heap,
    val: &Value,
) -> Result<(&'static str, Value, Value, i32), Error> {
    let (tag_str, fields): (&str, &[Value]) = match val {
        Value::Object(tok) => match &heap.object(tok.id())?.data {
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
    alloc_tagged(heap, tag, vec![witness, root, Value::Int(size)])
}

pub(super) fn extract_root_rep(heap: &Heap, val: &Value) -> Result<Value, Error> {
    if matches!(val, Value::Unit) {
        return Ok(Value::Unit);
    }
    if let Value::Object(tok) = val {
        match &heap.object(tok.id())?.data {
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
    Ok(matches!(heap.object(tok.id())?.data, Data::HamtLeaf { .. }))
}

pub(super) fn is_unique_node(heap: &Heap, val: &Value) -> Result<bool, Error> {
    let Value::Object(tok) = val else {
        return Ok(false);
    };
    heap.is_unique_reusable(tok.id())
}

pub(super) fn is_writable_node(heap: &Heap, id: ObjectId, mode: EditMode) -> Result<bool, Error> {
    if !heap.is_unique_reusable(id)? {
        return Ok(false);
    }
    match mode {
        EditMode::Persistent => Ok(true),
        EditMode::Session(tok) => {
            let node_tok = match &heap.object(id)?.data {
                Data::HamtLeaf { edit_token, .. } | Data::HamtBranch { edit_token, .. } => {
                    *edit_token
                }
                _ => return Ok(false),
            };
            Ok(tok != 0 && node_tok == tok)
        }
    }
}

pub(super) fn is_prim_witness(heap: &Heap, witness: &Value) -> bool {
    match witness {
        Value::Object(tok) => heap.object(tok.id()).is_ok_and(|obj| {
            matches!(
                &obj.data,
                Data::Tagged {
                    tag,
                    ordinary_fields: 2,
                    fields,
                    ..
                } if tag == PRIM_WITNESS_TAG && fields.len() == 2
            )
        }),
        Value::Aggregate {
            tag,
            ordinary_fields: 2,
            fields,
        } => tag == PRIM_WITNESS_TAG && fields.len() == 2,
        _ => false,
    }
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
            Value::Object(tok) => match &heap.object(tok.id())?.data {
                Data::HamtLeaf { hash: h, .. } => return Ok((*h == hash).then_some(tok.id())),
                Data::HamtBranch {
                    bitmap, children, ..
                } => {
                    charge(fuel, 1)?;
                    if shift > MAX_SHIFT {
                        return Err(unsupported("corrupt HAMT depth"));
                    }
                    let f = frag(hash, shift);
                    if bitmap & bit_pos(f) == 0 {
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
    let mut stack = vec![root_tok.id()];
    while let Some(id) = stack.pop() {
        charge(fuel, 1)?;
        match &heap.object(id)?.data {
            Data::HamtLeaf { hash, entries, .. } => {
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
                    stack.push(ctok.id());
                }
            }
            _ => return Err(unsupported("expected HAMT node")),
        }
    }
    Ok(out)
}

fn collect_entries(
    heap: &mut Heap,
    source: &Value,
    mode: i32,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let root_rep = extract_root_rep(heap, source)?;
    let entries = dfs_entry_reps(heap, &root_rep, fuel)?;
    let mut out = Vec::with_capacity(entries.len());
    for (hash, kr, vr) in &entries {
        let item = match mode {
            1 => heap.dup(kr),
            2 => heap.dup(vr),
            0 | 3 => dup_pair(heap, kr, vr).and_then(|(k, v)| {
                let fields = if mode == 0 {
                    vec![k, v]
                } else {
                    vec![Value::Int(to_i32(*hash)), k, v]
                };
                alloc_tuple(heap, fields)
            }),
            _ => Err(unsupported("invalid Hamt.Collect mode")),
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
