//! Native `FlatHeap` execution for all [`HamtIntrinsic`] operations.
//!
//! Operates directly on `ColdObject::HamtLeaf` / `ColdObject::HamtBranch` inside
//! `FlatHeap` without marshaling the HAMT DAG to a temporary cold heap.

use flick_core::ir::memory::HamtIntrinsic;
use flick_vm_core::Error;
use flick_vm_core::flat::{FlatHeap, FlatVal};

use super::flat_hamt_hash::{
    MAP_TAG_NAME, SET_TAG_NAME, alloc_list, alloc_option_none, alloc_option_some, alloc_tuple,
    extract_collection, extract_root_rep, flat_charge, flat_equal, flat_hash, is_prim_dict,
    is_prim_hash_map, read_tuple_2, read_tuple_3, slice_vals, to_i32, to_u32, unsupported,
    wrap_collection,
};
use super::flat_hamt_tree::{
    CollisionPolicy, EditMode, InsertOp, NodeUpdate, dfs_entries, find_leaf, insert_node,
    remove_node,
};
use super::{flat_transient_hamt, flat_transient_ring, flat_transient_trie};

fn policy_for_tag(tag_name: &str) -> CollisionPolicy {
    if tag_name == MAP_TAG_NAME {
        CollisionPolicy::Replace
    } else {
        CollisionPolicy::KeepExisting
    }
}

fn finish_coll_update(
    heap: &mut FlatHeap,
    tag_name: &str,
    witness: FlatVal,
    coll: FlatVal,
    coll_unique: bool,
    upd: NodeUpdate,
    next_size: i32,
) -> Result<FlatVal, Error> {
    match upd {
        NodeUpdate::Unchanged => heap.dup(coll),
        NodeUpdate::MutatedInPlace => heap.hamt_inplace_update_collection(coll, None, next_size),
        NodeUpdate::Replaced(next_root) => {
            if coll_unique {
                heap.hamt_inplace_update_collection(coll, Some(next_root), next_size)
            } else {
                wrap_collection(heap, tag_name, witness, next_root, next_size)
            }
        }
    }
}

fn dup_pair(heap: &mut FlatHeap, k: FlatVal, v: FlatVal) -> Result<(FlatVal, FlatVal), Error> {
    let dk = heap.dup(k)?;
    match heap.dup(v) {
        Ok(dv) => Ok((dk, dv)),
        Err(err) => {
            let _ = heap.drop_val(dk);
            Err(err)
        }
    }
}

pub(super) fn eval_hamt_flat(
    heap: &mut FlatHeap,
    op: HamtIntrinsic,
    args: &[FlatVal],
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    flat_charge(fuel, 1)?;
    match op {
        HamtIntrinsic::IsPrimDict => Ok(FlatVal::from_bool(is_prim_dict(heap, args[0]))),
        HamtIntrinsic::LookupBucket => lookup_bucket(heap, args[0], args[1], fuel),
        HamtIntrinsic::InsertFresh => insert_fresh(heap, args[0], args[1], args[2], args[3], fuel),
        HamtIntrinsic::SetBucket => set_bucket(heap, args[0], args[1], args[2], fuel),
        HamtIntrinsic::Size => {
            let (_, _, _, _, size) = extract_collection(heap, args[0])?;
            Ok(FlatVal::from_int(size))
        }
        HamtIntrinsic::Collect => {
            let mode = args[0]
                .as_int()
                .ok_or_else(|| unsupported("expected Int collect mode"))?;
            collect_entries(heap, args[1], mode, fuel)
        }
        HamtIntrinsic::Build => {
            let Some(is_set) = args[0].as_bool() else {
                return Err(unsupported("expected Bool for Hamt.Build"));
            };
            let tag_name = if is_set { SET_TAG_NAME } else { MAP_TAG_NAME };
            build_collection(heap, tag_name, args[1], args[2], fuel)
        }
        HamtIntrinsic::PrimInsert => prim_insert(heap, args[2], args[0], args[1], fuel),
        HamtIntrinsic::PrimRemove => prim_remove(heap, args[1], args[0], fuel),
        HamtIntrinsic::PrimGet => prim_get(heap, args[1], args[0], fuel),
        HamtIntrinsic::PrimHas => prim_has(heap, args[1], args[0], fuel),
        HamtIntrinsic::PrimInsertMany => prim_insert_many(heap, args[0], args[1], fuel),
        HamtIntrinsic::PrimRemoveMany => prim_remove_many(heap, args[0], args[1], fuel),
        HamtIntrinsic::PrimUnion => prim_union(heap, args[0], args[1], fuel),
        HamtIntrinsic::SessionBegin => flat_transient_hamt::session_begin(heap, args[0]),
        HamtIntrinsic::SessionIsPrim => flat_transient_hamt::session_is_prim(heap, args[0]),
        HamtIntrinsic::SessionWitness => flat_transient_hamt::session_witness(heap, args[0]),
        HamtIntrinsic::SessionPrimInsert => {
            flat_transient_hamt::session_prim_insert(heap, args[0], args[1], args[2], fuel)
        }
        HamtIntrinsic::SessionPrimRemove => {
            flat_transient_hamt::session_prim_remove(heap, args[0], args[1], fuel)
        }
        HamtIntrinsic::SessionPrimGet => {
            flat_transient_hamt::session_prim_get(heap, args[0], args[1], fuel)
        }
        HamtIntrinsic::SessionLookupBucket => {
            flat_transient_hamt::session_lookup_bucket(heap, args[0], args[1], fuel)
        }
        HamtIntrinsic::SessionInsertFresh => flat_transient_hamt::session_insert_fresh(
            heap, args[0], args[1], args[2], args[3], fuel,
        ),
        HamtIntrinsic::SessionSetBucket => {
            flat_transient_hamt::session_set_bucket(heap, args[0], args[1], args[2], args[3], fuel)
        }
        HamtIntrinsic::SessionFreeze => flat_transient_hamt::session_freeze(heap, args[0]),
        HamtIntrinsic::SessionAbort => flat_transient_hamt::session_abort(heap, args[0]),
        HamtIntrinsic::TrieSessionBegin => flat_transient_trie::session_begin(heap, args[0]),
        HamtIntrinsic::TrieSessionInsert => {
            flat_transient_trie::session_insert(heap, args[0], args[1], args[2], fuel)
        }
        HamtIntrinsic::TrieSessionRemove => {
            flat_transient_trie::session_remove(heap, args[0], args[1], fuel)
        }
        HamtIntrinsic::TrieSessionGet => {
            flat_transient_trie::session_get(heap, args[0], args[1], fuel)
        }
        HamtIntrinsic::TrieSessionFreeze => {
            flat_transient_trie::session_freeze(heap, args[0], fuel)
        }
        HamtIntrinsic::TrieSessionAbort => flat_transient_trie::session_abort(heap, args[0]),
        HamtIntrinsic::HashRingSessionBegin => {
            flat_transient_ring::session_begin(heap, args[0], fuel)
        }
        HamtIntrinsic::HashRingSessionKey => flat_transient_ring::session_key(heap, args[0]),
        HamtIntrinsic::HashRingSessionAdd => {
            flat_transient_ring::session_add(heap, args[0], args[1], args[2], args[3], fuel)
        }
        HamtIntrinsic::HashRingSessionRemove => {
            flat_transient_ring::session_remove(heap, args[0], args[1], fuel)
        }
        HamtIntrinsic::HashRingSessionFreeze => {
            flat_transient_ring::session_freeze(heap, args[0], fuel)
        }
        HamtIntrinsic::HashRingSessionAbort => flat_transient_ring::session_abort(heap, args[0]),
    }
}

pub(super) fn lookup_bucket(
    heap: &mut FlatHeap,
    root: FlatVal,
    hash_val: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let hash = to_u32(hash_val.as_int().ok_or(Error::ExpectedInt)?);
    let Some(leaf) = find_leaf(heap, root, hash, fuel)? else {
        return alloc_option_none(heap);
    };
    let entries: Vec<(FlatVal, FlatVal)> = {
        let (_, slice) = heap.hamt_leaf_info(leaf)?;
        slice.to_vec()
    };
    flat_charge(fuel, entries.len())?;
    let mut pairs = Vec::with_capacity(entries.len());
    for (kr, vr) in entries {
        match dup_pair(heap, kr, vr).and_then(|(k, v)| alloc_tuple(heap, &[k, v])) {
            Ok(pair) => pairs.push(pair),
            Err(err) => {
                heap.drop_values(pairs)?;
                return Err(err);
            }
        }
    }
    let list = alloc_list(heap, &pairs)?;
    alloc_option_some(heap, list)
}

fn insert_fresh(
    heap: &mut FlatHeap,
    root: FlatVal,
    hash_val: FlatVal,
    key: FlatVal,
    val: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let hash = to_u32(hash_val.as_int().ok_or(Error::ExpectedInt)?);
    let unique = heap.is_unique_node(root)?;
    let (upd, _) = insert_node(
        heap,
        root,
        0,
        hash,
        InsertOp::Fresh { key, val },
        unique,
        EditMode::Persistent,
        fuel,
    )?;
    match upd {
        NodeUpdate::Unchanged | NodeUpdate::MutatedInPlace => heap.dup(root),
        NodeUpdate::Replaced(next) => Ok(next),
    }
}

fn set_bucket(
    heap: &mut FlatHeap,
    root: FlatVal,
    hash_val: FlatVal,
    bucket: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let hash = to_u32(hash_val.as_int().ok_or(Error::ExpectedInt)?);
    let items = slice_vals(heap, bucket)?;
    flat_charge(fuel, items.len())?;
    let unique = heap.is_unique_node(root)?;
    let upd = if items.is_empty() {
        remove_node(
            heap,
            root,
            0,
            hash,
            None,
            unique,
            EditMode::Persistent,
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
            unique,
            EditMode::Persistent,
            fuel,
        )?
        .0
    };
    match upd {
        NodeUpdate::Unchanged | NodeUpdate::MutatedInPlace => heap.dup(root),
        NodeUpdate::Replaced(next) => Ok(next),
    }
}

fn collect_entries(
    heap: &mut FlatHeap,
    source: FlatVal,
    mode: i32,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let root = extract_root_rep(heap, source)?;
    let entries = dfs_entries(heap, root, fuel)?;
    let mut out = Vec::with_capacity(entries.len());
    for (hash, kr, vr) in entries {
        let item = match mode {
            1 => heap.dup(kr),
            2 => heap.dup(vr),
            0 | 3 => dup_pair(heap, kr, vr).and_then(|(k, v)| {
                if mode == 0 {
                    alloc_tuple(heap, &[k, v])
                } else {
                    alloc_tuple(heap, &[FlatVal::from_int(to_i32(hash)), k, v])
                }
            }),
            _ => Err(unsupported("invalid Hamt.Collect mode")),
        };
        match item {
            Ok(v) => out.push(v),
            Err(err) => {
                heap.drop_values(out)?;
                return Err(err);
            }
        }
    }
    alloc_list(heap, &out)
}

fn build_collection(
    heap: &mut FlatHeap,
    tag_name: &str,
    witness: FlatVal,
    hashed_list: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let items = slice_vals(heap, hashed_list)?;
    flat_charge(fuel, items.len())?;
    let mut triples = Vec::with_capacity(items.len());
    for item in items {
        let (hv, k, v) = read_tuple_3(heap, item)?;
        let h = to_u32(hv.as_int().ok_or(Error::ExpectedInt)?);
        triples.push((h, k, v));
    }
    let tok = heap.next_edit_token();
    heap.record_transient_session();
    let mode = EditMode::Session(tok);
    let mut acc_root = FlatVal::UNIT;
    for (h, kr, vr) in &triples {
        match insert_node(
            heap,
            acc_root,
            0,
            *h,
            InsertOp::Fresh { key: *kr, val: *vr },
            true,
            mode,
            fuel,
        ) {
            Ok((NodeUpdate::Unchanged | NodeUpdate::MutatedInPlace, _)) => {}
            Ok((NodeUpdate::Replaced(next), _)) => {
                heap.drop_val(acc_root)?;
                acc_root = next;
            }
            Err(err) => {
                let _ = heap.drop_val(acc_root);
                return Err(err);
            }
        }
    }
    let size = i32::try_from(triples.len()).unwrap_or(i32::MAX);
    wrap_collection(heap, tag_name, witness, acc_root, size)
}

pub(super) fn is_prim_map(heap: &FlatHeap, coll: FlatVal) -> bool {
    is_prim_hash_map(heap, coll)
}

fn prim_find_entry(
    heap: &mut FlatHeap,
    coll: FlatVal,
    key: FlatVal,
    fuel: &mut u64,
) -> Result<Option<FlatVal>, Error> {
    let hash = to_u32(flat_hash(heap, key, fuel)?);
    let root = {
        let (_, _, _, r, _) = extract_collection(heap, coll)?;
        r
    };
    let Some(leaf) = find_leaf(heap, root, hash, fuel)? else {
        return Ok(None);
    };
    let len = heap.hamt_leaf_info(leaf)?.1.len();
    for i in 0..len {
        let (ek, ev) = heap.hamt_leaf_info(leaf)?.1[i];
        flat_charge(fuel, 1)?;
        if flat_equal(heap, ek, key)? {
            return Ok(Some(ev));
        }
    }
    Ok(None)
}

/// Fused primitive-key `HashMap.get` lookup for [`crate::opcode::Instr::HamtGetBranch`].
///
/// Charges the same base and traversal fuel as `HamtIntrinsic::PrimGet`,
/// duplicates the found value only when `need_val` is `true`, and returns
/// `Ok(None)` on miss without allocating an `Option`.
pub(super) fn prim_get_branch(
    heap: &mut FlatHeap,
    coll: FlatVal,
    key: FlatVal,
    need_val: bool,
    fuel: &mut u64,
) -> Result<Option<FlatVal>, Error> {
    flat_charge(fuel, 1)?;
    match prim_find_entry(heap, coll, key, fuel)? {
        Some(vr) => {
            if need_val {
                Ok(Some(heap.dup(vr)?))
            } else {
                Ok(Some(FlatVal::UNIT))
            }
        }
        None => Ok(None),
    }
}

fn prim_get(
    heap: &mut FlatHeap,
    coll: FlatVal,
    key: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    match prim_find_entry(heap, coll, key, fuel)? {
        Some(vr) => {
            let owned = heap.dup(vr)?;
            alloc_option_some(heap, owned)
        }
        None => alloc_option_none(heap),
    }
}

fn prim_has(
    heap: &mut FlatHeap,
    coll: FlatVal,
    key: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    Ok(FlatVal::from_bool(
        prim_find_entry(heap, coll, key, fuel)?.is_some(),
    ))
}

fn prim_insert(
    heap: &mut FlatHeap,
    coll: FlatVal,
    key: FlatVal,
    val: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let hash = to_u32(flat_hash(heap, key, fuel)?);
    let (_, tag_name, witness, root, size) = extract_collection(heap, coll)?;
    let coll_unique = heap.is_unique_node(coll)?;
    let op = InsertOp::Prim {
        key,
        val,
        policy: policy_for_tag(tag_name),
    };
    let (upd, added) = insert_node(
        heap,
        root,
        0,
        hash,
        op,
        coll_unique,
        EditMode::Persistent,
        fuel,
    )?;
    let next_size = if added { size.wrapping_add(1) } else { size };
    finish_coll_update(heap, tag_name, witness, coll, coll_unique, upd, next_size)
}

fn prim_remove(
    heap: &mut FlatHeap,
    coll: FlatVal,
    key: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let hash = to_u32(flat_hash(heap, key, fuel)?);
    let (_, tag_name, witness, root, size) = extract_collection(heap, coll)?;
    let coll_unique = heap.is_unique_node(coll)?;
    let upd = remove_node(
        heap,
        root,
        0,
        hash,
        Some(key),
        coll_unique,
        EditMode::Persistent,
        fuel,
    )?;
    finish_coll_update(
        heap,
        tag_name,
        witness,
        coll,
        coll_unique,
        upd,
        size.wrapping_sub(1),
    )
}

fn fold_prim_inserts(
    heap: &mut FlatHeap,
    tag_name: &str,
    witness: FlatVal,
    root: FlatVal,
    mut size: i32,
    entries: &[(u32, FlatVal, FlatVal)],
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let policy = policy_for_tag(tag_name);
    let tok = heap.next_edit_token();
    heap.record_transient_session();
    let mode = EditMode::Session(tok);
    let mut acc_root = heap.dup(root)?;
    for &(hash, kr, vr) in entries {
        let op = InsertOp::Prim {
            key: kr,
            val: vr,
            policy,
        };
        match insert_node(heap, acc_root, 0, hash, op, true, mode, fuel) {
            Ok((NodeUpdate::Unchanged, _)) => {}
            Ok((NodeUpdate::MutatedInPlace, added)) => {
                if added {
                    size = size.wrapping_add(1);
                }
            }
            Ok((NodeUpdate::Replaced(next), added)) => {
                heap.drop_val(acc_root)?;
                acc_root = next;
                if added {
                    size = size.wrapping_add(1);
                }
            }
            Err(err) => {
                let _ = heap.drop_val(acc_root);
                return Err(err);
            }
        }
    }
    wrap_collection(heap, tag_name, witness, acc_root, size)
}

fn prim_insert_many(
    heap: &mut FlatHeap,
    items: FlatVal,
    coll: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let (_, tag_name, witness, root, size) = extract_collection(heap, coll)?;
    let item_vals = slice_vals(heap, items)?;
    if item_vals.is_empty() {
        return heap.dup(coll);
    }
    flat_charge(fuel, item_vals.len())?;
    let mut entries = Vec::with_capacity(item_vals.len());
    let is_map = tag_name == MAP_TAG_NAME;
    for item in item_vals {
        let (k, v) = if is_map {
            read_tuple_2(heap, item)?
        } else {
            (item, FlatVal::UNIT)
        };
        let h = to_u32(flat_hash(heap, k, fuel)?);
        entries.push((h, k, v));
    }
    fold_prim_inserts(heap, tag_name, witness, root, size, &entries, fuel)
}

fn prim_remove_many(
    heap: &mut FlatHeap,
    keys: FlatVal,
    coll: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let (_, tag_name, witness, root, mut size) = extract_collection(heap, coll)?;
    let key_vals = slice_vals(heap, keys)?;
    if key_vals.is_empty() {
        return heap.dup(coll);
    }
    flat_charge(fuel, key_vals.len())?;
    let tok = heap.next_edit_token();
    heap.record_transient_session();
    let mode = EditMode::Session(tok);
    let mut acc_root = heap.dup(root)?;
    for kr in key_vals {
        let hash = match flat_hash(heap, kr, fuel) {
            Ok(h) => to_u32(h),
            Err(err) => {
                let _ = heap.drop_val(acc_root);
                return Err(err);
            }
        };
        match remove_node(heap, acc_root, 0, hash, Some(kr), true, mode, fuel) {
            Ok(NodeUpdate::Unchanged) => {}
            Ok(NodeUpdate::MutatedInPlace) => {
                size = size.wrapping_sub(1);
            }
            Ok(NodeUpdate::Replaced(next)) => {
                heap.drop_val(acc_root)?;
                acc_root = next;
                size = size.wrapping_sub(1);
            }
            Err(err) => {
                let _ = heap.drop_val(acc_root);
                return Err(err);
            }
        }
    }
    wrap_collection(heap, tag_name, witness, acc_root, size)
}

fn prim_union(
    heap: &mut FlatHeap,
    left: FlatVal,
    right: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let (_, ltag, witness, lroot, size) = extract_collection(heap, left)?;
    let (_, rtag, _, rroot, rsize) = extract_collection(heap, right)?;
    if ltag != rtag {
        return Err(unsupported("HAMT union tag mismatch"));
    }
    if rsize == 0 {
        return heap.dup(left);
    }
    let right_entries = dfs_entries(heap, rroot, fuel)?;
    fold_prim_inserts(heap, ltag, witness, lroot, size, &right_entries, fuel)
}
