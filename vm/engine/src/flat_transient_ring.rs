//! Engine `FlatHeap` bounded edit-token transient sessions for `HashRing`.

use std::collections::BTreeSet;
use std::mem;

use flick_vm_core::Error;
use flick_vm_core::flat::cold::ColdObject;
use flick_vm_core::flat::layout::{
    OBJ_AGGREGATE, OBJ_FLAG_COLD_PAYLOAD, OBJ_TAGGED, word0_flags, word0_kind, word1_aux_id,
};
use flick_vm_core::flat::transient_session::FlatTransientSessionData;
use flick_vm_core::flat::{FlatHeap, FlatVal, TAG_NONE, TAG_SOME, intern_field, intern_tag};
use flick_vm_stdlib::primitives::{hash_signed, hash_utf16_units};

use super::flat_hamt_hash::{
    alloc_list, alloc_tagged_checked, alloc_tuple, flat_charge, read_tuple_3, slice_vals,
    unsupported,
};

const RING_TAG: &str = "HashRing.HashRing.HashRing";

fn read_tagged_field(heap: &FlatHeap, val: FlatVal, idx: usize) -> Result<FlatVal, Error> {
    let ptr = heap.check_ptr(val)?;
    let w0 = heap.word0(ptr);
    let kind = word0_kind(w0);
    if kind != OBJ_TAGGED && kind != OBJ_AGGREGATE {
        return Err(Error::ExpectedObject);
    }
    if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
        Ok(heap.slot(ptr, idx))
    } else if let Some(ColdObject::LargeAggregate { fields, .. }) =
        heap.cold_get(word1_aux_id(heap.word1(ptr)))
    {
        Ok(fields[idx])
    } else {
        Err(Error::ExpectedObject)
    }
}

fn expect_float(heap: &FlatHeap, val: FlatVal) -> Result<f64, Error> {
    if let Some(i) = val.as_int() {
        return Ok(f64::from(i));
    }
    heap.as_float(val)
}

fn string_lossy(heap: &mut FlatHeap, val: FlatVal) -> Result<String, Error> {
    if let Ok(s) = heap.string_slice(val) {
        return Ok(s.to_owned());
    }
    match heap.string_units(val)? {
        flick_vm_core::StringUnits::Ascii(bytes) => Ok(String::from_utf8_lossy(bytes).into_owned()),
        flick_vm_core::StringUnits::Utf16(units) => Ok(String::from_utf16_lossy(units)),
    }
}

fn fmax(a: f64, b: f64) -> f64 {
    if a >= b { a } else { b }
}

#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "matches Int.truncate (Float.round (weight * base)) for positive finite weights"
)]
fn point_count(weight: f64, base: f64) -> usize {
    let prod = weight * base;
    if !prod.is_finite() || prod <= 0.0 {
        return 0;
    }
    let rounded = (prod + 0.5).floor();
    if rounded <= 0.0 {
        0
    } else if rounded >= f64::from(i32::MAX) {
        i32::MAX as usize
    } else {
        (rounded as i32).max(0) as usize
    }
}

fn extract_weight_opt(heap: &mut FlatHeap, opts: FlatVal) -> Result<f64, Error> {
    let opt = heap.record_field_by_id(opts, intern_field("weight"), None)?;
    let (tag, _, _) = heap.tagged_info(opt)?;
    let w = if tag == TAG_SOME {
        let inner = read_tagged_field(heap, opt, 0)?;
        expect_float(heap, inner)?
    } else if tag == TAG_NONE {
        1.0
    } else {
        heap.drop_val(opt)?;
        return Err(unsupported("expected Option Float for HashRing weight"));
    };
    heap.drop_val(opt)?;
    Ok(fmax(w, 0.1))
}

pub(super) fn session_begin(
    heap: &mut FlatHeap,
    ring: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let (tag, _, _) = heap.tagged_info(ring)?;
    if tag.as_str() != RING_TAG {
        return Err(unsupported("expected HashRing.HashRing.HashRing"));
    }
    let rec = read_tagged_field(heap, ring, 0)?;
    let base_v = heap.record_field_by_id(rec, intern_field("base"), None)?;
    let base = expect_float(heap, base_v)?;
    heap.drop_val(base_v)?;
    let nodes_val = heap.record_field_by_id(rec, intern_field("nodes"), None)?;
    let node_items = slice_vals(heap, nodes_val)?;
    if let Err(err) = flat_charge(fuel, node_items.len().max(1)) {
        let _ = heap.drop_val(nodes_val);
        return Err(err);
    }
    let key_fn = heap.record_field_by_id(rec, intern_field("key"), None)?;
    let orig_points = heap.record_field_by_id(rec, intern_field("points"), None)?;
    let orig_hashes = heap.record_field_by_id(rec, intern_field("hashes"), None)?;
    let mut nodes = Vec::with_capacity(node_items.len());
    for item in node_items {
        let (name_v, node_v, w_v) = read_tuple_3(heap, item)?;
        let name = string_lossy(heap, name_v)?;
        let w = expect_float(heap, w_v)?;
        let owned = heap.dup(node_v)?;
        nodes.push((name, owned, w));
    }
    heap.drop_val(nodes_val)?;
    let token = heap.next_edit_token();
    heap.record_transient_session();
    heap.alloc_transient_session(FlatTransientSessionData::HashRing {
        active: true,
        token,
        key_fn,
        base,
        nodes,
        orig_points,
        orig_hashes,
        removed_names: Vec::new(),
        dirty_nodes: Vec::new(),
        dirty: false,
    })
}

pub(super) fn session_key(heap: &mut FlatHeap, sess: FlatVal) -> Result<FlatVal, Error> {
    let kf = {
        let FlatTransientSessionData::HashRing {
            active,
            token,
            key_fn,
            ..
        } = heap.transient_session_ref(sess)?
        else {
            return Err(unsupported("expected transient HashRing session"));
        };
        if !*active || *token == 0 {
            return Err(unsupported("transient HashRing session already closed"));
        }
        *key_fn
    };
    heap.dup(kf)
}

pub(super) fn session_add(
    heap: &mut FlatHeap,
    opts: FlatVal,
    node: FlatVal,
    name_val: FlatVal,
    sess: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    flat_charge(fuel, 1)?;
    let weight = extract_weight_opt(heap, opts)?;
    let name = string_lossy(heap, name_val)?;
    let v1 = heap.dup(node)?;
    let v2 = match heap.dup(node) {
        Ok(v) => v,
        Err(err) => {
            let _ = heap.drop_val(v1);
            return Err(err);
        }
    };
    let mut dropped = Vec::new();
    {
        let FlatTransientSessionData::HashRing {
            active,
            token,
            nodes,
            removed_names,
            dirty_nodes,
            dirty,
            ..
        } = heap.transient_session_mut(sess)?
        else {
            let _ = heap.drop_values(vec![v1, v2]);
            return Err(unsupported("expected transient HashRing session"));
        };
        if !*active || *token == 0 {
            let _ = heap.drop_values(vec![v1, v2]);
            return Err(unsupported("transient HashRing session already closed"));
        }
        if let Some((_, old_v, old_w)) = nodes.iter_mut().find(|(n, _, _)| n == &name) {
            dropped.push(mem::replace(old_v, v1));
            *old_w = weight;
            if !removed_names.iter().any(|r| r == &name) {
                removed_names.push(name.clone());
            }
        } else {
            nodes.push((name.clone(), v1, weight));
        }
        if let Some((_, old_dv, old_dw)) = dirty_nodes.iter_mut().find(|(n, _, _)| n == &name) {
            dropped.push(mem::replace(old_dv, v2));
            *old_dw = weight;
        } else {
            dirty_nodes.push((name, v2, weight));
        }
        *dirty = true;
    }
    if !dropped.is_empty() {
        heap.drop_values(dropped)?;
    }
    heap.record_transient_in_place_edit();
    Ok(FlatVal::UNIT)
}

pub(super) fn session_remove(
    heap: &mut FlatHeap,
    name_val: FlatVal,
    sess: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    flat_charge(fuel, 1)?;
    let name = string_lossy(heap, name_val)?;
    let mut dropped = Vec::new();
    {
        let FlatTransientSessionData::HashRing {
            active,
            token,
            nodes,
            removed_names,
            dirty_nodes,
            dirty,
            ..
        } = heap.transient_session_mut(sess)?
        else {
            return Err(unsupported("expected transient HashRing session"));
        };
        if !*active || *token == 0 {
            return Err(unsupported("transient HashRing session already closed"));
        }
        let mut i = 0;
        while i < nodes.len() {
            if nodes[i].0 == name {
                let (_, v, _) = nodes.remove(i);
                dropped.push(v);
            } else {
                i += 1;
            }
        }
        let mut j = 0;
        while j < dirty_nodes.len() {
            if dirty_nodes[j].0 == name {
                let (_, v, _) = dirty_nodes.remove(j);
                dropped.push(v);
            } else {
                j += 1;
            }
        }
        if !removed_names.iter().any(|r| r == &name) {
            removed_names.push(name);
        }
        *dirty = true;
    }
    if !dropped.is_empty() {
        heap.drop_values(dropped)?;
    }
    heap.record_transient_in_place_edit();
    Ok(FlatVal::UNIT)
}

pub(super) fn session_freeze(
    heap: &mut FlatHeap,
    sess: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let (key_fn, base, nodes, orig_points, orig_hashes, removed_names, dirty_nodes, dirty) = {
        let FlatTransientSessionData::HashRing {
            active,
            token,
            key_fn,
            base,
            nodes,
            orig_points,
            orig_hashes,
            removed_names,
            dirty_nodes,
            dirty,
        } = heap.transient_session_mut(sess)?
        else {
            return Err(unsupported("expected transient HashRing session"));
        };
        if !*active || *token == 0 {
            return Err(unsupported("transient HashRing session already closed"));
        }
        *active = false;
        *token = 0;
        (
            mem::replace(key_fn, FlatVal::UNIT),
            *base,
            mem::take(nodes),
            mem::replace(orig_points, FlatVal::UNIT),
            mem::replace(orig_hashes, FlatVal::UNIT),
            mem::take(removed_names),
            mem::take(dirty_nodes),
            *dirty,
        )
    };
    let (points_val, hashes_val) = if dirty {
        let res = rebuild_points(heap, base, orig_points, &removed_names, &dirty_nodes, fuel);
        let mut drop = vec![orig_points, orig_hashes];
        drop.extend(dirty_nodes.into_iter().map(|(_, v, _)| v));
        match res {
            Ok(pair) => {
                heap.drop_values(drop)?;
                pair
            }
            Err(err) => {
                drop.push(key_fn);
                drop.extend(nodes.into_iter().map(|(_, v, _)| v));
                let _ = heap.drop_values(drop);
                return Err(err);
            }
        }
    } else {
        let extra: Vec<FlatVal> = dirty_nodes.into_iter().map(|(_, v, _)| v).collect();
        if !extra.is_empty() {
            heap.drop_values(extra)?;
        }
        (orig_points, orig_hashes)
    };
    let nodes_list = match alloc_nodes(heap, nodes) {
        Ok(list) => list,
        Err(err) => {
            let _ = heap.drop_values(vec![key_fn, points_val, hashes_val]);
            return Err(err);
        }
    };
    let base_v = heap.from_float(base);
    let rec = heap.alloc_record_named(vec![
        (intern_field("key"), key_fn),
        (intern_field("base"), base_v),
        (intern_field("nodes"), nodes_list),
        (intern_field("points"), points_val),
        (intern_field("hashes"), hashes_val),
    ]);
    alloc_tagged_checked(heap, intern_tag(RING_TAG), &[rec])
}

fn alloc_nodes(heap: &mut FlatHeap, nodes: Vec<(String, FlatVal, f64)>) -> Result<FlatVal, Error> {
    let mut tuples = Vec::with_capacity(nodes.len());
    let mut rest = nodes.into_iter();
    while let Some((name, val, weight)) = rest.next() {
        let name_v = heap.alloc_string(name);
        let w_v = heap.from_float(weight);
        match alloc_tuple(heap, &[name_v, val, w_v]) {
            Ok(tuple) => tuples.push(tuple),
            Err(err) => {
                tuples.extend(rest.map(|(_, v, _)| v));
                let _ = heap.drop_values(tuples);
                return Err(err);
            }
        }
    }
    alloc_list(heap, &tuples)
}

/// A point of the ring being rebuilt: its hash, the node's name, the node and its weight.
type RingPoint = (i32, String, FlatVal, f64);

/// Appends the kept points and those of the new nodes. On an error `pts` holds
/// the nodes taken so far, and the caller releases them.
fn collect_points(
    heap: &mut FlatHeap,
    base: f64,
    orig_points: FlatVal,
    removed_names: &[String],
    dirty_nodes: &[(String, FlatVal, f64)],
    pts: &mut Vec<RingPoint>,
    fuel: &mut u64,
) -> Result<(), Error> {
    let removed: BTreeSet<&str> = removed_names.iter().map(String::as_str).collect();
    let orig_items = slice_vals(heap, orig_points)?;
    flat_charge(fuel, orig_items.len().max(1))?;
    pts.reserve(orig_items.len());
    for item in orig_items {
        let name_v = read_tagged_field(heap, item, 1)?;
        let name = string_lossy(heap, name_v)?;
        if removed.contains(name.as_str()) {
            continue;
        }
        let h_v = read_tagged_field(heap, item, 0)?;
        let h = h_v.as_int().ok_or(Error::ExpectedInt)?;
        let val_rep = read_tagged_field(heap, item, 2)?;
        let w = expect_float(heap, read_tagged_field(heap, item, 3)?)?;
        pts.push((h, name, heap.dup(val_rep)?, w));
    }
    for (name, val, weight) in dirty_nodes {
        let count = point_count(*weight, base);
        flat_charge(fuel, count.max(1))?;
        for at in 0..count {
            let h = hash_str(&format!("{name}:{}", at + 1), fuel)?;
            pts.push((h, name.clone(), heap.dup(*val)?, *weight));
        }
    }
    Ok(())
}

fn rebuild_points(
    heap: &mut FlatHeap,
    base: f64,
    orig_points: FlatVal,
    removed_names: &[String],
    dirty_nodes: &[(String, FlatVal, f64)],
    fuel: &mut u64,
) -> Result<(FlatVal, FlatVal), Error> {
    let mut pts = Vec::new();
    if let Err(err) = collect_points(
        heap,
        base,
        orig_points,
        removed_names,
        dirty_nodes,
        &mut pts,
        fuel,
    ) {
        let _ = heap.drop_values(pts.into_iter().map(|(_, _, v, _)| v).collect());
        return Err(err);
    }
    pts.sort_by(|(h1, n1, _, _), (h2, n2, _, _)| {
        h1.cmp(h2)
            .then_with(|| n1.encode_utf16().cmp(n2.encode_utf16()))
    });
    let mut point_vals = Vec::with_capacity(pts.len());
    let mut hash_vals = Vec::with_capacity(pts.len());
    let mut iter = pts.into_iter();
    while let Some((h, name, val, weight)) = iter.next() {
        hash_vals.push(FlatVal::from_int(h));
        let name_v = heap.alloc_string(name);
        let w_v = heap.from_float(weight);
        match alloc_tuple(heap, &[FlatVal::from_int(h), name_v, val, w_v]) {
            Ok(t) => point_vals.push(t),
            Err(err) => {
                let mut drop = point_vals;
                drop.extend(iter.map(|(_, _, v, _)| v));
                let _ = heap.drop_values(drop);
                return Err(err);
            }
        }
    }
    let points_list = alloc_list(heap, &point_vals)?;
    let hashes_list = match alloc_list(heap, &hash_vals) {
        Ok(l) => l,
        Err(err) => {
            let _ = heap.drop_val(points_list);
            return Err(err);
        }
    };
    Ok((points_list, hashes_list))
}

fn hash_str(text: &str, fuel: &mut u64) -> Result<i32, Error> {
    flat_charge(fuel, text.len())?;
    let units: Vec<u16> = text.encode_utf16().collect();
    let raw = hash_utf16_units(&units, || flat_charge(fuel, 1))?;
    Ok(hash_signed(raw))
}

pub(super) fn session_abort(heap: &mut FlatHeap, sess: FlatVal) -> Result<FlatVal, Error> {
    let mut drop = Vec::new();
    {
        let FlatTransientSessionData::HashRing {
            active,
            token,
            key_fn,
            nodes,
            orig_points,
            orig_hashes,
            removed_names,
            dirty_nodes,
            dirty,
            ..
        } = heap.transient_session_mut(sess)?
        else {
            return Err(unsupported("expected transient HashRing session"));
        };
        *active = false;
        *token = 0;
        *dirty = false;
        removed_names.clear();
        drop.push(mem::replace(key_fn, FlatVal::UNIT));
        drop.push(mem::replace(orig_points, FlatVal::UNIT));
        drop.push(mem::replace(orig_hashes, FlatVal::UNIT));
        for (_, v, _) in mem::take(nodes) {
            drop.push(v);
        }
        for (_, v, _) in mem::take(dirty_nodes) {
            drop.push(v);
        }
    }
    heap.drop_values(drop)?;
    Ok(FlatVal::UNIT)
}
