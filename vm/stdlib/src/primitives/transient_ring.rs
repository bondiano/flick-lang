//! Reference-tier (`Heap`) bounded edit-token transient sessions for `HashRing`.
//!
//! Batches `add` and `remove` mutations in place and hashes/sorts virtual ring
//! points once on `freeze`, producing a `HashRing.HashRing.HashRing` record
//! bit-for-bit identical to persistent `HashRing.fl`.

use std::collections::BTreeSet;
use std::mem;

use flick_core::ir::Lit;
use flick_vm_core::TransientSessionData;

use super::hamt_nodes::{alloc_list, alloc_tagged, alloc_tuple};
use super::list_ops::{expect_int, slice_reps};
use super::numeric;
use super::{Data, Error, Fuel, Heap, ObjectId, Value, charge, unsupported};

const RING_TAG: &str = "HashRing.HashRing.HashRing";

fn session_id(val: &Value) -> Result<ObjectId, Error> {
    let Value::Object(tok) = val else {
        return Err(unsupported("expected transient HashRing session"));
    };
    Ok(tok.id())
}

fn expect_float(val: &Value) -> Result<f64, Error> {
    match *val {
        Value::Float(f) => Ok(f),
        Value::Int(i) => Ok(f64::from(i)),
        _ => Err(Error::ExpectedFloat),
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

fn extract_weight_opt(heap: &Heap, opts: &Value) -> Result<f64, Error> {
    let opt = heap.named_field(opts, "weight")?;
    let w = match heap.tag(opt)? {
        "Prelude.Option.Some" => expect_float(heap.field(opt, 0)?)?,
        "Prelude.Option.None" => 1.0,
        _ => return Err(unsupported("expected Option Float for HashRing weight")),
    };
    Ok(fmax(w, 0.1))
}

pub(super) fn session_begin(heap: &mut Heap, ring: &Value, fuel: Fuel<'_>) -> Result<Value, Error> {
    if heap.tag(ring)? != RING_TAG {
        return Err(unsupported("expected HashRing.HashRing.HashRing"));
    }
    let rec = heap.field(ring, 0)?;
    let key_rep = heap.named_field(rec, "key")?.representation();
    let base = expect_float(heap.named_field(rec, "base")?)?;
    let nodes_rep = heap.named_field(rec, "nodes")?.representation();
    let points_rep = heap.named_field(rec, "points")?.representation();
    let hashes_rep = heap.named_field(rec, "hashes")?.representation();

    let node_items = slice_reps(heap, &nodes_rep)?;
    charge(fuel, node_items.len().max(1))?;
    let mut node_triples = Vec::with_capacity(node_items.len());
    for item in &node_items {
        let name = heap.string_lossy(heap.field(item, 0)?)?;
        let val_rep = heap.field(item, 1)?.representation();
        let w = expect_float(heap.field(item, 2)?)?;
        node_triples.push((name, val_rep, w));
    }

    let key_fn = heap.dup(&key_rep)?;
    let orig_points = match heap.dup(&points_rep) {
        Ok(p) => p,
        Err(err) => {
            let _ = heap.drop_value(key_fn);
            return Err(err);
        }
    };
    let orig_hashes = match heap.dup(&hashes_rep) {
        Ok(h) => h,
        Err(err) => {
            let _ = heap.drop_values(vec![key_fn, orig_points]);
            return Err(err);
        }
    };
    let mut nodes = Vec::with_capacity(node_triples.len());
    for (name, val_rep, w) in node_triples {
        match heap.dup(&val_rep) {
            Ok(v) => nodes.push((name, v, w)),
            Err(err) => {
                let mut drop = vec![key_fn, orig_points, orig_hashes];
                drop.extend(nodes.into_iter().map(|(_, v, _)| v));
                let _ = heap.drop_values(drop);
                return Err(err);
            }
        }
    }
    let token = heap.next_edit_token();
    heap.record_transient_session();
    heap.try_allocate(Data::TransientSession(Box::new(
        TransientSessionData::HashRing {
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
        },
    )))
}

pub(super) fn session_key(heap: &mut Heap, sess: &Value) -> Result<Value, Error> {
    let id = session_id(sess)?;
    let key_rep = {
        let Data::TransientSession(data) = &heap.object(id)?.data else {
            return Err(unsupported("expected transient HashRing session"));
        };
        let TransientSessionData::HashRing {
            active,
            token,
            key_fn,
            ..
        } = data.as_ref()
        else {
            return Err(unsupported("expected transient HashRing session"));
        };
        if !*active || *token == 0 {
            return Err(unsupported("transient HashRing session already closed"));
        }
        key_fn.representation()
    };
    heap.dup(&key_rep)
}

pub(super) fn session_add(
    heap: &mut Heap,
    opts: &Value,
    node: &Value,
    name_val: &Value,
    sess: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let id = session_id(sess)?;
    charge(fuel, 1)?;
    let weight = extract_weight_opt(heap, opts)?;
    let name = heap.string_lossy(name_val)?;
    let v1 = heap.dup(node)?;
    let v2 = match heap.dup(node) {
        Ok(v) => v,
        Err(err) => {
            let _ = heap.drop_value(v1);
            return Err(err);
        }
    };
    let mut dropped = Vec::new();
    {
        let Data::TransientSession(data) = &mut heap.object_mut(id)?.data else {
            let _ = heap.drop_values(vec![v1, v2]);
            return Err(unsupported("expected transient HashRing session"));
        };
        let TransientSessionData::HashRing {
            active,
            token,
            nodes,
            removed_names,
            dirty_nodes,
            dirty,
            ..
        } = data.as_mut()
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
    heap.refresh_object_bytes(id)?;
    Ok(Value::Unit)
}

pub(super) fn session_remove(
    heap: &mut Heap,
    name_val: &Value,
    sess: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let id = session_id(sess)?;
    charge(fuel, 1)?;
    let name = heap.string_lossy(name_val)?;
    let mut dropped = Vec::new();
    {
        let Data::TransientSession(data) = &mut heap.object_mut(id)?.data else {
            return Err(unsupported("expected transient HashRing session"));
        };
        let TransientSessionData::HashRing {
            active,
            token,
            nodes,
            removed_names,
            dirty_nodes,
            dirty,
            ..
        } = data.as_mut()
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
    heap.refresh_object_bytes(id)?;
    Ok(Value::Unit)
}

#[expect(
    clippy::too_many_lines,
    reason = "freezes HashRing session and rebuilds sorted ring points on demand"
)]
pub(super) fn session_freeze(
    heap: &mut Heap,
    sess: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let id = session_id(sess)?;
    let (key_fn, base, nodes, orig_points, orig_hashes, removed_names, dirty_nodes, dirty) = {
        let Data::TransientSession(data) = &mut heap.object_mut(id)?.data else {
            return Err(unsupported("expected transient HashRing session"));
        };
        let TransientSessionData::HashRing {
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
        } = data.as_mut()
        else {
            return Err(unsupported("expected transient HashRing session"));
        };
        if !*active || *token == 0 {
            return Err(unsupported("transient HashRing session already closed"));
        }
        *active = false;
        *token = 0;
        (
            mem::replace(key_fn, Value::Unit),
            *base,
            mem::take(nodes),
            mem::replace(orig_points, Value::Unit),
            mem::replace(orig_hashes, Value::Unit),
            mem::take(removed_names),
            mem::take(dirty_nodes),
            *dirty,
        )
    };
    heap.refresh_object_bytes(id)?;
    let (points_val, hashes_val) = if dirty {
        match rebuild_points(heap, base, &orig_points, &removed_names, &dirty_nodes, fuel) {
            Ok(res) => {
                let mut drop = vec![orig_points, orig_hashes];
                drop.extend(dirty_nodes.into_iter().map(|(_, v, _)| v));
                heap.drop_values(drop)?;
                res
            }
            Err(err) => {
                let mut drop = vec![key_fn, orig_points, orig_hashes];
                drop.extend(nodes.into_iter().map(|(_, v, _)| v));
                drop.extend(dirty_nodes.into_iter().map(|(_, v, _)| v));
                let _ = heap.drop_values(drop);
                return Err(err);
            }
        }
    } else {
        let mut extra = Vec::new();
        for (_, v, _) in dirty_nodes {
            extra.push(v);
        }
        if !extra.is_empty() {
            heap.drop_values(extra)?;
        }
        (orig_points, orig_hashes)
    };

    let mut node_tuples = Vec::with_capacity(nodes.len());
    let mut node_iter = nodes.into_iter();
    while let Some((name, val, weight)) = node_iter.next() {
        let name_v = match heap.literal(&Lit::String(name)) {
            Ok(s) => s,
            Err(err) => {
                let mut drop = vec![key_fn, points_val, hashes_val, val];
                drop.extend(node_tuples);
                drop.extend(node_iter.map(|(_, v, _)| v));
                let _ = heap.drop_values(drop);
                return Err(err);
            }
        };
        match alloc_tuple(heap, vec![name_v, val, Value::Float(weight)]) {
            Ok(t) => node_tuples.push(t),
            Err(err) => {
                let mut drop = vec![key_fn, points_val, hashes_val];
                drop.extend(node_tuples);
                drop.extend(node_iter.map(|(_, v, _)| v));
                let _ = heap.drop_values(drop);
                return Err(err);
            }
        }
    }
    let nodes_list = match alloc_list(heap, node_tuples) {
        Ok(l) => l,
        Err(err) => {
            let _ = heap.drop_values(vec![key_fn, points_val, hashes_val]);
            return Err(err);
        }
    };
    let rec = heap.record(vec![
        ("key".into(), key_fn),
        ("base".into(), Value::Float(base)),
        ("nodes".into(), nodes_list),
        ("points".into(), points_val),
        ("hashes".into(), hashes_val),
    ])?;
    alloc_tagged(heap, RING_TAG, vec![rec])
}

/// A point of the ring being rebuilt: its hash, the node's name, the node and its weight.
type RingPoint = (i32, String, Value, f64);

fn drop_points(heap: &mut Heap, points: Vec<RingPoint>) {
    let _ = heap.drop_values(points.into_iter().map(|(_, _, v, _)| v).collect());
}

/// Appends the kept points and those of the new nodes. On an error `pts` holds
/// the nodes taken so far, and the caller releases them.
fn collect_points(
    heap: &mut Heap,
    base: f64,
    orig_points: &Value,
    removed_names: &[String],
    dirty_nodes: &[(String, Value, f64)],
    pts: &mut Vec<RingPoint>,
    fuel: Fuel<'_>,
) -> Result<(), Error> {
    let removed: BTreeSet<&str> = removed_names.iter().map(String::as_str).collect();
    let orig_items = slice_reps(heap, orig_points)?;
    charge(fuel, orig_items.len().max(1))?;
    pts.reserve(orig_items.len());
    for item in &orig_items {
        let name = heap.string_lossy(heap.field(item, 1)?)?;
        if removed.contains(name.as_str()) {
            continue;
        }
        let h = expect_int(heap.field(item, 0)?)?;
        let val_rep = heap.field(item, 2)?.representation();
        let w = expect_float(heap.field(item, 3)?)?;
        pts.push((h, name, heap.dup(&val_rep)?, w));
    }
    for (name, val, weight) in dirty_nodes {
        let count = point_count(*weight, base);
        charge(fuel, count.max(1))?;
        for at in 0..count {
            let h = hash_str_ascii_or_utf16(&format!("{name}:{}", at + 1), fuel)?;
            pts.push((h, name.clone(), heap.dup(val)?, *weight));
        }
    }
    Ok(())
}

fn rebuild_points(
    heap: &mut Heap,
    base: f64,
    orig_points: &Value,
    removed_names: &[String],
    dirty_nodes: &[(String, Value, f64)],
    fuel: Fuel<'_>,
) -> Result<(Value, Value), Error> {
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
        drop_points(heap, pts);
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
        hash_vals.push(Value::Int(h));
        let name_v = match heap.literal(&Lit::String(name)) {
            Ok(s) => s,
            Err(err) => {
                let mut drop = vec![val];
                drop.extend(point_vals);
                drop.extend(iter.map(|(_, _, v, _)| v));
                let _ = heap.drop_values(drop);
                return Err(err);
            }
        };
        match alloc_tuple(heap, vec![Value::Int(h), name_v, val, Value::Float(weight)]) {
            Ok(t) => point_vals.push(t),
            Err(err) => {
                let mut drop = point_vals;
                drop.extend(iter.map(|(_, _, v, _)| v));
                let _ = heap.drop_values(drop);
                return Err(err);
            }
        }
    }
    let points_list = alloc_list(heap, point_vals)?;
    let hashes_list = match alloc_list(heap, hash_vals) {
        Ok(l) => l,
        Err(err) => {
            let _ = heap.drop_value(points_list);
            return Err(err);
        }
    };
    Ok((points_list, hashes_list))
}

fn hash_str_ascii_or_utf16(text: &str, fuel: Fuel<'_>) -> Result<i32, Error> {
    charge(fuel, text.len())?;
    let units: Vec<u16> = text.encode_utf16().collect();
    let raw = numeric::hash_utf16_units(&units, || charge(fuel, 1))?;
    Ok(numeric::hash_signed(raw))
}

pub(super) fn session_abort(heap: &mut Heap, sess: &Value) -> Result<Value, Error> {
    let id = session_id(sess)?;
    let mut drop = Vec::new();
    {
        let Data::TransientSession(data) = &mut heap.object_mut(id)?.data else {
            return Err(unsupported("expected transient HashRing session"));
        };
        let TransientSessionData::HashRing {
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
        } = data.as_mut()
        else {
            return Err(unsupported("expected transient HashRing session"));
        };
        *active = false;
        *token = 0;
        *dirty = false;
        removed_names.clear();
        drop.push(mem::replace(key_fn, Value::Unit));
        drop.push(mem::replace(orig_points, Value::Unit));
        drop.push(mem::replace(orig_hashes, Value::Unit));
        for (_, v, _) in mem::take(nodes) {
            drop.push(v);
        }
        for (_, v, _) in mem::take(dirty_nodes) {
            drop.push(v);
        }
    }
    heap.drop_values(drop)?;
    heap.refresh_object_bytes(id)?;
    Ok(Value::Unit)
}
