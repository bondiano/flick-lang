//! Pattern checks, literal comparisons, materialization, and record field
//! updates for [`super::patterns`].

use std::mem;

use flick_core::ir::JsClass;

use super::cold::ColdObject;
use super::heap::FlatHeap;
use super::interners::{FieldId, ShapeId, TAG_LIST, TAG_TUPLE, TagId};
use super::layout::{
    HEADER_WORDS, OBJ_BIGINT, OBJ_FLAG_COLD_PAYLOAD, OBJ_LIST_SLICE, OBJ_RECORD, OBJ_STRING,
    OBJ_UTF16, word0_flags, word0_kind, word0_refcount, word1_aux_id,
};
use super::patterns::{
    BasePlace, CompiledConRep, CompiledFlatCon, CompiledFlatLit, CompiledFlatPat, Place, TaggedSrc,
    Work, actual, item_slot, tagged, tagged_item,
};
use super::val::FlatVal;
use crate::accounting::FuelCounter;
use crate::bigint_norm;
use crate::heap::{Error, charge_fuel_u64 as charge};

pub(super) fn check<'p>(
    flat: &FlatHeap,
    root: FlatVal,
    pattern: &'p CompiledFlatPat,
    place: &Place,
    fuel: &mut u64,
    work: &mut Vec<Work<'p>>,
) -> Result<bool, Error> {
    match pattern {
        CompiledFlatPat::Lit(lit) => literal_matches(flat, actual(flat, root, place)?, lit, fuel),
        CompiledFlatPat::Tuple(items) if items.is_empty() => {
            let is_item = matches!(place.base, BasePlace::Item { .. });
            if !is_item && actual(flat, root, place)?.is_unit() {
                Ok(true)
            } else {
                Err(Error::PatternKind("Unit"))
            }
        }
        CompiledFlatPat::Tuple(items) => {
            let (source, tag, _, len) = tagged(flat, root, place, "tuple")?;
            if tag != TAG_TUPLE {
                return Err(Error::PatternKind("tuple"));
            }
            layout(items.len(), len)?;
            tagged_children(items, source, place, fuel, work)?;
            Ok(true)
        }
        CompiledFlatPat::List(items, rest) => {
            list(flat, root, items, rest.as_deref(), place, fuel, work)
        }
        CompiledFlatPat::Record(fields) => record(flat, root, fields, place, fuel, work),
        CompiledFlatPat::Con(con, items) => {
            match &con.rep {
                CompiledConRep::Literal(lit) => {
                    layout(items.len(), 0)?;
                    return literal_matches(flat, actual(flat, root, place)?, lit, fuel);
                }
                CompiledConRep::Unboxed => {
                    layout(items.len(), 1)?;
                    work.push(Work::Check(&items[0], place.clone()));
                    return Ok(true);
                }
                CompiledConRep::Typeof(class) => {
                    layout(items.len(), 1)?;
                    let matches = if let BasePlace::Item { ptr, at } = place.base {
                        item_class_matches(flat, ptr, at, *class)
                    } else {
                        class_matches(flat, actual(flat, root, place)?, *class)
                    };
                    if !matches {
                        return Ok(false);
                    }
                    work.push(Work::Check(&items[0], place.clone()));
                    return Ok(true);
                }
                CompiledConRep::Tagged => {}
            }
            check_tagged_con(flat, root, con, items, place, fuel, work)
        }
        CompiledFlatPat::Wild
        | CompiledFlatPat::Bind(_)
        | CompiledFlatPat::Or(_)
        | CompiledFlatPat::As(..) => {
            unreachable!("selection-only forms")
        }
    }
}

/// Whether `val` is of the primitive or array `class` an unboxed case holds.
pub(super) fn class_matches(flat: &FlatHeap, val: FlatVal, class: JsClass) -> bool {
    match class {
        JsClass::Number => {
            val.as_int().is_some()
                || val.as_int8().is_some()
                || val.as_int16().is_some()
                || val.as_uint8().is_some()
                || val.as_uint16().is_some()
                || val.as_uint32().is_some()
                || val.as_float32().is_some()
                || val.is_unboxed_float()
                || flat.check_kind_opt(val, super::layout::OBJ_BOXED_F64)
        }
        JsClass::String => {
            flat.check_kind_opt(val, OBJ_STRING) || flat.check_kind_opt(val, OBJ_UTF16)
        }
        JsClass::Boolean => val.as_bool().is_some(),
        JsClass::Bigint => {
            flat.check_kind_opt(val, super::layout::OBJ_I64)
                || flat.check_kind_opt(val, super::layout::OBJ_U64)
                || flat.check_kind_opt(val, OBJ_BIGINT)
        }
        JsClass::Array => {
            flat.check_kind_opt(val, OBJ_LIST_SLICE)
                || flat
                    .tagged_info(val)
                    .is_ok_and(|(t, _, _)| t == TAG_LIST || t == TAG_TUPLE)
        }
    }
}

/// [`class_matches`] for an item of a flat list.
pub(super) fn item_class_matches(flat: &FlatHeap, ptr: u32, at: usize, class: JsClass) -> bool {
    class == JsClass::Array
        && tagged_item(flat, ptr, at, "tuple").is_ok_and(|(_, tag, _, _)| tag == TAG_TUPLE)
}

fn check_tagged_con<'p>(
    flat: &FlatHeap,
    root: FlatVal,
    con: &CompiledFlatCon,
    items: &'p [CompiledFlatPat],
    place: &Place,
    fuel: &mut u64,
    work: &mut Vec<Work<'p>>,
) -> Result<bool, Error> {
    let (source, tag, ord, len) = tagged(flat, root, place, "constructor")?;
    if !con_matches(con, items.len(), (tag, ord, len), fuel)? {
        return Ok(false);
    }
    tagged_children(items, source, place, fuel, work)?;
    Ok(true)
}

/// Whether `con` built an object with this tag, ordinary fields and fields.
#[cfg_attr(not(target_arch = "wasm32"), inline(always))]
#[cfg_attr(
    not(target_arch = "wasm32"),
    expect(clippy::inline_always, reason = "part of the usual arm of a match")
)]
pub(super) fn con_matches(
    con: &CompiledFlatCon,
    items: usize,
    (tag, ord, len): (TagId, usize, usize),
    fuel: &mut u64,
) -> Result<bool, Error> {
    let tag_bytes = if tag == con.tag {
        con.tag_cost
    } else {
        tag.byte_len()
    };
    charge(
        fuel,
        con.tag_cost.saturating_add(tag_bytes).saturating_add(2),
    )?;
    if tag != con.tag {
        return Ok(false);
    }
    layout(items, len)?;
    let actual_dicts = len - ord;
    if ord != con.arity || actual_dicts != con.dicts {
        return Err(Error::PatternEvidenceLayout {
            expected_fields: con.arity,
            actual_fields: ord,
            expected_dicts: con.dicts,
            actual_dicts,
        });
    }
    Ok(true)
}

pub(super) fn layout(expected: usize, actual: usize) -> Result<(), Error> {
    if expected == actual {
        Ok(())
    } else {
        Err(Error::PatternLayout { expected, actual })
    }
}

fn tagged_children<'p>(
    patterns: &'p [CompiledFlatPat],
    source: TaggedSrc,
    parent: &Place,
    fuel: &mut u64,
    work: &mut Vec<Work<'p>>,
) -> Result<(), Error> {
    charge(fuel, patterns.len())?;
    work.extend(patterns.iter().enumerate().rev().map(|(index, pat)| {
        let child = match source {
            TaggedSrc::Object(ptr, first) => Place::tagged(ptr, first + index),
            TaggedSrc::Agg => parent.agg_child(index),
        };
        Work::Check(pat, child)
    }));
    Ok(())
}

fn list<'p>(
    flat: &FlatHeap,
    root: FlatVal,
    items: &'p [CompiledFlatPat],
    rest: Option<&'p CompiledFlatPat>,
    place: &Place,
    fuel: &mut u64,
    work: &mut Vec<Work<'p>>,
) -> Result<bool, Error> {
    let (ptr, start, end) = if place.agg_path.is_empty()
        && let BasePlace::Tail { ptr, start, end } = place.base
    {
        (ptr, start, end)
    } else if let BasePlace::Item { .. } = place.base {
        return Err(Error::PatternKind("list"));
    } else {
        let val = actual(flat, root, place)?;
        let (id, offset, len) = flat.list_view(val)?;
        (id.word_idx, offset, offset + len)
    };
    let length = end - start;
    if length < items.len() || rest.is_none() && length != items.len() {
        return Ok(false);
    }
    if let Some(rest) = rest {
        charge(fuel, 1)?;
        work.push(Work::Check(
            rest,
            Place::tail(ptr, start + items.len(), end),
        ));
    }
    if flat.items_header(ptr).is_some() {
        charge(fuel, items.len())?;
        let children = items.iter().enumerate().rev();
        work.extend(children.map(|(at, pat)| Work::Check(pat, Place::item(ptr, start + at))));
        return Ok(true);
    }
    tagged_children(items, TaggedSrc::Object(ptr, start), place, fuel, work)?;
    Ok(true)
}

fn record<'p>(
    flat: &FlatHeap,
    root: FlatVal,
    patterns: &'p [(FieldId, CompiledFlatPat)],
    place: &Place,
    fuel: &mut u64,
    work: &mut Vec<Work<'p>>,
) -> Result<bool, Error> {
    let (ptr, first, shape) = if let BasePlace::Item { ptr, at } = place.base {
        let (first, shape) = item_shape(flat, ptr, at)?;
        (ptr, first, shape)
    } else {
        let (ptr, shape) = record_shape(flat, actual(flat, root, place)?)?;
        (ptr, 0, shape)
    };
    for (fid, pat) in patterns.iter().rev() {
        let index = field_index(shape, *fid, fuel)?;
        work.push(Work::Check(pat, Place::record(ptr, first + index)));
    }
    Ok(true)
}

pub(super) fn record_shape(flat: &FlatHeap, val: FlatVal) -> Result<(u32, ShapeId), Error> {
    let ptr = flat.check_ptr(val).map_err(|_| Error::ExpectedRecord)?;
    let w0 = flat.word0(ptr);
    if word0_kind(w0) != OBJ_RECORD {
        return Err(Error::ExpectedRecord);
    }
    let shape_raw = if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
        word1_aux_id(flat.word1(ptr))
    } else {
        match flat.cold_get(word1_aux_id(flat.word1(ptr))) {
            Some(ColdObject::LargeRecord { shape, .. }) => shape.raw(),
            Some(ColdObject::CStruct(data)) => data.shape().ok_or(Error::ExpectedRecord)?.raw(),
            _ => return Err(Error::ExpectedRecord),
        }
    };
    Ok((ptr, ShapeId::from_raw(shape_raw)))
}

/// The slot of the first field of an item of a flat list that is a record, and
/// its shape.
pub(super) fn item_shape(flat: &FlatHeap, ptr: u32, at: usize) -> Result<(usize, ShapeId), Error> {
    let (first, [w0, w1]) = item_slot(flat, ptr, at);
    if word0_kind(w0) != OBJ_RECORD {
        return Err(Error::ExpectedRecord);
    }
    Ok((first, ShapeId::from_raw(word1_aux_id(w1))))
}

/// The place of `field` in a record of `shape`, charged for each name compared.
pub(super) fn field_index(shape: ShapeId, field: FieldId, fuel: &mut u64) -> Result<usize, Error> {
    for (index, &label) in shape.fields().iter().enumerate() {
        charge(
            fuel,
            field
                .byte_len()
                .saturating_add(label.byte_len())
                .saturating_add(1),
        )?;
        if field == label {
            return Ok(index);
        }
    }
    Err(Error::MissingNamedField(field.as_str().to_owned()))
}

#[expect(
    clippy::float_cmp,
    reason = "literal Float matching uses numeric equality"
)]
pub(super) fn literal_matches(
    flat: &FlatHeap,
    value: FlatVal,
    literal: &CompiledFlatLit,
    fuel: &mut u64,
) -> Result<bool, Error> {
    match literal {
        CompiledFlatLit::Unit if value.is_unit() => Ok(true),
        CompiledFlatLit::Bool(l) if value.as_bool().is_some() => Ok(Some(*l) == value.as_bool()),
        CompiledFlatLit::Int(l) if value.as_int().is_some() => Ok(Some(*l) == value.as_int()),
        CompiledFlatLit::Int8(l) if value.as_int8().is_some() => Ok(Some(*l) == value.as_int8()),
        CompiledFlatLit::Int16(l) if value.as_int16().is_some() => Ok(Some(*l) == value.as_int16()),
        CompiledFlatLit::Int64(l) => match flat.as_int64(value) {
            Ok(r) => Ok(*l == r),
            Err(_) => Err(Error::PatternKind("matching literal type")),
        },
        CompiledFlatLit::UInt8(l) if value.as_uint8().is_some() => Ok(Some(*l) == value.as_uint8()),
        CompiledFlatLit::UInt16(l) if value.as_uint16().is_some() => {
            Ok(Some(*l) == value.as_uint16())
        }
        CompiledFlatLit::UInt32(l) if value.as_uint32().is_some() => {
            Ok(Some(*l) == value.as_uint32())
        }
        CompiledFlatLit::UInt64(l) => match flat.as_uint64(value) {
            Ok(r) => Ok(*l == r),
            Err(_) => Err(Error::PatternKind("matching literal type")),
        },
        CompiledFlatLit::Float(l) => match flat.as_float(value) {
            Ok(r) => Ok(*l == r),
            Err(_) => Err(Error::PatternKind("matching literal type")),
        },
        CompiledFlatLit::Float32(l) if value.as_float32().is_some() => {
            Ok(Some(*l) == value.as_float32())
        }
        CompiledFlatLit::String(l) => {
            if let Ok(r) = flat.string_slice(value) {
                charge(fuel, l.len().saturating_add(r.len()))?;
                Ok(l == r)
            } else if let Ok(ptr) = flat.check_ptr(value)
                && word0_kind(flat.word0(ptr)) == OBJ_UTF16
                && let Some(ColdObject::Utf16(u)) = flat.cold_get(word1_aux_id(flat.word1(ptr)))
            {
                charge(fuel, l.len().saturating_add(u.len()))?;
                Ok(false)
            } else {
                Err(Error::ExpectedString)
            }
        }
        CompiledFlatLit::BigInt(l) => {
            if let Ok(ptr) = flat.check_ptr(value)
                && word0_kind(flat.word0(ptr)) == OBJ_BIGINT
                && let Some(ColdObject::BigInt(r)) = flat.cold_get(word1_aux_id(flat.word1(ptr)))
            {
                bigint_norm::bigint_pattern_eq(l, r, &mut FuelCounter(fuel))
            } else {
                Err(Error::ExpectedBigInt)
            }
        }
        _ => Err(Error::PatternKind("matching literal type")),
    }
}

pub(super) fn materialize(
    flat: &mut FlatHeap,
    root: FlatVal,
    place: &Place,
    fuel: &mut u64,
    scratch: &mut Vec<FlatVal>,
) -> Result<(), Error> {
    if place.agg_path.is_empty()
        && let BasePlace::Tail { ptr, start, end } = place.base
    {
        charge(fuel, 1)?;
        let slice_len = end - start;
        let tail = if slice_len == 0 {
            flat.construct_tagged(TAG_LIST, 0, &[])
        } else {
            let backing = flat.dup(flat.id_to_ptr(ptr))?;
            flat.alloc_list_slice(backing, start, slice_len)
        };
        scratch.push(tail);
    } else if let BasePlace::Item { ptr, at } = place.base {
        charge(fuel, 1)?;
        scratch.push(flat.item(ptr, at)?);
    } else {
        charge(fuel, 1)?;
        let value = actual(flat, root, place)?;
        scratch.push(flat.dup(value)?);
    }
    Ok(())
}

pub fn update_fields(
    flat: &mut FlatHeap,
    operands: &mut [FlatVal],
    labels: &[FieldId],
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let base_val = operands[0];
    let ptr = flat
        .check_ptr(base_val)
        .map_err(|_| Error::ExpectedRecord)?;
    let w0 = flat.word0(ptr);
    if word0_kind(w0) != OBJ_RECORD {
        return Err(Error::ExpectedRecord);
    }
    let w1 = flat.word1(ptr);
    let cold_payload = (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0;
    let shape = if cold_payload {
        match flat.cold_get(word1_aux_id(w1)) {
            Some(ColdObject::LargeRecord { shape, .. }) => shape.get(),
            Some(ColdObject::CStruct(data)) => data.shape().ok_or(Error::ExpectedRecord)?.get(),
            _ => return Err(Error::ExpectedRecord),
        }
    } else {
        super::interners::ShapeId::from_raw(word1_aux_id(w1)).get()
    };
    for &fid in labels {
        let mut found = false;
        for &sfid in shape.fields {
            charge(
                fuel,
                fid.byte_len()
                    .saturating_add(sfid.byte_len())
                    .saturating_add(1),
            )?;
            if fid == sfid {
                found = true;
                break;
            }
        }
        if !found {
            return Err(Error::MissingNamedField(fid.as_str().to_owned()));
        }
    }
    let mut replacement_for_slot: Vec<Option<usize>> = Vec::with_capacity(shape.fields.len());
    for &sfid in shape.fields {
        let mut rep_idx = None;
        for (r, &fid) in labels.iter().enumerate().rev() {
            charge(
                fuel,
                fid.byte_len()
                    .saturating_add(sfid.byte_len())
                    .saturating_add(1),
            )?;
            if fid == sfid {
                rep_idx = Some(r + 1);
                break;
            }
        }
        charge(fuel, sfid.byte_len().saturating_add(1))?;
        replacement_for_slot.push(rep_idx);
    }
    if flat.reuse_enabled && !cold_payload && word0_refcount(w0) == 1 {
        charge(fuel, replacement_for_slot.len().saturating_add(1))?;
        let base_owned = mem::replace(&mut operands[0], FlatVal::UNIT);
        let mut overwritten = Vec::new();
        for (slot_idx, maybe_rep) in replacement_for_slot.into_iter().enumerate() {
            if let Some(rep_idx) = maybe_rep {
                let replacement = mem::replace(&mut operands[rep_idx], FlatVal::UNIT);
                let old = FlatVal::from_raw(flat.slot_raw(ptr, slot_idx));
                flat.set_slot_raw(ptr, slot_idx, replacement.raw());
                overwritten.push(old);
            }
        }
        flat.record_reuse();
        flat.drop_values(overwritten)?;
        return Ok(base_owned);
    }
    // Charged before `next` takes any value: exhaustion leaves them all in `operands`.
    charge(fuel, replacement_for_slot.len())?;
    let mut next = Vec::with_capacity(replacement_for_slot.len());
    for (slot_idx, maybe_rep) in replacement_for_slot.into_iter().enumerate() {
        if let Some(rep_idx) = maybe_rep {
            next.push(mem::replace(&mut operands[rep_idx], FlatVal::UNIT));
        } else {
            let cur = if cold_payload {
                match flat.cold_get(word1_aux_id(w1)) {
                    Some(ColdObject::LargeRecord { fields, .. }) => fields[slot_idx],
                    // the update builds an ordinary record from the C struct's fields
                    Some(ColdObject::CStruct(data)) => {
                        data.field(slot_idx).ok_or(Error::ExpectedRecord)?
                    }
                    _ => unreachable!(),
                }
            } else {
                FlatVal::from_raw(flat.slot_raw(ptr, slot_idx))
            };
            match flat.dup(cur) {
                Ok(v) => next.push(v),
                Err(err) => {
                    flat.drop_values(next)?;
                    return Err(err);
                }
            }
        }
    }
    Ok(flat.alloc_record_shaped(shape.id, &next))
}

pub(super) trait FlatHeapPatExt {
    fn slot_raw(&self, ptr: u32, idx: usize) -> u64;
    fn set_slot_raw(&mut self, ptr: u32, idx: usize, raw: u64);
    fn id_to_ptr(&self, ptr: u32) -> FlatVal;
    fn check_kind_opt(&self, val: FlatVal, kind: u8) -> bool;
    fn record_reuse(&mut self);
}

impl FlatHeapPatExt for FlatHeap {
    #[inline]
    fn slot_raw(&self, ptr: u32, idx: usize) -> u64 {
        self.words[ptr as usize + HEADER_WORDS + idx]
    }
    #[inline]
    fn set_slot_raw(&mut self, ptr: u32, idx: usize, raw: u64) {
        self.words[ptr as usize + HEADER_WORDS + idx] = raw;
    }
    #[inline]
    fn id_to_ptr(&self, ptr: u32) -> FlatVal {
        self.ptr_val_at(ptr)
    }
    #[inline]
    fn check_kind_opt(&self, val: FlatVal, kind: u8) -> bool {
        self.check_ptr(val)
            .is_ok_and(|p| word0_kind(self.word0(p)) == kind)
    }
    fn record_reuse(&mut self) {
        self.stats.reuses += 1;
    }
}
