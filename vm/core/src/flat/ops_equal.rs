//! Structural equality helpers for [`super::FlatHeap`] values and
//! stored cause reasons (used by `join_causes` deduplication).

use std::collections::BTreeSet;

use crate::heap::{Data, DurationData, Error};

use super::cold::{ColdObject, FlatStoredReason};
use super::flat_items::ItemHeader;
use super::heap::FlatHeap;
use super::interners::{ShapeId, TagId};
use super::layout::{
    HEADER_WORDS, OBJ_AGGREGATE, OBJ_BIGINT, OBJ_BOXED_AGG, OBJ_BOXED_F64, OBJ_BYTES, OBJ_COLD,
    OBJ_FLAG_COLD_PAYLOAD, OBJ_I64, OBJ_LIST_SLICE, OBJ_RECORD, OBJ_STRING, OBJ_TAGGED, OBJ_U64,
    OBJ_UTF16, is_list, word0_flags, word0_kind, word0_slot_count, word1_aux_id, word1_meta,
};
use super::val::FlatVal;

impl FlatHeap {
    /// Returns `true` if two stored cause reasons are equivalent for `Cause.combine` / `join_causes`.
    pub(crate) fn same_stored_reason(&self, a: &FlatStoredReason, b: &FlatStoredReason) -> bool {
        match (a, b) {
            (FlatStoredReason::Fail(x), FlatStoredReason::Fail(y)) => {
                same_ptr(*x, *y) || self.structural_equal_best_effort(*x, *y)
            }
            (
                FlatStoredReason::Interrupt { fiber_id: x },
                FlatStoredReason::Interrupt { fiber_id: y },
            ) => x == y,
            (FlatStoredReason::Die(x), FlatStoredReason::Die(y)) => {
                if same_ptr(*x, *y) {
                    return true;
                }
                if self.is_span_defect(*x) || self.is_span_defect(*y) {
                    return false;
                }
                self.structural_equal_best_effort(*x, *y)
            }
            _ => false,
        }
    }

    fn is_span_defect(&self, val: FlatVal) -> bool {
        let Ok(ptr) = self.check_ptr(val) else {
            return false;
        };
        let w1 = self.word1(ptr);
        matches!(
            self.cold_get(word1_aux_id(w1)),
            Some(ColdObject::SpanDefect { .. })
        ) || matches!(
            self.cold_get(word1_aux_id(w1)),
            Some(ColdObject::Leaf(d)) if matches!(**d, Data::Defect(_))
        )
    }

    fn structural_equal_best_effort(&self, left: FlatVal, right: FlatVal) -> bool {
        self.structural_equal(left, right).unwrap_or(false)
    }

    #[expect(
        clippy::float_cmp,
        reason = "Flick structural equality uses SameValueZero (-0.0 == 0.0 and NaN == NaN)"
    )]
    pub(crate) fn structural_equal(&self, left: FlatVal, right: FlatVal) -> Result<bool, Error> {
        let mut pending = vec![(left, right)];
        let mut seen = BTreeSet::new();
        while let Some((a, b)) = pending.pop() {
            if let (Ok(fa), Ok(fb)) = (self.as_float(a), self.as_float(b)) {
                if !(fa == fb || (fa.is_nan() && fb.is_nan())) {
                    return Ok(false);
                }
                continue;
            }
            if let (Some(fa), Some(fb)) = (a.as_float32(), b.as_float32()) {
                if !(fa == fb || (fa.is_nan() && fb.is_nan())) {
                    return Ok(false);
                }
                continue;
            }
            if !a.is_ptr() && !b.is_ptr() {
                if a.raw() != b.raw() {
                    return Ok(false);
                }
                continue;
            }
            if a.is_ptr() != b.is_ptr() {
                if let Some(tid) = a.as_nominal_tag_id()
                    && let Ok((bt, 0, 0, _)) = self.aggregate_info(b)
                    && bt.raw() == tid
                {
                    continue;
                }
                if let Some(tid) = b.as_nominal_tag_id()
                    && let Ok((at, 0, 0, _)) = self.aggregate_info(a)
                    && at.raw() == tid
                {
                    continue;
                }
                return Ok(false);
            }
            let pa = self.check_ptr(a)?;
            let pb = self.check_ptr(b)?;
            if pa == pb || !seen.insert((pa, pb)) {
                continue;
            }
            if !self.equal_objects(a, b, pa, pb, &mut pending)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn equal_objects(
        &self,
        a: FlatVal,
        b: FlatVal,
        pa: u32,
        pb: u32,
        pending: &mut Vec<(FlatVal, FlatVal)>,
    ) -> Result<bool, Error> {
        let wa0 = self.word0(pa);
        let wb0 = self.word0(pb);
        let ka = word0_kind(wa0);
        let kb = word0_kind(wb0);
        if [wa0, wb0]
            .iter()
            .any(|&w0| is_list(w0) || word0_kind(w0) == OBJ_LIST_SLICE)
        {
            return self.equal_list_views(a, b, pending);
        }
        if ka != kb {
            return Ok(false);
        }
        let wa1 = self.word1(pa);
        let wb1 = self.word1(pb);
        match ka {
            OBJ_I64 | OBJ_U64 => Ok(wa1 == wb1),
            OBJ_BOXED_F64 => {
                let fa = f64::from_bits(wa1);
                let fb = f64::from_bits(wb1);
                #[expect(clippy::float_cmp, reason = "SameValueZero")]
                Ok(fa == fb || (fa.is_nan() && fb.is_nan()))
            }
            OBJ_STRING => {
                let (
                    Some(ColdObject::String { text: sa, .. }),
                    Some(ColdObject::String { text: sb, .. }),
                ) = (
                    self.cold_get(word1_aux_id(wa1)),
                    self.cold_get(word1_aux_id(wb1)),
                )
                else {
                    return Err(Error::ExpectedString);
                };
                Ok(sa == sb)
            }
            OBJ_UTF16 => {
                let (Some(ColdObject::Utf16(ua)), Some(ColdObject::Utf16(ub))) = (
                    self.cold_get(word1_aux_id(wa1)),
                    self.cold_get(word1_aux_id(wb1)),
                ) else {
                    return Err(Error::ExpectedString);
                };
                Ok(ua == ub)
            }
            OBJ_BYTES => {
                let (Some(ColdObject::Bytes(ba)), Some(ColdObject::Bytes(bb))) = (
                    self.cold_get(word1_aux_id(wa1)),
                    self.cold_get(word1_aux_id(wb1)),
                ) else {
                    return Err(Error::ExpectedObject);
                };
                Ok(ba.len() == bb.len() && ba.bytes()? == bb.bytes()?)
            }
            OBJ_BIGINT => {
                let (Some(ColdObject::BigInt(ba)), Some(ColdObject::BigInt(bb))) = (
                    self.cold_get(word1_aux_id(wa1)),
                    self.cold_get(word1_aux_id(wb1)),
                ) else {
                    return Err(Error::ExpectedBigInt);
                };
                Ok(ba == bb || parse_bigint(ba) == parse_bigint(bb))
            }
            OBJ_TAGGED | OBJ_AGGREGATE | OBJ_RECORD => {
                self.equal_fields((pa, [wa0, wa1]), (pb, [wb0, wb1]), pending)
            }
            OBJ_BOXED_AGG => {
                let va = self.boxed_agg_inner(pa, wa1)?;
                let vb = self.boxed_agg_inner(pb, wb1)?;
                pending.push((va, vb));
                Ok(true)
            }
            OBJ_COLD => Ok(self.equal_cold_leaves(pa, pb, wa1, wb1)),
            _ => Ok(false),
        }
    }

    fn equal_list_views(
        &self,
        a: FlatVal,
        b: FlatVal,
        pending: &mut Vec<(FlatVal, FlatVal)>,
    ) -> Result<bool, Error> {
        let (Ok((ab, ao, al)), Ok((bb, bo, bl))) = (self.list_view(a), self.list_view(b)) else {
            return Ok(false);
        };
        if al != bl {
            return Ok(false);
        }
        let Some(ap) = self.check_id(ab).ok() else {
            return Ok(false);
        };
        let Some(bp) = self.check_id(bb).ok() else {
            return Ok(false);
        };
        if self.items_header(ap).is_none() && self.items_header(bp).is_none() {
            pending.extend((0..al).map(|i| (self.slot(ap, ao + i), self.slot(bp, bo + i))));
            return Ok(true);
        }
        for i in 0..al {
            let (Some(a), Some(b)) = (self.item_object(ap, ao + i), self.item_object(bp, bo + i))
            else {
                return Ok(false);
            };
            if !self.equal_fields(a, b, pending)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Compares two constructors or records, each with its header, up to their
    /// fields.
    fn equal_fields(
        &self,
        a: (u32, ItemHeader),
        b: (u32, ItemHeader),
        pending: &mut Vec<(FlatVal, FlatVal)>,
    ) -> Result<bool, Error> {
        let kind = word0_kind(a.1[0]);
        if kind != word0_kind(b.1[0]) {
            Ok(false)
        } else if kind == OBJ_RECORD {
            self.equal_records(a, b, pending)
        } else {
            self.equal_tagged(a, b, pending)
        }
    }

    fn equal_tagged(
        &self,
        pa: (u32, ItemHeader),
        pb: (u32, ItemHeader),
        pending: &mut Vec<(FlatVal, FlatVal)>,
    ) -> Result<bool, Error> {
        let (ta, oa, fa) = self.tagged_parts(pa)?;
        let (tb, ob, fb) = self.tagged_parts(pb)?;
        if ta != tb || oa != ob || fa.len() < oa || fb.len() < ob {
            return Ok(false);
        }
        for i in 0..oa {
            pending.push((fa[i], fb[i]));
        }
        Ok(true)
    }

    fn tagged_parts(
        &self,
        (ptr, [w0, w1]): (u32, ItemHeader),
    ) -> Result<(TagId, usize, Vec<FlatVal>), Error> {
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
            let count = word0_slot_count(w0) as usize;
            let base = ptr as usize + HEADER_WORDS;
            let fields = (0..count)
                .map(|i| FlatVal::from_raw(self.words[base + i]))
                .collect();
            return Ok((
                TagId::from_raw(word1_aux_id(w1)),
                word1_meta(w1) as usize,
                fields,
            ));
        }
        match self.cold_get(word1_aux_id(w1)) {
            Some(ColdObject::LargeAggregate {
                tag,
                ordinary_fields,
                fields,
            }) => Ok((*tag, *ordinary_fields, fields.clone())),
            Some(ColdObject::CStruct(data)) => {
                let tag = data.tag().ok_or(Error::ExpectedObject)?;
                Ok((tag, data.len(), data.fields().ok_or(Error::ExpectedObject)?))
            }
            _ => Err(Error::ExpectedObject),
        }
    }

    fn equal_records(
        &self,
        pa: (u32, ItemHeader),
        pb: (u32, ItemHeader),
        pending: &mut Vec<(FlatVal, FlatVal)>,
    ) -> Result<bool, Error> {
        let (sa, va) = self.record_parts(pa)?;
        let (sb, vb) = self.record_parts(pb)?;
        if sa.fields.len() != sb.fields.len()
            || va.len() != sa.fields.len()
            || vb.len() != sb.fields.len()
        {
            return Ok(false);
        }
        for (i, fid) in sa.fields.iter().enumerate() {
            let Some(slot_b) = sb.slot_of(*fid) else {
                return Ok(false);
            };
            pending.push((va[i], vb[slot_b]));
        }
        Ok(true)
    }

    fn record_parts(
        &self,
        (ptr, [w0, w1]): (u32, ItemHeader),
    ) -> Result<(super::FlatRecordShape, Vec<FlatVal>), Error> {
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
            let shape = ShapeId::from_raw(word1_aux_id(w1)).get();
            let base = ptr as usize + HEADER_WORDS;
            let vals = (0..shape.fields.len())
                .map(|i| FlatVal::from_raw(self.words[base + i]))
                .collect();
            return Ok((shape, vals));
        }
        match self.cold_get(word1_aux_id(w1)) {
            Some(ColdObject::LargeRecord { shape, fields }) => Ok((shape.get(), fields.clone())),
            Some(ColdObject::CStruct(data)) => Ok((
                data.shape().ok_or(Error::ExpectedObject)?.get(),
                data.fields().ok_or(Error::ExpectedObject)?,
            )),
            _ => Err(Error::ExpectedObject),
        }
    }

    fn boxed_agg_inner(&self, ptr: u32, w1: u64) -> Result<FlatVal, Error> {
        let aux = word1_aux_id(w1);
        if aux == u32::MAX {
            return Ok(FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS]));
        }
        match self.cold_get(aux) {
            Some(ColdObject::BoxedAgg { value, .. }) => Ok(*value),
            _ => Err(Error::ExpectedObject),
        }
    }

    fn equal_cold_leaves(&self, pa: u32, pb: u32, wa1: u64, wb1: u64) -> bool {
        match (
            self.cold_get(word1_aux_id(wa1)),
            self.cold_get(word1_aux_id(wb1)),
        ) {
            (Some(ColdObject::ServiceTag { .. }), Some(ColdObject::ServiceTag { .. })) => pa == pb,
            (Some(ColdObject::Leaf(a)), Some(ColdObject::Leaf(b))) => match (&**a, &**b) {
                (Data::JsonNull, Data::JsonNull)
                | (
                    Data::Duration(DurationData::Infinite),
                    Data::Duration(DurationData::Infinite),
                )
                | (
                    Data::Duration(DurationData::NegativeInfinite),
                    Data::Duration(DurationData::NegativeInfinite),
                ) => true,
                (Data::Label(x), Data::Label(y)) => x == y,
                (
                    Data::ForeignHandle {
                        execution: ae,
                        host_id: ah,
                    },
                    Data::ForeignHandle {
                        execution: be,
                        host_id: bh,
                    },
                ) => ae == be && ah == bh,
                (Data::NativeHandle(x), Data::NativeHandle(y)) => x.raw_addr() == y.raw_addr(),
                (
                    Data::Duration(DurationData::Millis(x)),
                    Data::Duration(DurationData::Millis(y)),
                ) => {
                    #[expect(clippy::float_cmp, reason = "SameValueZero")]
                    {
                        x == y || (x.is_nan() && y.is_nan())
                    }
                }
                (
                    Data::Duration(DurationData::Nanos(x)),
                    Data::Duration(DurationData::Nanos(y)),
                ) => x == y,
                (
                    Data::BigDecimal {
                        value: av,
                        scale: as_,
                    },
                    Data::BigDecimal {
                        value: bv,
                        scale: bs,
                    },
                ) => as_ == bs && av == bv,
                _ => false,
            },
            _ => false,
        }
    }
}

fn same_ptr(a: FlatVal, b: FlatVal) -> bool {
    a.is_ptr() && b.is_ptr() && a.raw() == b.raw()
}

fn parse_bigint(text: &str) -> Option<num_bigint::BigInt> {
    let trimmed = text.trim();
    let digits = trimmed.strip_suffix('n').unwrap_or(trimmed);
    digits.parse().ok()
}
