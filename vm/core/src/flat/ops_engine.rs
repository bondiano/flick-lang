//! Engine-specific aggregate/tagged construction, typed reuse, `UnpackOwned`,
//! and rooted `Local.Array` operations on [`super::FlatHeap`].

use std::mem;

use flick_core::ir::memory::{CellLayout, LocalArrayIntrinsic, ValueRep};

use super::cold::ColdObject;
use super::heap::FlatHeap;
use super::interners::{TAG_LIST, TagId};
use super::layout::{
    HEADER_WORDS, OBJ_AGGREGATE, OBJ_FLAG_COLD_PAYLOAD, OBJ_FLAG_HAS_LAYOUT, OBJ_FLAG_ORDINARY_TAG,
    OBJ_LOCAL_ARRAY, OBJ_REUSE_TOKEN, OBJ_TAGGED, pack_word0, pack_word1, word0_flags, word0_kind,
    word0_refcount, word0_slot_count, word0_with_flags, word1_aux_id, word1_cap_words, word1_meta,
};
use super::patterns::tagged_boundary_id;
use super::val::FlatVal;
use crate::heap::{Error, charge_fuel_u64 as charge};
use crate::sandbox::LimitKind;

impl FlatHeap {
    #[must_use]
    pub fn cell_layout(&self, val: FlatVal) -> Option<&CellLayout> {
        let ptr = self.check_ptr(val).ok()?;
        let w0 = self.word0(ptr);
        if (word0_flags(w0) & OBJ_FLAG_HAS_LAYOUT) == 0 {
            return None;
        }
        self.cell_layouts.get(&ptr)
    }

    pub(crate) fn set_layout(&mut self, val: FlatVal, layout: Option<CellLayout>) {
        if let Some(layout) = layout
            && let Ok(ptr) = self.check_ptr(val)
        {
            let w0 = self.word0(ptr);
            self.words[ptr as usize] = word0_with_flags(w0, word0_flags(w0) | OBJ_FLAG_HAS_LAYOUT);
            self.cell_layouts.insert(ptr, layout);
        }
    }

    pub fn construct_with_rep_and_layout(
        &mut self,
        tag: TagId,
        mut fields: Vec<FlatVal>,
        dicts: Vec<FlatVal>,
        rep: ValueRep,
        layout: Option<CellLayout>,
    ) -> Result<FlatVal, Error> {
        for &v in fields.iter().chain(&dicts) {
            if let Err(err) = self.admit_ordinary(v) {
                fields.extend(dicts);
                self.drop_values(fields)?;
                return Err(err);
            }
        }
        let ordinary_fields = fields.len();
        let Some(total) = ordinary_fields.checked_add(dicts.len()) else {
            fields.extend(dicts);
            self.drop_values(fields)?;
            return Err(Error::ConstructorFieldOverflow);
        };
        if let Err(err) = tagged_boundary_id(tag, ordinary_fields, total) {
            fields.extend(dicts);
            self.drop_values(fields)?;
            return Err(err);
        }
        fields.extend(dicts);
        match rep {
            // a C struct is a tagged object on this heap
            ValueRep::Cell | ValueRep::CStruct(_) => {
                if layout.is_some() {
                    let val = self.construct_tagged_boxed(tag, ordinary_fields, &fields);
                    self.set_layout(val, layout);
                    Ok(val)
                } else {
                    Ok(self.construct_tagged(tag, ordinary_fields, &fields))
                }
            }
            ValueRep::Aggregate => Ok(self.alloc_aggregate(tag, ordinary_fields, &fields)),
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "full reuse_with_dicts_and_layout fast-path and fallback"
    )]
    pub fn reuse_with_dicts_and_layout(
        &mut self,
        candidate: FlatVal,
        tag: TagId,
        mut fields: Vec<FlatVal>,
        dicts: Vec<FlatVal>,
        layout: Option<CellLayout>,
    ) -> Result<FlatVal, Error> {
        if let Ok(ptr) = self.check_ptr(candidate)
            && word0_kind(self.word0(ptr)) == OBJ_AGGREGATE
        {
            fields.extend(dicts);
            fields.push(candidate);
            self.drop_values(fields)?;
            return Err(Error::AggregateReuseCandidate);
        }
        let admit = self
            .admit_reuse_candidate(candidate)
            .and_then(|()| self.admit_ordinary_slice(&fields))
            .and_then(|()| self.admit_ordinary_slice(&dicts));
        if let Err(err) = admit {
            fields.extend(dicts);
            fields.push(candidate);
            self.drop_values(fields)?;
            return Err(err);
        }
        let ordinary_fields = fields.len();
        let Some(total) = ordinary_fields.checked_add(dicts.len()) else {
            fields.extend(dicts);
            fields.push(candidate);
            self.drop_values(fields)?;
            return Err(Error::ConstructorFieldOverflow);
        };
        if let Err(err) = tagged_boundary_id(tag, ordinary_fields, total) {
            fields.extend(dicts);
            fields.push(candidate);
            self.drop_values(fields)?;
            return Err(err);
        }
        fields.extend(dicts);

        let reusable = if !self.reuse_enabled || candidate.is_reuse_null() {
            false
        } else if let Ok(ptr) = self.check_ptr(candidate) {
            let w0 = self.word0(ptr);
            let w1 = self.word1(ptr);
            let kind = word0_kind(w0);
            let cold = (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0;
            let rc = word0_refcount(w0);
            let layout_match = self.cell_layout(candidate) == layout.as_ref();
            if !cold && rc == 1 && layout_match {
                match kind {
                    OBJ_REUSE_TOKEN if word1_meta(w1) == 0 => {
                        let cap = word1_cap_words(w1) as usize;
                        HEADER_WORDS + total <= cap && total < u16::MAX as usize
                    }
                    OBJ_TAGGED => {
                        let old_tag = TagId::from_raw(word1_aux_id(w1));
                        let old_ord = word1_meta(w1) as usize;
                        let old_len = word0_slot_count(w0) as usize;
                        if let Err(err) = tagged_boundary_id(old_tag, old_ord, old_len) {
                            fields.push(candidate);
                            self.drop_values(fields)?;
                            return Err(err);
                        }
                        old_len == total && total < u16::MAX as usize
                    }
                    _ => false,
                }
            } else {
                false
            }
        } else {
            false
        };

        if reusable {
            let ptr = candidate.ptr_word_idx().expect("reusable ptr");
            let w0 = self.word0(ptr);
            let w1 = self.word1(ptr);
            let kind = word0_kind(w0);
            let cap = word1_cap_words(w1);
            let mut old_fields = Vec::new();
            if kind == OBJ_TAGGED {
                let sc = word0_slot_count(w0) as usize;
                for i in 0..sc {
                    let prev = FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS + i]);
                    if prev.is_ptr() {
                        old_fields.push(prev);
                    }
                }
            }
            let mut flags = word0_flags(w0) & OBJ_FLAG_HAS_LAYOUT;
            if ordinary_fields == total {
                flags |= OBJ_FLAG_ORDINARY_TAG;
            }
            let gen14 = self.stamp_gen(ptr);
            #[expect(
                clippy::cast_possible_truncation,
                reason = "total and ordinary_fields verified <= u16"
            )]
            {
                self.words[ptr as usize] = pack_word0(OBJ_TAGGED, flags, total as u16, 1);
                self.words[ptr as usize + 1] = pack_word1(tag.raw(), cap, ordinary_fields as u16);
            }
            for (i, &f) in fields.iter().enumerate() {
                self.words[ptr as usize + HEADER_WORDS + i] = f.raw();
            }
            self.stats.reuses += 1;
            self.drop_values(old_fields)?;
            Ok(FlatVal::ptr(ptr, gen14))
        } else {
            self.stats.reuse_fallbacks += 1;
            self.drop_val(candidate)?;
            if layout.is_some() {
                let out = self.construct_tagged_boxed(tag, ordinary_fields, &fields);
                self.set_layout(out, layout);
                Ok(out)
            } else {
                Ok(self.construct_tagged(tag, ordinary_fields, &fields))
            }
        }
    }

    pub fn can_unpack_owned(
        &self,
        candidate: FlatVal,
        detach_reuse: bool,
        dsts: &[(usize, usize)],
    ) -> bool {
        if detach_reuse && !self.reuse_enabled {
            return false;
        }
        let Ok(ptr) = self.check_ptr(candidate) else {
            return false;
        };
        let w0 = self.word0(ptr);
        let kind = word0_kind(w0);
        if (kind == OBJ_AGGREGATE && detach_reuse)
            || (kind != OBJ_AGGREGATE && kind != OBJ_TAGGED)
            || (kind == OBJ_TAGGED && word0_refcount(w0) != 1)
        {
            return false;
        }
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
            let w1 = self.word1(ptr);
            let tag = TagId::from_raw(word1_aux_id(w1));
            let ord = word1_meta(w1) as usize;
            let len = word0_slot_count(w0) as usize;
            tagged_boundary_id(tag, ord, len).is_ok()
                && dsts.iter().all(|&(f, _)| {
                    f < ord
                        && f < len
                        && self
                            .admit_ordinary(FlatVal::from_raw(
                                self.words[ptr as usize + HEADER_WORDS + f],
                            ))
                            .is_ok()
                })
        } else {
            match self.cold_get(word1_aux_id(self.word1(ptr))) {
                Some(
                    ColdObject::LargeTagged {
                        tag,
                        ordinary_fields,
                        fields,
                    }
                    | ColdObject::LargeAggregate {
                        tag,
                        ordinary_fields,
                        fields,
                    },
                ) => {
                    tagged_boundary_id(*tag, *ordinary_fields, fields.len()).is_ok()
                        && dsts.iter().all(|&(f, _)| {
                            f < *ordinary_fields
                                && fields
                                    .get(f)
                                    .is_some_and(|&v| self.admit_ordinary(v).is_ok())
                        })
                }
                _ => false,
            }
        }
    }

    pub fn unpack_owned_tagged_into(
        &mut self,
        candidate: FlatVal,
        detach_reuse: bool,
        dsts: &[(usize, usize)],
        out: &mut [FlatVal],
    ) -> Result<Option<FlatVal>, Error> {
        debug_assert_eq!(dsts.len(), out.len());
        let ptr = self.check_ptr(candidate)?;
        let w0 = self.word0(ptr);
        let w1 = self.word1(ptr);
        let kind = word0_kind(w0);
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0 {
            let cold_idx = word1_aux_id(w1);
            match self.cold_get_mut(cold_idx) {
                Some(
                    ColdObject::LargeTagged { fields, .. }
                    | ColdObject::LargeAggregate { fields, .. },
                ) => {
                    for (slot, &(f, _)) in out.iter_mut().zip(dsts) {
                        *slot = mem::replace(&mut fields[f], FlatVal::UNIT);
                    }
                }
                _ => return Err(Error::ExpectedObject),
            }
            self.drop_val(candidate)?;
            return Ok(None);
        }
        let sc = word0_slot_count(w0) as usize;
        for (slot, &(f, _)) in out.iter_mut().zip(dsts) {
            let idx = ptr as usize + HEADER_WORDS + f;
            *slot = FlatVal::from_raw(self.words[idx]);
            self.words[idx] = FlatVal::UNIT.raw();
        }
        if kind == OBJ_TAGGED && detach_reuse {
            let mut inline_rest = [FlatVal::UNINIT; 8];
            let mut inline_len = 0usize;
            let mut heap_rest = Vec::new();
            for i in 0..sc {
                let idx = ptr as usize + HEADER_WORDS + i;
                let v = FlatVal::from_raw(self.words[idx]);
                self.words[idx] = FlatVal::UNIT.raw();
                if v.is_ptr() {
                    if inline_len < inline_rest.len() {
                        inline_rest[inline_len] = v;
                        inline_len += 1;
                    } else {
                        heap_rest.push(v);
                    }
                }
            }
            let cap = word1_cap_words(w1);
            let layout_flag = word0_flags(w0) & OBJ_FLAG_HAS_LAYOUT;
            let gen14 = self.stamp_gen(ptr);
            self.words[ptr as usize] = pack_word0(OBJ_REUSE_TOKEN, layout_flag, 0, 1);
            self.words[ptr as usize + 1] = pack_word1(0, cap, 0);
            for &v in &inline_rest[..inline_len] {
                self.drop_val(v)?;
            }
            if !heap_rest.is_empty() {
                self.drop_values(heap_rest)?;
            }
            Ok(Some(FlatVal::ptr(ptr, gen14)))
        } else {
            self.drop_val(candidate)?;
            Ok(None)
        }
    }

    pub fn unpack_owned_tagged(
        &mut self,
        candidate: FlatVal,
        detach_reuse: bool,
        dsts: &[(usize, usize)],
    ) -> Result<(Vec<FlatVal>, Option<FlatVal>), Error> {
        let mut extracted = vec![FlatVal::UNINIT; dsts.len()];
        let tok = self.unpack_owned_tagged_into(candidate, detach_reuse, dsts, &mut extracted)?;
        Ok((extracted, tok))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive LocalArrayIntrinsic dispatch"
    )]
    pub fn local_array(
        &mut self,
        execution: usize,
        roots: &mut Vec<FlatVal>,
        op: LocalArrayIntrinsic,
        args: &[FlatVal],
        fuel: &mut u64,
    ) -> Result<FlatVal, Error> {
        if args.len() != op.arity() {
            return Err(Error::ArgumentCount {
                expected: op.arity(),
                actual: args.len(),
            });
        }
        for &a in args {
            self.admit_ordinary(a)?;
        }
        match op {
            LocalArrayIntrinsic::Make => {
                let len_i = args[0].as_int().ok_or(Error::ExpectedInt)?;
                let len = usize::try_from(len_i).map_err(|_| {
                    Error::RangeError("local array index outside its bounds".into())
                })?;
                charge(fuel, len)?;
                let mut fields = Vec::new();
                fields
                    .try_reserve_exact(len)
                    .map_err(|_| Error::LimitExceeded(LimitKind::HeapMemory))?;
                let fill = args[1];
                for _ in 0..len {
                    match self.dup(fill) {
                        Ok(v) => fields.push(v),
                        Err(err) => {
                            self.drop_values(fields)?;
                            return Err(err);
                        }
                    }
                }
                let root = self.alloc_cold(
                    OBJ_LOCAL_ARRAY,
                    0,
                    ColdObject::LocalArray { execution, fields },
                );
                roots.push(self.dup(root)?);
                Ok(root)
            }
            LocalArrayIntrinsic::FromList => {
                let (backing_id, offset, len) = self.list_view(args[0])?;
                charge(fuel, len)?;
                let mut fields = Vec::new();
                fields
                    .try_reserve_exact(len)
                    .map_err(|_| Error::LimitExceeded(LimitKind::HeapMemory))?;
                for i in 0..len {
                    match self.project(backing_id.to_ptr_val(), offset + i) {
                        Ok(v) => fields.push(v),
                        Err(err) => {
                            self.drop_values(fields)?;
                            return Err(err);
                        }
                    }
                }
                let root = self.alloc_cold(
                    OBJ_LOCAL_ARRAY,
                    0,
                    ColdObject::LocalArray { execution, fields },
                );
                roots.push(self.dup(root)?);
                Ok(root)
            }
            LocalArrayIntrinsic::Length => {
                let fields = self.local_array_fields(execution, args[0])?;
                let len =
                    i32::try_from(fields.len()).map_err(|_| Error::ConstructorFieldOverflow)?;
                Ok(FlatVal::from_int(len))
            }
            LocalArrayIntrinsic::Load => {
                let idx_i = args[1].as_int().ok_or(Error::ExpectedInt)?;
                let idx = usize::try_from(idx_i).map_err(|_| {
                    Error::RangeError("local array index outside its bounds".into())
                })?;
                let item = {
                    let fields = self.local_array_fields(execution, args[0])?;
                    *fields.get(idx).ok_or_else(|| {
                        Error::RangeError("local array index outside its bounds".into())
                    })?
                };
                self.dup(item)
            }
            LocalArrayIntrinsic::Store => {
                let idx_i = args[1].as_int().ok_or(Error::ExpectedInt)?;
                let idx = usize::try_from(idx_i).map_err(|_| {
                    Error::RangeError("local array index outside its bounds".into())
                })?;
                let ptr = self.check_ptr(args[0]).map_err(|_| Error::ExpectedCell)?;
                if word0_kind(self.word0(ptr)) != OBJ_LOCAL_ARRAY {
                    return Err(Error::ExpectedCell);
                }
                let cold_idx = word1_aux_id(self.word1(ptr));
                {
                    let Some(ColdObject::LocalArray {
                        execution: ex,
                        fields,
                    }) = self.cold_get(cold_idx)
                    else {
                        return Err(Error::ExpectedCell);
                    };
                    if *ex != execution {
                        return Err(Error::ForeignCell);
                    }
                    if idx >= fields.len() {
                        return Err(Error::RangeError(
                            "local array index outside its bounds".into(),
                        ));
                    }
                }
                let new_val = self.dup(args[2])?;
                let old = {
                    let Some(ColdObject::LocalArray { fields, .. }) = self.cold_get_mut(cold_idx)
                    else {
                        unreachable!()
                    };
                    mem::replace(&mut fields[idx], new_val)
                };
                self.drop_val(old)?;
                Ok(FlatVal::UNIT)
            }
            LocalArrayIntrinsic::ToList => {
                let raw = self.local_array_fields(execution, args[0])?.to_vec();
                charge(fuel, raw.len())?;
                let mut owned = Vec::with_capacity(raw.len());
                for v in raw {
                    match self.dup(v) {
                        Ok(d) => owned.push(d),
                        Err(err) => {
                            self.drop_values(owned)?;
                            return Err(err);
                        }
                    }
                }
                Ok(self.construct_tagged(TAG_LIST, owned.len(), &owned))
            }
        }
    }

    fn local_array_fields(&self, execution: usize, arr: FlatVal) -> Result<&[FlatVal], Error> {
        let ptr = self.check_ptr(arr).map_err(|_| Error::ExpectedCell)?;
        if word0_kind(self.word0(ptr)) != OBJ_LOCAL_ARRAY {
            return Err(Error::ExpectedCell);
        }
        let Some(ColdObject::LocalArray {
            execution: ex,
            fields,
        }) = self.cold_get(word1_aux_id(self.word1(ptr)))
        else {
            return Err(Error::ExpectedCell);
        };
        if *ex != execution {
            return Err(Error::ForeignCell);
        }
        Ok(fields)
    }
}
