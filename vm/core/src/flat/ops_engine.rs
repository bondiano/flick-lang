//! Engine-specific aggregate/tagged construction, typed reuse, and rooted
//! `Local.Array` operations on [`super::FlatHeap`]; `UnpackOwned` is in
//! [`super::ops_unpack`].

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

    /// Builds a constructor of `values`: the fields, then the dictionaries from
    /// `ordinary_fields` on. The caller keeps the values when this fails.
    pub fn construct_with_rep_and_layout(
        &mut self,
        tag: TagId,
        values: &[FlatVal],
        ordinary_fields: usize,
        rep: ValueRep,
        layout: Option<&CellLayout>,
    ) -> Result<FlatVal, Error> {
        self.admit_ordinary_slice(values)?;
        tagged_boundary_id(tag, ordinary_fields, values.len())?;
        Ok(match rep {
            // a C struct is a tagged object on this heap
            ValueRep::Cell | ValueRep::CStruct(_) => {
                if layout.is_some() {
                    let val = self.construct_tagged_boxed(tag, ordinary_fields, values);
                    self.set_layout(val, layout.cloned());
                    val
                } else {
                    self.construct_tagged(tag, ordinary_fields, values)
                }
            }
            ValueRep::Aggregate => self.alloc_aggregate(tag, ordinary_fields, values),
        })
    }

    /// Builds a constructor of `values`, the fields and then the dictionaries
    /// from `ordinary_fields` on, in the memory of `candidate` when that is free
    /// and fits. On failure `values` holds all that is still to release, the
    /// candidate with it.
    pub fn reuse_with_dicts_and_layout(
        &mut self,
        candidate: FlatVal,
        tag: TagId,
        values: &mut Vec<FlatVal>,
        ordinary_fields: usize,
        layout: Option<&CellLayout>,
    ) -> Result<FlatVal, Error> {
        let reusable = match self.check_reuse(candidate, tag, values, ordinary_fields, layout) {
            Ok(reusable) => reusable,
            Err(err) => {
                values.push(candidate);
                return Err(err);
            }
        };
        let Some(ptr) = reusable else {
            self.stats.reuse_fallbacks += 1;
            self.drop_val(candidate)?;
            let out = if layout.is_some() {
                let out = self.construct_tagged_boxed(tag, ordinary_fields, values);
                self.set_layout(out, layout.cloned());
                out
            } else {
                self.construct_tagged(tag, ordinary_fields, values)
            };
            values.clear();
            return Ok(out);
        };
        let total = values.len();
        let w0 = self.word0(ptr);
        let mut flags = word0_flags(w0) & OBJ_FLAG_HAS_LAYOUT;
        if ordinary_fields == total {
            flags |= OBJ_FLAG_ORDINARY_TAG;
        }
        let gen14 = self.stamp_gen(ptr);
        let cap = word1_cap_words(self.word1(ptr));
        #[expect(
            clippy::cast_possible_truncation,
            reason = "total and ordinary_fields verified <= u16"
        )]
        {
            self.words[ptr as usize] = pack_word0(OBJ_TAGGED, flags, total as u16, 1);
            self.words[ptr as usize + 1] = pack_word1(tag.raw(), cap, ordinary_fields as u16);
        }
        // the slots of a token hold nothing, those of a tagged value one field each
        let held = word0_kind(w0) == OBJ_TAGGED;
        for (slot, value) in (ptr as usize + HEADER_WORDS..).zip(values.iter_mut()) {
            let old = mem::replace(&mut self.words[slot], value.raw());
            *value = if held {
                FlatVal::from_raw(old)
            } else {
                FlatVal::UNINIT
            };
        }
        self.stats.reuses += 1;
        self.drop_batch(values)?;
        Ok(FlatVal::ptr(ptr, gen14))
    }

    /// The cell of `candidate` when the new constructor can take it over.
    fn check_reuse(
        &self,
        candidate: FlatVal,
        tag: TagId,
        values: &[FlatVal],
        ordinary_fields: usize,
        layout: Option<&CellLayout>,
    ) -> Result<Option<u32>, Error> {
        if let Ok(ptr) = self.check_ptr(candidate)
            && word0_kind(self.word0(ptr)) == OBJ_AGGREGATE
        {
            return Err(Error::AggregateReuseCandidate);
        }
        self.admit_reuse_candidate(candidate)?;
        self.admit_ordinary_slice(values)?;
        let total = values.len();
        tagged_boundary_id(tag, ordinary_fields, total)?;
        if !self.reuse_enabled || candidate.is_reuse_null() {
            return Ok(None);
        }
        let Ok(ptr) = self.check_ptr(candidate) else {
            return Ok(None);
        };
        let (w0, w1) = (self.word0(ptr), self.word1(ptr));
        let cold = (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0;
        if cold || word0_refcount(w0) != 1 || self.cell_layout(candidate) != layout {
            return Ok(None);
        }
        let fits = match word0_kind(w0) {
            OBJ_REUSE_TOKEN if word1_meta(w1) == 0 => {
                HEADER_WORDS + total <= word1_cap_words(w1) as usize
            }
            OBJ_TAGGED => {
                let old_len = word0_slot_count(w0) as usize;
                let old_tag = TagId::from_raw(word1_aux_id(w1));
                tagged_boundary_id(old_tag, word1_meta(w1) as usize, old_len)?;
                old_len == total
            }
            _ => false,
        };
        Ok((fits && total < u16::MAX as usize).then_some(ptr))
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
