//! `FlatHeap` reuse, `BoxedAggregate`/`Aggregate`, and `Local.Array` operations.

use std::mem;

use flick_core::ir::memory::{self, LocalArrayIntrinsic};

use super::cold::ColdObject;
use super::heap::FlatHeap;
use super::interners::{ShapeId, TAG_LIST, TagId};
use super::layout::{
    HEADER_WORDS, OBJ_AGGREGATE, OBJ_BOXED_AGG, OBJ_FLAG_AGGREGATE, OBJ_FLAG_COLD_PAYLOAD,
    OBJ_FLAG_ORDINARY_TAG, OBJ_FLAG_REUSE_ELIGIBLE, OBJ_LOCAL_ARRAY, OBJ_RECORD, OBJ_REUSE_TOKEN,
    OBJ_TAGGED, pack_word0, pack_word1, word0_flags, word0_kind, word0_refcount, word0_slot_count,
    word0_with_flags, word1_aux_id, word1_cap_words, word1_meta,
};
use super::val::FlatVal;
use crate::heap::{Error, ReuseKind};

impl FlatHeap {
    pub fn drop_reuse(&mut self, val: FlatVal) -> Result<FlatVal, Error> {
        if let Err(err) = self.admit_ordinary(val) {
            let _ = self.drop_val(val);
            return Err(err);
        }
        if !val.is_ptr() {
            return Ok(FlatVal::REUSE_NULL);
        }
        let ptr = self.check_ptr(val)?;
        let w0 = self.words[ptr as usize];
        let kind = word0_kind(w0);
        if kind == OBJ_AGGREGATE {
            self.drop_val(val)?;
            return Err(Error::AggregateReuseCandidate);
        }
        if !self.reuse_enabled || (kind != OBJ_TAGGED && kind != OBJ_RECORD) {
            self.drop_val(val)?;
            return Ok(FlatVal::REUSE_NULL);
        }
        let reuse_kind = if kind == OBJ_TAGGED {
            ReuseKind::Tagged
        } else {
            ReuseKind::Record
        };
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0 {
            self.drop_val(val)?;
            return Ok(FlatVal::REUSE_NULL);
        }
        self.stats.drops += 1;
        let rc = self.dec_rc(ptr);
        if rc > 1 {
            self.stats.reuse_fallbacks += 1;
            return Ok(FlatVal::REUSE_NULL);
        }
        let sc = word0_slot_count(w0) as usize;
        let mut children = Vec::with_capacity(sc);
        for i in 0..sc {
            children.push(FlatVal::from_raw(
                self.words[ptr as usize + HEADER_WORDS + i],
            ));
            self.words[ptr as usize + HEADER_WORDS + i] = 0;
        }
        self.drop_values(children)?;
        let w1 = self.words[ptr as usize + 1];
        let cap_words = word1_cap_words(w1);
        let gen14 = self.stamp_gen(ptr);
        let w0 = self.words[ptr as usize];
        let mut flags = word0_flags(w0);
        let meta = match reuse_kind {
            ReuseKind::Tagged => 0,
            ReuseKind::Record => {
                flags &= !super::layout::OBJ_FLAG_HAS_LAYOUT;
                1
            }
        };
        let layout_flag = flags & super::layout::OBJ_FLAG_HAS_LAYOUT;
        self.words[ptr as usize] = pack_word0(OBJ_REUSE_TOKEN, layout_flag, 0, 1);
        self.words[ptr as usize + 1] = pack_word1(0, cap_words, meta);
        Ok(FlatVal::ptr(ptr, gen14))
    }

    pub fn reuse_tagged(
        &mut self,
        token: FlatVal,
        tag: TagId,
        ord_fields: usize,
        fields: &[FlatVal],
    ) -> Result<FlatVal, Error> {
        if token.is_reuse_null() {
            return Ok(self.construct_tagged(tag, ord_fields, fields));
        }
        let ptr = self.check_ptr(token)?;
        let w0 = self.words[ptr as usize];
        let w1 = self.words[ptr as usize + 1];
        if word0_kind(w0) != OBJ_REUSE_TOKEN || word1_meta(w1) != 0 {
            return Err(Error::ExpectedObject);
        }
        let cap = word1_cap_words(w1) as usize;
        let needed = HEADER_WORDS + fields.len();
        if needed <= cap
            && let (Ok(sc), Ok(ord)) = (u16::try_from(fields.len()), u16::try_from(ord_fields))
            && sc < u16::MAX
        {
            self.stats.reuses += 1;
            let flags = if ord_fields == fields.len() {
                OBJ_FLAG_ORDINARY_TAG
            } else {
                0
            };
            let gen14 = self.stamp_gen(ptr);
            self.words[ptr as usize] = pack_word0(OBJ_TAGGED, flags, sc, 1);
            #[expect(clippy::cast_possible_truncation, reason = "validated cap fits u16")]
            let cap16 = cap as u16;
            self.words[ptr as usize + 1] = pack_word1(tag.raw(), cap16, ord);
            for (i, &f) in fields.iter().enumerate() {
                self.words[ptr as usize + HEADER_WORDS + i] = f.raw();
            }
            return Ok(FlatVal::ptr(ptr, gen14));
        }
        self.drop_val(token)?;
        Ok(self.construct_tagged(tag, ord_fields, fields))
    }

    pub fn reuse_record(
        &mut self,
        token: FlatVal,
        shape: ShapeId,
        fields: &[FlatVal],
    ) -> Result<FlatVal, Error> {
        if token.is_reuse_null() {
            return Ok(self.alloc_record_shaped(shape, fields));
        }
        let ptr = self.check_ptr(token)?;
        let w0 = self.words[ptr as usize];
        let w1 = self.words[ptr as usize + 1];
        if word0_kind(w0) != OBJ_REUSE_TOKEN || word1_meta(w1) != 1 {
            return Err(Error::ExpectedRecord);
        }
        let cap = word1_cap_words(w1) as usize;
        let needed = HEADER_WORDS + fields.len();
        if needed <= cap
            && let Ok(sc) = u16::try_from(fields.len())
            && sc < u16::MAX
        {
            self.stats.reuses += 1;
            let gen14 = self.stamp_gen(ptr);
            self.words[ptr as usize] = pack_word0(OBJ_RECORD, 0, sc, 1);
            #[expect(clippy::cast_possible_truncation, reason = "validated cap fits u16")]
            let cap16 = cap as u16;
            self.words[ptr as usize + 1] = pack_word1(shape.raw(), cap16, 0);
            for (i, &f) in fields.iter().enumerate() {
                self.words[ptr as usize + HEADER_WORDS + i] = f.raw();
            }
            return Ok(FlatVal::ptr(ptr, gen14));
        }
        self.drop_val(token)?;
        Ok(self.alloc_record_shaped(shape, fields))
    }

    pub fn alloc_boxed_agg(
        &mut self,
        value: FlatVal,
        layout: Option<memory::CellLayout>,
    ) -> FlatVal {
        let out = self.alloc_cold(
            OBJ_BOXED_AGG,
            0,
            ColdObject::BoxedAgg {
                layout: layout.clone(),
                value,
            },
        );
        self.set_layout(out, layout);
        out
    }

    pub fn unbox_borrow(&mut self, val: FlatVal) -> Result<FlatVal, Error> {
        let ptr = self.check_ptr(val)?;
        if word0_kind(self.word0(ptr)) != OBJ_BOXED_AGG {
            return Err(Error::ExpectedBoxedAggregate);
        }
        let inner = match self.cold_get(word1_aux_id(self.word1(ptr))) {
            Some(ColdObject::BoxedAgg { value, .. }) => *value,
            _ => return Err(Error::ExpectedBoxedAggregate),
        };
        self.dup(inner)
    }

    pub fn unbox_consume(&mut self, val: FlatVal) -> Result<FlatVal, Error> {
        let ptr = self.check_ptr(val)?;
        let w0 = self.word0(ptr);
        if word0_kind(w0) != OBJ_BOXED_AGG {
            let _ = self.drop_val(val);
            return Err(Error::ExpectedBoxedAggregate);
        }
        if word0_refcount(w0) == 1 {
            let w1 = self.word1(ptr);
            let cold_idx = word1_aux_id(w1);
            let Some(cold_obj) = self.take_cold(cold_idx) else {
                return Err(Error::ExpectedBoxedAggregate);
            };
            let cold_bytes = cold_obj.byte_size();
            let ColdObject::BoxedAgg { value, .. } = cold_obj else {
                return Err(Error::ExpectedBoxedAggregate);
            };
            let cap_words = Self::block_cap_words(w0, w1);
            self.clear_layout_flag(ptr, w0);
            let bytes = (cap_words as usize * 8) + cold_bytes;
            self.stats.drops += 1;
            self.stats.frees += 1;
            self.stats.live_objects -= 1;
            self.sub_live_bytes(bytes);
            self.free_block(ptr, cap_words);
            return Ok(value);
        }
        let inner = self.unbox_borrow(val)?;
        self.drop_val(val)?;
        Ok(inner)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive LocalArrayIntrinsic dispatch"
    )]
    #[expect(clippy::cast_sign_loss, reason = "indices checked >= 0 before cast")]
    pub fn local_array_op(
        &mut self,
        execution: usize,
        op: LocalArrayIntrinsic,
        args: &[FlatVal],
    ) -> Result<FlatVal, Error> {
        match op {
            LocalArrayIntrinsic::Make => {
                let len = args[0].as_int().ok_or(Error::ExpectedInt)?;
                if len < 0 {
                    return Err(Error::RangeError("negative local array length".into()));
                }
                let fill = args[1];
                let count = len as usize;
                let mut fields = Vec::with_capacity(count);
                for _ in 0..count {
                    fields.push(self.dup(fill)?);
                }
                Ok(self.alloc_cold(
                    OBJ_LOCAL_ARRAY,
                    0,
                    ColdObject::LocalArray { execution, fields },
                ))
            }
            LocalArrayIntrinsic::FromList => {
                let (backing_id, offset, len) = self.list_view(args[0])?;
                let mut fields = Vec::with_capacity(len);
                for i in 0..len {
                    fields.push(self.project(backing_id.to_ptr_val(), offset + i)?);
                }
                Ok(self.alloc_cold(
                    OBJ_LOCAL_ARRAY,
                    0,
                    ColdObject::LocalArray { execution, fields },
                ))
            }
            LocalArrayIntrinsic::Length => {
                let ptr = self.check_ptr(args[0])?;
                if word0_kind(self.words[ptr as usize]) != OBJ_LOCAL_ARRAY {
                    return Err(Error::ExpectedCell);
                }
                let cold_idx = word1_aux_id(self.words[ptr as usize + 1]);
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
                Ok(FlatVal::from_int(
                    i32::try_from(fields.len()).unwrap_or(i32::MAX),
                ))
            }
            LocalArrayIntrinsic::Load => {
                let ptr = self.check_ptr(args[0])?;
                let idx = args[1].as_int().ok_or(Error::ExpectedInt)?;
                if word0_kind(self.words[ptr as usize]) != OBJ_LOCAL_ARRAY {
                    return Err(Error::ExpectedCell);
                }
                let cold_idx = word1_aux_id(self.words[ptr as usize + 1]);
                let elem = match self.cold_get(cold_idx) {
                    Some(ColdObject::LocalArray {
                        execution: ex,
                        fields,
                    }) => {
                        if *ex != execution {
                            return Err(Error::ForeignCell);
                        }
                        if idx < 0 || idx as usize >= fields.len() {
                            return Err(Error::RangeError(
                                "local array index outside its bounds".into(),
                            ));
                        }
                        fields[idx as usize]
                    }
                    _ => return Err(Error::ExpectedCell),
                };
                self.dup(elem)
            }
            LocalArrayIntrinsic::Store => {
                let arr_val = args[0];
                let idx = args[1].as_int().ok_or(Error::ExpectedInt)?;
                let new_val = args[2];
                let ptr = self.check_ptr(arr_val)?;
                if word0_kind(self.words[ptr as usize]) != OBJ_LOCAL_ARRAY {
                    self.drop_val(new_val)?;
                    return Err(Error::ExpectedCell);
                }
                let cold_idx = word1_aux_id(self.words[ptr as usize + 1]);
                let rc = word0_refcount(self.words[ptr as usize]);
                if rc == 1 {
                    self.stats.reuses += 1;
                    let dup_new = self.dup(new_val)?;
                    let Some(ColdObject::LocalArray {
                        execution: ex,
                        fields,
                    }) = self.cold_get_mut(cold_idx)
                    else {
                        self.drop_val(dup_new)?;
                        return Err(Error::ExpectedCell);
                    };
                    if *ex != execution {
                        self.drop_val(dup_new)?;
                        return Err(Error::ForeignCell);
                    }
                    if idx < 0 || idx as usize >= fields.len() {
                        self.drop_val(dup_new)?;
                        return Err(Error::RangeError(
                            "local array index outside its bounds".into(),
                        ));
                    }
                    let old = mem::replace(&mut fields[idx as usize], dup_new);
                    self.drop_val(old)?;
                    self.inc_rc(ptr);
                    return Ok(arr_val);
                }
                let cloned = match self.cold_get(cold_idx) {
                    Some(ColdObject::LocalArray {
                        execution: ex,
                        fields,
                    }) => {
                        if *ex != execution {
                            return Err(Error::ForeignCell);
                        }
                        if idx < 0 || idx as usize >= fields.len() {
                            return Err(Error::RangeError(
                                "local array index outside its bounds".into(),
                            ));
                        }
                        fields.clone()
                    }
                    _ => return Err(Error::ExpectedCell),
                };
                let mut owned = Vec::with_capacity(cloned.len());
                for (i, item) in cloned.into_iter().enumerate() {
                    if i == idx as usize {
                        owned.push(self.dup(new_val)?);
                    } else {
                        owned.push(self.dup(item)?);
                    }
                }
                Ok(self.alloc_cold(
                    OBJ_LOCAL_ARRAY,
                    0,
                    ColdObject::LocalArray {
                        execution,
                        fields: owned,
                    },
                ))
            }
            LocalArrayIntrinsic::ToList => {
                let ptr = self.check_ptr(args[0])?;
                if word0_kind(self.words[ptr as usize]) != OBJ_LOCAL_ARRAY {
                    return Err(Error::ExpectedCell);
                }
                let cold_idx = word1_aux_id(self.words[ptr as usize + 1]);
                let raw = match self.cold_get(cold_idx) {
                    Some(ColdObject::LocalArray {
                        execution: ex,
                        fields,
                    }) => {
                        if *ex != execution {
                            return Err(Error::ForeignCell);
                        }
                        fields.clone()
                    }
                    _ => return Err(Error::ExpectedCell),
                };
                let mut owned = Vec::with_capacity(raw.len());
                for v in raw {
                    owned.push(self.dup(v)?);
                }
                Ok(self.construct_tagged(TAG_LIST, owned.len(), &owned))
            }
        }
    }

    pub fn flag_reuse_eligible(&mut self, val: FlatVal) -> Result<(), Error> {
        if let Ok(ptr) = self.check_ptr(val) {
            let w0 = self.words[ptr as usize];
            let new_flags = word0_flags(w0) | OBJ_FLAG_REUSE_ELIGIBLE;
            self.words[ptr as usize] = word0_with_flags(w0, new_flags);
        }
        Ok(())
    }

    pub fn tagged_tag(&self, val: FlatVal) -> Result<TagId, Error> {
        self.tagged_info(val).map(|(t, _, _)| t)
    }

    pub fn aggregate_info(&self, val: FlatVal) -> Result<(TagId, usize, usize, bool), Error> {
        if let Some(raw_tag) = val.as_nominal_tag_id() {
            return Ok((TagId::from_raw(raw_tag), 0, 0, false));
        }
        let ptr = self.check_ptr(val)?;
        let w0 = self.words[ptr as usize];
        let kind = word0_kind(w0);
        if kind != OBJ_TAGGED && kind != OBJ_RECORD && kind != OBJ_AGGREGATE {
            return Err(Error::ExpectedAggregate);
        }
        let is_agg = (word0_flags(w0) & OBJ_FLAG_AGGREGATE) != 0;
        let sc = word0_slot_count(w0) as usize;
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
            let w1 = self.words[ptr as usize + 1];
            Ok((
                TagId::from_raw(word1_aux_id(w1)),
                word1_meta(w1) as usize,
                sc,
                is_agg,
            ))
        } else {
            let cold_idx = word1_aux_id(self.words[ptr as usize + 1]);
            match self.cold_get(cold_idx) {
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
                ) => Ok((*tag, *ordinary_fields, fields.len(), is_agg)),
                Some(ColdObject::LargeRecord { fields, .. }) => {
                    Ok((TagId::from_raw(0), fields.len(), fields.len(), is_agg))
                }
                _ => Ok((TagId::from_raw(0), 0, 0, is_agg)),
            }
        }
    }

    pub fn alloc_aggregate(
        &mut self,
        tag: TagId,
        ordinary_fields: usize,
        fields: &[FlatVal],
    ) -> FlatVal {
        if let (Ok(sc), Ok(ord)) = (u16::try_from(fields.len()), u16::try_from(ordinary_fields))
            && sc < u16::MAX
        {
            let val = self.alloc_inline_header(
                OBJ_AGGREGATE,
                OBJ_FLAG_AGGREGATE,
                sc,
                tag.raw(),
                HEADER_WORDS + sc as usize,
                ord,
            );
            let ptr = val.ptr_word_idx().expect("agg ptr");
            for (i, &f) in fields.iter().enumerate() {
                self.words[ptr as usize + HEADER_WORDS + i] = f.raw();
            }
            return val;
        }
        self.alloc_cold(
            OBJ_AGGREGATE,
            OBJ_FLAG_AGGREGATE | OBJ_FLAG_COLD_PAYLOAD,
            ColdObject::LargeAggregate {
                tag,
                ordinary_fields,
                fields: fields.to_vec(),
            },
        )
    }
}
