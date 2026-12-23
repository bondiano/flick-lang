//! Core `FlatHeap` operations: RC dup/drop, 64-bit numeric boxing, inline
//! tagged/record/closure/var/slice operations.

use super::cold::{ColdObject, FlatSeqData};
use super::heap::{FlatHeap, FlatId};
use super::interners::{TAG_LIST, TAG_TUPLE, TagId};
use super::layout::{
    HEADER_WORDS, LIST_SLICE_WORDS, OBJ_AGGREGATE, OBJ_BOXED_F64, OBJ_CLOSURE, OBJ_COLD,
    OBJ_FLAG_COLD_PAYLOAD, OBJ_FLAG_ORDINARY_TAG, OBJ_I64, OBJ_LIST_SLICE, OBJ_RECORD,
    OBJ_REUSE_TOKEN, OBJ_SEQ, OBJ_TAGGED, OBJ_U64, OBJ_VAR_CELL, VAR_CELL_WORDS, word0_flags,
    word0_kind, word0_refcount, word0_slot_count, word0_with_refcount, word1_aux_id, word1_meta,
};
use super::val::FlatVal;
use crate::heap::{Error, ObjectId};

type HeaderInfo = (u8, u8, u16, u32, u32, u16, u16);

impl FlatHeap {
    pub fn from_int64(&mut self, n: i64) -> FlatVal {
        self.alloc_scalar64(OBJ_I64, n.cast_unsigned())
    }

    pub fn from_uint64(&mut self, n: u64) -> FlatVal {
        self.alloc_scalar64(OBJ_U64, n)
    }

    pub fn from_float(&mut self, f: f64) -> FlatVal {
        FlatVal::try_from_float(f)
            .unwrap_or_else(|| self.alloc_scalar64(OBJ_BOXED_F64, f.to_bits()))
    }

    pub fn as_int64(&self, val: FlatVal) -> Result<i64, Error> {
        let ptr = self.check_ptr(val)?;
        if word0_kind(self.word0(ptr)) != OBJ_I64 {
            return Err(Error::ExpectedInt);
        }
        Ok(self.word1(ptr).cast_signed())
    }

    pub fn as_uint64(&self, val: FlatVal) -> Result<u64, Error> {
        let ptr = self.check_ptr(val)?;
        if word0_kind(self.word0(ptr)) != OBJ_U64 {
            return Err(Error::ExpectedInt);
        }
        Ok(self.word1(ptr))
    }

    pub fn as_float(&self, val: FlatVal) -> Result<f64, Error> {
        if let Some(f) = val.as_unboxed_float() {
            return Ok(f);
        }
        let ptr = self.check_ptr(val)?;
        if word0_kind(self.word0(ptr)) != OBJ_BOXED_F64 {
            return Err(Error::ExpectedFloat);
        }
        Ok(f64::from_bits(self.word1(ptr)))
    }

    #[inline]
    pub fn dup(&mut self, val: FlatVal) -> Result<FlatVal, Error> {
        if !val.is_ptr() {
            if val.is_reuse_null() {
                return Err(Error::ReuseTokenEscape);
            }
            return Ok(val);
        }
        self.dup_ptr(val)
    }

    fn dup_ptr(&mut self, val: FlatVal) -> Result<FlatVal, Error> {
        let ptr = self.check_ptr(val)?;
        let w0 = self.word0(ptr);
        if word0_kind(w0) == OBJ_REUSE_TOKEN {
            return Err(Error::ReuseTokenEscape);
        }
        self.stats.dups += 1;
        self.inc_rc(ptr);
        Ok(val)
    }

    pub fn dup_id(&mut self, id: FlatId) -> Result<FlatVal, Error> {
        self.dup(id.to_ptr_val())
    }

    #[inline]
    pub fn drop_val(&mut self, val: FlatVal) -> Result<(), Error> {
        if !val.is_ptr() {
            return Ok(());
        }
        self.drop_ptr(val)
    }

    fn drop_ptr(&mut self, val: FlatVal) -> Result<(), Error> {
        let ptr = self.check_ptr(val)?;
        self.stats.drops += 1;
        let rc = self.dec_rc(ptr);
        if rc > 1 {
            return Ok(());
        }
        self.free_object_tree(ptr)
    }

    pub fn drop_values(&mut self, values: Vec<FlatVal>) -> Result<(), Error> {
        if self.should_defer_drops() {
            self.push_pending_batch(values);
            let budget = self.drop_budget.unwrap_or(0);
            if budget > 0 {
                self.drain_drops(budget)?;
            }
            return Ok(());
        }
        if self.pending_drop_items > 0 {
            self.drain_all_drops()?;
        }
        let mut stack = values;
        while let Some(v) = stack.pop() {
            if !v.is_ptr() {
                continue;
            }
            let ptr = self.check_ptr(v)?;
            self.stats.drops += 1;
            let rc = self.dec_rc(ptr);
            if rc > 1 {
                continue;
            }
            self.release_single_ptr(ptr, &mut stack);
        }
        Ok(())
    }

    fn free_object_tree(&mut self, root_ptr: u32) -> Result<(), Error> {
        if self.should_defer_drops() {
            self.release_single_ptr_deferred(root_ptr);
            let remaining = self.drop_budget.unwrap_or(0).saturating_sub(1);
            if remaining > 0 {
                self.drain_drops(remaining)?;
            }
            return Ok(());
        }
        if self.pending_drop_items > 0 {
            self.drain_all_drops()?;
        }
        let mut stack = Vec::new();
        self.release_single_ptr(root_ptr, &mut stack);
        while let Some(v) = stack.pop() {
            if !v.is_ptr() {
                continue;
            }
            let ptr = self.check_ptr(v)?;
            self.stats.drops += 1;
            let rc = self.dec_rc(ptr);
            if rc > 1 {
                continue;
            }
            self.release_single_ptr(ptr, &mut stack);
        }
        Ok(())
    }

    fn release_single_ptr(&mut self, ptr: u32, stack: &mut Vec<FlatVal>) {
        let w0 = self.words[ptr as usize];
        let w1 = self.words[ptr as usize + 1];
        let slot_count = word0_slot_count(w0) as usize;
        for i in 0..slot_count {
            let child = FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS + i]);
            if child.is_ptr() {
                stack.push(child);
            }
        }
        let mut bytes = Self::block_cap_words(w0, w1) as usize * 8;
        if let Some(cold_idx) = Self::cold_idx_of_header(w0, w1)
            && let Some(cold_obj) = self.take_cold(cold_idx)
        {
            bytes += cold_obj.byte_size();
            self.note_cold_drop(&cold_obj);
            cold_obj.push_children(stack);
        }
        let cap_words = Self::block_cap_words(w0, w1);
        self.clear_layout_flag(ptr, w0);
        self.stats.frees += 1;
        self.stats.live_objects -= 1;
        self.sub_live_bytes(bytes);
        self.free_block(ptr, cap_words);
    }

    pub fn construct_tagged(
        &mut self,
        tag: TagId,
        ordinary_fields: usize,
        fields: &[FlatVal],
    ) -> FlatVal {
        if fields.is_empty() && ordinary_fields == 0 && !tag.as_str().starts_with('$') {
            return FlatVal::nominal(tag.raw());
        }
        self.construct_tagged_boxed(tag, ordinary_fields, fields)
    }

    pub fn construct_tagged_boxed(
        &mut self,
        tag: TagId,
        ordinary_fields: usize,
        fields: &[FlatVal],
    ) -> FlatVal {
        let flags = if ordinary_fields == fields.len() {
            OBJ_FLAG_ORDINARY_TAG
        } else {
            0
        };
        if let (Ok(sc), Ok(ord)) = (u16::try_from(fields.len()), u16::try_from(ordinary_fields))
            && sc < u16::MAX
        {
            let total_words = HEADER_WORDS + sc as usize;
            let val = self.alloc_inline_header(OBJ_TAGGED, flags, sc, tag.raw(), total_words, ord);
            let ptr = val.ptr_word_idx().expect("inline tagged ptr");
            for (i, &f) in fields.iter().enumerate() {
                self.words[ptr as usize + HEADER_WORDS + i] = f.raw();
            }
            return val;
        }
        self.alloc_cold(
            OBJ_TAGGED,
            flags | OBJ_FLAG_COLD_PAYLOAD,
            ColdObject::LargeTagged {
                tag,
                ordinary_fields,
                fields: fields.to_vec(),
            },
        )
    }

    pub fn tagged_info(&self, val: FlatVal) -> Result<(TagId, usize, usize), Error> {
        if let Some(raw_tag) = val.as_nominal_tag_id() {
            return Ok((TagId::from_raw(raw_tag), 0, 0));
        }
        let ptr = self.check_ptr(val)?;
        let w0 = self.words[ptr as usize];
        if word0_kind(w0) != OBJ_TAGGED {
            return Err(Error::ExpectedObject);
        }
        let w1 = self.words[ptr as usize + 1];
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0 {
            match self.cold_get(word1_aux_id(w1)) {
                Some(ColdObject::LargeTagged {
                    tag,
                    ordinary_fields,
                    fields,
                }) => return Ok((*tag, *ordinary_fields, fields.len())),
                Some(ColdObject::CStruct(data)) => {
                    let tag = data.tag().ok_or(Error::ExpectedObject)?;
                    return Ok((tag, data.len(), data.len()));
                }
                _ => {}
            }
        }
        Ok((
            TagId::from_raw(word1_aux_id(w1)),
            word1_meta(w1) as usize,
            word0_slot_count(w0) as usize,
        ))
    }

    #[inline]
    pub fn match_tagged_fast(
        &self,
        val: FlatVal,
        expected_tag: TagId,
        expected_arity: usize,
    ) -> Option<u32> {
        if expected_arity == 0 && val == FlatVal::nominal(expected_tag.raw()) {
            return Some(0);
        }
        let ptr = self.check_ptr(val).ok()?;
        let w0 = self.words[ptr as usize];
        if word0_kind(w0) != OBJ_TAGGED {
            return None;
        }
        let w1 = self.words[ptr as usize + 1];
        if word0_slot_count(w0) as usize == expected_arity
            && (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0
            && word1_aux_id(w1) == expected_tag.raw()
        {
            return Some(ptr);
        }
        None
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "FlatHeap identities and slice lengths fit target pointer width"
    )]
    pub fn project(&mut self, val: FlatVal, index: usize) -> Result<FlatVal, Error> {
        let ptr = self.check_ptr(val)?;
        let w0 = self.words[ptr as usize];
        let kind = word0_kind(w0);
        let child = match kind {
            OBJ_TAGGED | OBJ_RECORD | OBJ_AGGREGATE | OBJ_CLOSURE => {
                if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
                    let sc = word0_slot_count(w0) as usize;
                    if index >= sc {
                        return Err(Error::MissingField {
                            object: ObjectId::from_raw(self.identity as usize, ptr as usize, 0),
                            field: index,
                        });
                    }
                    FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS + index])
                } else {
                    let w1 = self.words[ptr as usize + 1];
                    match self.cold_get(word1_aux_id(w1)) {
                        Some(
                            ColdObject::LargeTagged { fields, .. }
                            | ColdObject::LargeRecord { fields, .. }
                            | ColdObject::LargeAggregate { fields, .. }
                            | ColdObject::LargeClosure {
                                captures: fields, ..
                            },
                        ) => *fields.get(index).ok_or_else(|| Error::MissingField {
                            object: ObjectId::from_raw(self.identity as usize, ptr as usize, 0),
                            field: index,
                        })?,
                        Some(ColdObject::CStruct(data)) => {
                            data.field(index).ok_or_else(|| Error::MissingField {
                                object: ObjectId::from_raw(self.identity as usize, ptr as usize, 0),
                                field: index,
                            })?
                        }
                        _ => {
                            return Err(Error::MissingField {
                                object: ObjectId::from_raw(self.identity as usize, ptr as usize, 0),
                                field: index,
                            });
                        }
                    }
                }
            }
            OBJ_COLD | OBJ_SEQ => {
                let w1 = self.words[ptr as usize + 1];
                let Some(
                    ColdObject::Task { captures, .. }
                    | ColdObject::Seq(FlatSeqData::Generator { captures, .. }),
                ) = self.cold_get(word1_aux_id(w1))
                else {
                    return Err(Error::ExpectedObject);
                };
                *captures.get(index).ok_or_else(|| Error::MissingField {
                    object: ObjectId::from_raw(self.identity as usize, ptr as usize, 0),
                    field: index,
                })?
            }
            OBJ_LIST_SLICE => {
                let backing = FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS]);
                let w1 = self.words[ptr as usize + 1];
                let offset = word1_aux_id(w1) as usize;
                let len = self.words[ptr as usize + HEADER_WORDS + 1] as usize;
                if index >= len {
                    return Err(Error::MissingField {
                        object: ObjectId::from_raw(self.identity as usize, ptr as usize, 0),
                        field: index,
                    });
                }
                return self.project(backing, offset + index);
            }
            _ => return Err(Error::ExpectedObject),
        };
        self.dup(child)
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "execution ID fits u32 FlatHeap header aux field"
    )]
    pub fn alloc_var(&mut self, exec: usize, initial: FlatVal) -> FlatVal {
        let val = self.alloc_inline_header(OBJ_VAR_CELL, 0, 1, exec as u32, VAR_CELL_WORDS, 0);
        let ptr = val.ptr_word_idx().expect("var ptr");
        self.words[ptr as usize + HEADER_WORDS] = initial.raw();
        val
    }

    pub fn var_get(&mut self, var: FlatVal, exec: usize) -> Result<FlatVal, Error> {
        let ptr = self.check_ptr(var)?;
        let w0 = self.words[ptr as usize];
        if word0_kind(w0) != OBJ_VAR_CELL {
            return Err(Error::ExpectedVar);
        }
        let w1 = self.words[ptr as usize + 1];
        if word1_aux_id(w1) as usize != exec {
            return Err(Error::ForeignVar);
        }
        let inner = FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS]);
        self.dup(inner)
    }

    pub fn var_set(&mut self, var: FlatVal, exec: usize, new_val: FlatVal) -> Result<(), Error> {
        let ptr = match self.check_ptr(var) {
            Ok(ptr) => ptr,
            Err(err) => {
                self.drop_val(new_val)?;
                return Err(err);
            }
        };
        let w0 = self.words[ptr as usize];
        if word0_kind(w0) != OBJ_VAR_CELL {
            self.drop_val(new_val)?;
            return Err(Error::ExpectedVar);
        }
        let w1 = self.words[ptr as usize + 1];
        if word1_aux_id(w1) as usize != exec {
            self.drop_val(new_val)?;
            return Err(Error::ForeignVar);
        }
        let old = FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS]);
        self.words[ptr as usize + HEADER_WORDS] = new_val.raw();
        self.drop_val(old)
    }

    /// Takes the inner value out of `var`, leaving `FlatVal::UNIT` in the cell
    /// without bumping the inner value's refcount, so unique updates like `++=`
    /// preserve `rc == 1`.
    pub fn var_take_for_update(&mut self, var: FlatVal, exec: usize) -> Result<FlatVal, Error> {
        let ptr = self.check_ptr(var)?;
        let w0 = self.words[ptr as usize];
        if word0_kind(w0) != OBJ_VAR_CELL {
            return Err(Error::ExpectedVar);
        }
        let w1 = self.words[ptr as usize + 1];
        if word1_aux_id(w1) as usize != exec {
            return Err(Error::ForeignVar);
        }
        let inner = FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS]);
        self.words[ptr as usize + HEADER_WORDS] = FlatVal::UNIT.raw();
        Ok(inner)
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "list slice offset fits u32 FlatHeap header"
    )]
    pub fn alloc_list_slice(&mut self, backing: FlatVal, offset: usize, len: usize) -> FlatVal {
        let val =
            self.alloc_inline_header(OBJ_LIST_SLICE, 0, 1, offset as u32, LIST_SLICE_WORDS, 0);
        let ptr = val.ptr_word_idx().expect("list slice ptr");
        self.words[ptr as usize + HEADER_WORDS] = backing.raw();
        self.words[ptr as usize + HEADER_WORDS + 1] = len as u64;
        val
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "list slice len fits target usize"
    )]
    pub fn list_view(&self, val: FlatVal) -> Result<(FlatId, usize, usize), Error> {
        let ptr = self.check_ptr(val)?;
        let w0 = self.words[ptr as usize];
        match word0_kind(w0) {
            OBJ_LIST_SLICE => {
                let backing = FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS]);
                let backing_id = FlatId::from_ptr_val(backing).ok_or(Error::PatternKind("list"))?;
                let offset = word1_aux_id(self.words[ptr as usize + 1]) as usize;
                let len = self.words[ptr as usize + HEADER_WORDS + 1] as usize;
                Ok((backing_id, offset, len))
            }
            OBJ_TAGGED => {
                let (tag, ord, len) = self.tagged_info(val)?;
                if tag != TAG_LIST || ord != len {
                    return Err(Error::PatternKind("list"));
                }
                Ok((FlatId::from_ptr_val(val).expect("ptr"), 0, len))
            }
            _ => Err(Error::PatternKind("list")),
        }
    }

    pub fn tuple_tag(&self) -> TagId {
        TAG_TUPLE
    }

    /// Reads `(kind, flags, slot_count, rc, aux_id, cap_words, meta)` cleanly in debug/tests.
    pub fn header_info(&self, val: FlatVal) -> Result<HeaderInfo, Error> {
        let ptr = self.check_ptr(val)?;
        let w0 = self.words[ptr as usize];
        let w1 = self.words[ptr as usize + 1];
        Ok((
            word0_kind(w0),
            word0_flags(w0),
            word0_slot_count(w0),
            word0_refcount(w0),
            word1_aux_id(w1),
            Self::block_cap_words(w0, w1),
            word1_meta(w1),
        ))
    }

    #[inline]
    pub(crate) fn inc_rc(&mut self, ptr: u32) {
        let w0 = self.words[ptr as usize];
        let rc = word0_refcount(w0).saturating_add(1);
        self.words[ptr as usize] = word0_with_refcount(w0, rc);
    }

    #[inline]
    pub(crate) fn dec_rc(&mut self, ptr: u32) -> u32 {
        let w0 = self.words[ptr as usize];
        let rc = word0_refcount(w0);
        if rc > 1 {
            self.words[ptr as usize] = word0_with_refcount(w0, rc - 1);
        }
        rc
    }
}
