//! `UnpackOwned` on [`super::FlatHeap`]: the guard that admits a uniquely
//! owned tagged or aggregate object, and the unpacking that moves its fields
//! out and may keep the cell as a reuse token.

use std::mem;

use super::cold::ColdObject;
use super::heap::FlatHeap;
use super::interners::TagId;
use super::layout::{
    HEADER_WORDS, OBJ_AGGREGATE, OBJ_FLAG_COLD_PAYLOAD, OBJ_FLAG_HAS_LAYOUT, OBJ_REUSE_TOKEN,
    OBJ_TAGGED, pack_word0, pack_word1, word0_flags, word0_kind, word0_refcount, word0_slot_count,
    word1_aux_id, word1_cap_words, word1_meta,
};
use super::patterns::tagged_boundary_id;
use super::val::FlatVal;
use crate::heap::Error;

impl FlatHeap {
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
}
