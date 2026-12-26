//! O(1) amortized in-place `$list` concatenation for unaliased [`FlatHeap`]
//! backings and unique zero-offset `OBJ_LIST_SLICE` prefixes.

use std::mem;

use super::cold::ColdObject;
use super::heap::{FlatHeap, FlatId, LARGE_BUCKETS};
use super::interners::TAG_LIST;
use super::layout::{
    HEADER_WORDS, OBJ_FLAG_COLD_PAYLOAD, OBJ_FLAG_ORDINARY_TAG, OBJ_LIST_SLICE, OBJ_TAGGED,
    pack_word0, pack_word1, word0_flags, word0_kind, word0_refcount, word0_slot_count,
    word1_aux_id, word1_cap_words,
};
use super::val::FlatVal;
use crate::heap::Error;
use crate::sandbox::LimitKind;

#[derive(Clone, Copy)]
enum FlatAppendTarget {
    Flat(u32),
    PrefixSlice {
        slice_ptr: u32,
        backing_ptr: u32,
        prefix_len: usize,
    },
}

impl FlatHeap {
    pub(super) fn reserve_growth_bytes(&mut self, extra_bytes: usize) -> Result<(), Error> {
        if self
            .byte_limit
            .is_some_and(|cap| self.live_bytes.saturating_add(extra_bytes) > cap)
        {
            self.byte_limit_exceeded = true;
            return Err(Error::LimitExceeded(LimitKind::HeapMemory));
        }
        Ok(())
    }

    fn flat_list_slots_len(&self, ptr: u32) -> Result<usize, Error> {
        let w0 = self.word0(ptr);
        if word0_kind(w0) != OBJ_TAGGED {
            return Err(Error::PatternKind("list"));
        }
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
            Ok(word0_slot_count(w0) as usize)
        } else if let Some(ColdObject::LargeTagged { fields, .. }) =
            self.cold_get(word1_aux_id(self.word1(ptr)))
        {
            Ok(fields.len())
        } else {
            Err(Error::PatternKind("list"))
        }
    }

    fn unique_list_append_target(&self, left: FlatVal) -> Result<Option<FlatAppendTarget>, Error> {
        if !self.reuse_enabled || !left.is_ptr() {
            return Ok(None);
        }
        let ptr = self.check_ptr(left)?;
        let w0 = self.word0(ptr);
        if word0_refcount(w0) != 1 {
            return Ok(None);
        }
        match word0_kind(w0) {
            OBJ_TAGGED => {
                let (tag, ord, len) = self.tagged_info(left)?;
                if tag == TAG_LIST && ord == len {
                    Ok(Some(FlatAppendTarget::Flat(ptr)))
                } else {
                    Ok(None)
                }
            }
            OBJ_LIST_SLICE => {
                let offset = word1_aux_id(self.word1(ptr)) as usize;
                if offset != 0 {
                    return Ok(None);
                }
                let len = usize::try_from(self.words[ptr as usize + HEADER_WORDS + 1])
                    .map_err(|_| Error::PatternKind("list"))?;
                let backing = FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS]);
                let backing_ptr = self.check_ptr(backing)?;
                let bw0 = self.word0(backing_ptr);
                if word0_refcount(bw0) != 1 || word0_kind(bw0) != OBJ_TAGGED {
                    return Ok(None);
                }
                let (btag, bord, blen) = self.tagged_info(backing)?;
                if btag == TAG_LIST && bord == blen {
                    Ok(Some(FlatAppendTarget::PrefixSlice {
                        slice_ptr: ptr,
                        backing_ptr,
                        prefix_len: len,
                    }))
                } else {
                    Ok(None)
                }
            }
            _ => Ok(None),
        }
    }

    pub(super) fn is_unique_flat_list(&self, value: FlatVal) -> Result<Option<u32>, Error> {
        if !value.is_ptr() {
            return Ok(None);
        }
        let ptr = self.check_ptr(value)?;
        let w0 = self.word0(ptr);
        if word0_refcount(w0) != 1 || word0_kind(w0) != OBJ_TAGGED {
            return Ok(None);
        }
        let (tag, ord, len) = self.tagged_info(value)?;
        if tag == TAG_LIST && ord == len {
            Ok(Some(ptr))
        } else {
            Ok(None)
        }
    }

    pub(super) fn take_unique_flat_list_fields(&mut self, ptr: u32) -> Result<Vec<FlatVal>, Error> {
        let w0 = self.word0(ptr);
        let w1 = self.word1(ptr);
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
            let sc = word0_slot_count(w0) as usize;
            let mut out = Vec::with_capacity(sc);
            let base = ptr as usize + HEADER_WORDS;
            for i in 0..sc {
                out.push(FlatVal::from_raw(self.words[base + i]));
                self.words[base + i] = 0;
            }
            self.words[ptr as usize] =
                pack_word0(OBJ_TAGGED, OBJ_FLAG_ORDINARY_TAG, 0, word0_refcount(w0));
            self.words[ptr as usize + 1] = pack_word1(TAG_LIST.raw(), word1_cap_words(w1), 0);
            Ok(out)
        } else {
            let cold_idx = word1_aux_id(w1);
            let taken = {
                let Some(ColdObject::LargeTagged {
                    ordinary_fields,
                    fields,
                    ..
                }) = self.cold_get_mut(cold_idx)
                else {
                    return Err(Error::PatternKind("list"));
                };
                *ordinary_fields = 0;
                mem::take(fields)
            };
            self.sub_live_bytes(taken.len().saturating_mul(8));
            Ok(taken)
        }
    }

    pub(super) fn copy_flat_slice_values(
        &mut self,
        src_ptr: u32,
        offset: usize,
        len: usize,
    ) -> Result<Vec<FlatVal>, Error> {
        let mut out = Vec::new();
        if out.try_reserve(len).is_err() {
            self.byte_limit_exceeded = true;
            return Err(Error::LimitExceeded(LimitKind::HeapMemory));
        }
        for i in 0..len {
            let w0 = self.word0(src_ptr);
            let raw = if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
                let sc = word0_slot_count(w0) as usize;
                if offset + i >= sc {
                    self.drop_values(out)?;
                    return Err(Error::PatternKind("list"));
                }
                self.slot(src_ptr, offset + i)
            } else {
                let Some(ColdObject::LargeTagged { fields, .. }) =
                    self.cold_get(word1_aux_id(self.word1(src_ptr)))
                else {
                    self.drop_values(out)?;
                    return Err(Error::PatternKind("list"));
                };
                let Some(&val) = fields.get(offset + i) else {
                    self.drop_values(out)?;
                    return Err(Error::PatternKind("list"));
                };
                val
            };
            match self.dup(raw) {
                Ok(v) => out.push(v),
                Err(err) => {
                    self.drop_values(out)?;
                    return Err(err);
                }
            }
        }
        Ok(out)
    }

    /// Consumes `left` and `right` to evaluate `left ++ right`.
    ///
    /// Mutates `left` in place when reuse is enabled and `left` has an
    /// unaliased `$list` backing (including a unique zero-offset `OBJ_LIST_SLICE`
    /// whose backing is also unique), giving O(1) amortized appends while
    /// preserving immutable slice/prefix semantics whenever shared.
    pub fn list_concat_owned(&mut self, left: FlatVal, right: FlatVal) -> Result<FlatVal, Error> {
        if let Err(err) = self
            .admit_ordinary(left)
            .and_then(|()| self.admit_ordinary(right))
        {
            let _ = self.drop_values(vec![left, right]);
            return Err(err);
        }
        let left_view = match self.list_view(left) {
            Ok(view) => view,
            Err(Error::PatternKind(_)) => {
                self.drop_values(vec![left, right])?;
                return Err(Error::UnsupportedPrimitive("list concat receiver".into()));
            }
            Err(err) => {
                self.drop_values(vec![left, right])?;
                return Err(err);
            }
        };
        let right_view = match self.list_view(right) {
            Ok(view) => view,
            Err(Error::PatternKind(_)) => {
                self.drop_values(vec![left, right])?;
                return Err(Error::UnsupportedPrimitive("list concat receiver".into()));
            }
            Err(err) => {
                self.drop_values(vec![left, right])?;
                return Err(err);
            }
        };
        let (_, _, left_len) = left_view;
        let (right_id, right_off, right_len) = right_view;

        if left_len == 0 {
            self.drop_val(left)?;
            return Ok(right);
        }
        if right_len == 0 {
            self.drop_val(right)?;
            return Ok(left);
        }

        if let Some(target) = self.unique_list_append_target(left)? {
            return self
                .append_flat_list_in_place(left, right, target, right_id, right_off, right_len);
        }

        self.concat_flat_list_fresh(left, right, left_view, right_view)
    }

    fn append_flat_list_in_place(
        &mut self,
        left: FlatVal,
        right: FlatVal,
        target: FlatAppendTarget,
        right_id: FlatId,
        right_off: usize,
        right_len: usize,
    ) -> Result<FlatVal, Error> {
        let (target_ptr, old_len, prefix_slice) = match target {
            FlatAppendTarget::Flat(ptr) => (ptr, self.flat_list_slots_len(ptr)?, None),
            FlatAppendTarget::PrefixSlice {
                slice_ptr,
                backing_ptr,
                prefix_len,
            } => {
                let total_len = self.flat_list_slots_len(backing_ptr)?;
                (
                    backing_ptr,
                    prefix_len,
                    Some((slice_ptr, total_len.saturating_sub(prefix_len))),
                )
            }
        };
        let new_len = old_len
            .checked_add(right_len)
            .ok_or(Error::ConstructorFieldOverflow)?;
        let bw0 = self.word0(target_ptr);
        let bw1 = self.word1(target_ptr);
        let target_is_cold = (word0_flags(bw0) & OBJ_FLAG_COLD_PAYLOAD) != 0;
        let cap_words = word1_cap_words(bw1) as usize;

        let growth_bytes = if !target_is_cold
            && HEADER_WORDS + new_len <= cap_words
            && new_len < u16::MAX as usize
        {
            0
        } else if !target_is_cold {
            grown_words(old_len, new_len).map_or_else(
                || 24usize.saturating_add(new_len.saturating_mul(8)),
                |words| usize::from(words) * 8,
            )
        } else {
            let dead_tail = prefix_slice.map_or(0, |(_, tail)| tail);
            right_len.saturating_sub(dead_tail).saturating_mul(8)
        };
        if let Err(err) = self.reserve_growth_bytes(growth_bytes) {
            self.drop_values(vec![left, right])?;
            return Err(err);
        }

        let tail_vals = if let Some(r_ptr) = self.is_unique_flat_list(right)? {
            let vals = self.take_unique_flat_list_fields(r_ptr)?;
            self.drop_val(right)?;
            vals
        } else {
            let vals = match self.copy_flat_slice_values(right_id.word_idx, right_off, right_len) {
                Ok(v) => v,
                Err(err) => {
                    self.drop_values(vec![left, right])?;
                    return Err(err);
                }
            };
            self.drop_val(right)?;
            vals
        };

        let result_val = if let Some((slice_ptr, _)) = prefix_slice {
            match self.unwrap_flat_prefix_slice(left, slice_ptr, target_ptr, old_len) {
                Ok(v) => v,
                Err(err) => {
                    let _ = self.drop_values(tail_vals);
                    return Err(err);
                }
            }
        } else {
            left
        };

        self.extend_unique_flat_backing(target_ptr, old_len, tail_vals, result_val)
    }

    fn extend_unique_flat_backing(
        &mut self,
        mut target_ptr: u32,
        old_len: usize,
        tail_vals: Vec<FlatVal>,
        mut result_val: FlatVal,
    ) -> Result<FlatVal, Error> {
        let new_len = old_len + tail_vals.len();
        let w0 = self.word0(target_ptr);
        let w1 = self.word1(target_ptr);
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
            let mut words = word1_cap_words(w1);
            if HEADER_WORDS + new_len > usize::from(words)
                && let Some(larger) = grown_words(old_len, new_len)
            {
                target_ptr = self.move_to_larger_block(target_ptr, HEADER_WORDS + old_len, larger);
                let gen14 = self.stamp_gen(target_ptr);
                result_val = FlatVal::ptr(target_ptr, gen14);
                words = larger;
            }
            if HEADER_WORDS + new_len <= usize::from(words) {
                #[expect(clippy::cast_possible_truncation, reason = "less than `words`")]
                let len = new_len as u16;
                let base = target_ptr as usize + HEADER_WORDS + old_len;
                for (i, v) in tail_vals.into_iter().enumerate() {
                    self.words[base + i] = v.raw();
                }
                self.words[target_ptr as usize] =
                    pack_word0(OBJ_TAGGED, OBJ_FLAG_ORDINARY_TAG, len, word0_refcount(w0));
                self.words[target_ptr as usize + 1] = pack_word1(TAG_LIST.raw(), words, len);
                self.stats.reuses += 1;
                return Ok(result_val);
            }

            // No block has that many words: the items move to a Vec, which
            // grows geometrically too.
            let mut fields = Vec::new();
            if fields.try_reserve(new_len).is_err() {
                self.drop_values(tail_vals)?;
                self.drop_val(result_val)?;
                self.byte_limit_exceeded = true;
                return Err(Error::LimitExceeded(LimitKind::HeapMemory));
            }
            let base = target_ptr as usize + HEADER_WORDS;
            for i in 0..old_len {
                fields.push(FlatVal::from_raw(self.words[base + i]));
                self.words[base + i] = 0;
            }
            fields.extend(tail_vals);
            let cold_obj = ColdObject::LargeTagged {
                tag: TAG_LIST,
                ordinary_fields: fields.len(),
                fields,
            };
            let extra = cold_obj.byte_size();
            let cold_idx = self.push_cold(cold_obj);
            let rc = word0_refcount(w0);
            self.words[target_ptr as usize] = pack_word0(
                OBJ_TAGGED,
                OBJ_FLAG_ORDINARY_TAG | OBJ_FLAG_COLD_PAYLOAD,
                0,
                rc,
            );
            self.words[target_ptr as usize + 1] = pack_word1(cold_idx, word1_cap_words(w1), 0);
            self.add_live_bytes(extra);
            self.stats.reuses += 1;
            return Ok(result_val);
        }

        let cold_idx = word1_aux_id(w1);
        let added_bytes = tail_vals.len().saturating_mul(8);
        {
            let Some(ColdObject::LargeTagged { fields, .. }) = self.cold_get_mut(cold_idx) else {
                self.drop_values(tail_vals)?;
                self.drop_val(result_val)?;
                return Err(Error::PatternKind("list"));
            };
            if fields.try_reserve(tail_vals.len()).is_err() {
                self.drop_values(tail_vals)?;
                self.drop_val(result_val)?;
                self.byte_limit_exceeded = true;
                return Err(Error::LimitExceeded(LimitKind::HeapMemory));
            }
        }
        {
            let Some(ColdObject::LargeTagged {
                ordinary_fields,
                fields,
                ..
            }) = self.cold_get_mut(cold_idx)
            else {
                unreachable!("verified cold LargeTagged list");
            };
            fields.extend(tail_vals);
            *ordinary_fields = fields.len();
        }
        self.add_live_bytes(added_bytes);
        self.stats.reuses += 1;
        Ok(result_val)
    }

    /// Moves the first `len` words of the object at `ptr`, which has one owner,
    /// to a block of `words`, and frees its own.
    fn move_to_larger_block(&mut self, ptr: u32, len: usize, words: u16) -> u32 {
        let (from, cap) = (ptr as usize, word1_cap_words(self.word1(ptr)));
        let larger = self.alloc_block(words);
        self.words.copy_within(from..from + len, larger as usize);
        self.free_block(ptr, cap);
        self.add_live_bytes(usize::from(words - cap) * 8);
        larger
    }
}

/// The words of a block for a list that grows from `old_len` items to `new_len`,
/// with room for as many again; `None` when no block is that large. Native
/// regions read only lists in blocks.
fn grown_words(old_len: usize, new_len: usize) -> Option<u16> {
    let needed = HEADER_WORDS + new_len;
    u16::try_from(needed).ok()?;
    let roomy = needed + old_len;
    if roomy <= LARGE_BUCKETS[LARGE_BUCKETS.len() - 1] {
        return Some(FlatHeap::rounded_words(roomy));
    }
    // larger free blocks are taken again only at the same size
    Some(u16::try_from(roomy.next_power_of_two()).unwrap_or(u16::MAX))
}
