//! Prefix-slice unwrapping, fresh fallback, and tests for
//! [`super::list_append`].

use super::cold::ColdObject;
use super::heap::{FlatHeap, FlatId};
use super::interners::TAG_LIST;
use super::layout::{
    HEADER_WORDS, OBJ_FLAG_COLD_PAYLOAD, OBJ_FLAG_ORDINARY_TAG, OBJ_TAGGED, inline_slots,
    pack_word0, pack_word1, word0_flags, word0_refcount, word0_slot_count, word1_aux_id,
    word1_cap_words,
};
use super::val::FlatVal;
use crate::heap::Error;
use crate::sandbox::LimitKind;

impl FlatHeap {
    pub(super) fn unwrap_flat_prefix_slice(
        &mut self,
        left: FlatVal,
        slice_ptr: u32,
        backing_ptr: u32,
        prefix_len: usize,
    ) -> Result<FlatVal, Error> {
        let backing_val = FlatVal::from_raw(self.words[slice_ptr as usize + HEADER_WORDS]);
        self.words[slice_ptr as usize + HEADER_WORDS] = FlatVal::UNIT.raw();
        self.words[slice_ptr as usize + HEADER_WORDS + 1] = 0;
        self.drop_val(left)?;

        let w0 = self.word0(backing_ptr);
        let w1 = self.word1(backing_ptr);
        let dead_tail = if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
            let sc = word0_slot_count(w0) as usize;
            let mut dead = Vec::with_capacity(sc.saturating_sub(prefix_len));
            let base = backing_ptr as usize + HEADER_WORDS;
            for i in prefix_len..sc {
                dead.push(FlatVal::from_raw(self.words[base + i]));
                self.words[base + i] = 0;
            }
            #[expect(
                clippy::cast_possible_truncation,
                reason = "prefix_len <= sc < u16::MAX"
            )]
            {
                self.words[backing_ptr as usize] = pack_word0(
                    OBJ_TAGGED,
                    OBJ_FLAG_ORDINARY_TAG,
                    prefix_len as u16,
                    word0_refcount(w0),
                );
                self.words[backing_ptr as usize + 1] =
                    pack_word1(TAG_LIST.raw(), word1_cap_words(w1), prefix_len as u16);
            }
            dead
        } else {
            let cold_idx = word1_aux_id(w1);
            let dead = {
                let Some(ColdObject::LargeTagged {
                    ordinary_fields,
                    fields,
                    ..
                }) = self.cold_get_mut(cold_idx)
                else {
                    let _ = self.drop_val(backing_val);
                    return Err(Error::PatternKind("list"));
                };
                let dead: Vec<FlatVal> = fields.drain(prefix_len..).collect();
                *ordinary_fields = fields.len();
                dead
            };
            self.sub_live_bytes(dead.len().saturating_mul(8));
            dead
        };
        if let Err(err) = self.drop_values(dead_tail) {
            let _ = self.drop_val(backing_val);
            return Err(err);
        }
        Ok(backing_val)
    }

    pub(super) fn concat_flat_list_fresh(
        &mut self,
        left: FlatVal,
        right: FlatVal,
        left_view: (FlatId, usize, usize),
        right_view: (FlatId, usize, usize),
    ) -> Result<FlatVal, Error> {
        let (left_id, left_off, left_len) = left_view;
        let (right_id, right_off, right_len) = right_view;
        let total_len = left_len
            .checked_add(right_len)
            .ok_or(Error::ConstructorFieldOverflow)?;
        let alloc_bytes = if inline_slots(total_len).is_some() {
            (Self::rounded_words(HEADER_WORDS + total_len) as usize).saturating_mul(8)
        } else {
            (HEADER_WORDS * 8)
                .saturating_add(24)
                .saturating_add(total_len.saturating_mul(8))
        };
        if let Err(err) = self.reserve_growth_bytes(alloc_bytes) {
            self.drop_values(vec![left, right])?;
            return Err(err);
        }

        let mut fields = Vec::new();
        if fields.try_reserve(total_len).is_err() {
            self.drop_values(vec![left, right])?;
            self.byte_limit_exceeded = true;
            return Err(Error::LimitExceeded(LimitKind::HeapMemory));
        }

        let left_copy = match self.copy_flat_slice_values(left_id.word_idx, left_off, left_len) {
            Ok(vals) => vals,
            Err(err) => {
                self.drop_values(vec![left, right])?;
                return Err(err);
            }
        };
        fields.extend(left_copy);
        self.drop_val(left)?;

        let right_copy = if let Some(r_ptr) = self.is_unique_flat_list(right)? {
            let vals = self.take_unique_flat_list_fields(r_ptr)?;
            self.drop_val(right)?;
            vals
        } else {
            let vals = match self.copy_flat_slice_values(right_id.word_idx, right_off, right_len) {
                Ok(v) => v,
                Err(err) => {
                    self.drop_values(fields)?;
                    self.drop_val(right)?;
                    return Err(err);
                }
            };
            self.drop_val(right)?;
            vals
        };
        fields.extend(right_copy);
        let out = self.construct_tagged(TAG_LIST, fields.len(), &fields);
        if let Err(err) = self.check_byte_limit() {
            let _ = self.drop_val(out);
            return Err(err);
        }
        Ok(out)
    }
}

#[cfg(test)]
mod list_append_tests {
    use super::*;

    fn int_list(heap: &mut FlatHeap, values: &[i32]) -> FlatVal {
        let vals: Vec<FlatVal> = values.iter().copied().map(FlatVal::from_int).collect();
        heap.construct_tagged(TAG_LIST, vals.len(), &vals)
    }

    fn collect_ints(heap: &FlatHeap, value: FlatVal) -> Vec<i32> {
        let (id, off, len) = heap.list_view(value).expect("list view");
        let w0 = heap.word0(id.word_idx);
        let mut out = Vec::with_capacity(len);
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
            for i in 0..len {
                out.push(heap.slot(id.word_idx, off + i).as_int().expect("int"));
            }
        } else if let Some(ColdObject::LargeTagged { fields, .. }) =
            heap.cold_get(word1_aux_id(heap.word1(id.word_idx)))
        {
            for v in &fields[off..off + len] {
                out.push(v.as_int().expect("int"));
            }
        } else {
            unreachable!("expected flat list");
        }
        out
    }

    #[test]
    fn list_concat_owned_reuses_unique_list_and_tracks_live_bytes() {
        let mut heap = FlatHeap::new();
        let mut acc = int_list(&mut heap, &[]);
        let mut moves = 0;
        for i in 0..200 {
            let tail = int_list(&mut heap, &[i]);
            let prev_ptr = acc.ptr_word_idx();
            acc = heap.list_concat_owned(acc, tail).expect("append");
            moves += usize::from(acc.ptr_word_idx() != prev_ptr);
        }
        assert!(moves < 10, "the list moved {moves} times");
        assert_eq!(collect_ints(&heap, acc), (0..200).collect::<Vec<_>>());
        assert_eq!(heap.stats.reuses, 199);
        heap.drop_val(acc).expect("drop");
        heap.finish().expect("no leaks");
    }

    #[test]
    fn a_growing_list_stays_in_a_block_while_one_is_large_enough() {
        let mut heap = FlatHeap::new();
        let mut acc = int_list(&mut heap, &[]);
        let step = 1000;
        for start in (0..70_000).step_by(1000) {
            let tail = int_list(&mut heap, &(start..start + step).collect::<Vec<_>>());
            acc = heap.list_concat_owned(acc, tail).expect("append");
            let is_cold = word0_flags(heap.word0(acc.ptr_word_idx().expect("a list")))
                & OBJ_FLAG_COLD_PAYLOAD
                != 0;
            assert_eq!(is_cold, start + step > 65_000, "{start}");
        }
        assert_eq!(collect_ints(&heap, acc), (0..70_000).collect::<Vec<_>>());
        heap.drop_val(acc).expect("drop");
        assert_eq!(heap.live_bytes(), 0);
        heap.finish().expect("no leaks");
    }

    #[test]
    fn list_concat_owned_preserves_shared_list_and_slice_semantics() {
        let mut heap = FlatHeap::new();
        let base = int_list(&mut heap, &[1, 2, 3, 4]);
        let shared = heap.dup(base).expect("dup");
        let tail = int_list(&mut heap, &[5]);
        let extended = heap.list_concat_owned(shared, tail).expect("concat");
        assert_ne!(extended.ptr_word_idx(), base.ptr_word_idx());
        assert_eq!(collect_ints(&heap, base), vec![1, 2, 3, 4]);
        assert_eq!(collect_ints(&heap, extended), vec![1, 2, 3, 4, 5]);

        // Zero-offset slice with shared backing also preserves backing.
        let backing_dup = heap.dup(base).expect("dup");
        let shared_slice = heap.alloc_list_slice(backing_dup, 0, 2);
        let single = int_list(&mut heap, &[9]);
        let res = heap
            .list_concat_owned(shared_slice, single)
            .expect("concat slice");
        assert_eq!(collect_ints(&heap, base), vec![1, 2, 3, 4]);
        assert_eq!(collect_ints(&heap, res), vec![1, 2, 9]);

        // Unique zero-offset slice unwraps and reuses backing in place.
        let obj1 = heap.alloc_string("a".into());
        let obj2 = heap.alloc_string("b".into());
        let unique_backing = heap.construct_tagged(TAG_LIST, 2, &[obj1, obj2]);
        let backing_ptr = unique_backing.ptr_word_idx();
        let unique_prefix = heap.alloc_list_slice(unique_backing, 0, 1);
        let obj3 = heap.alloc_string("c".into());
        let obj3_list = heap.construct_tagged(TAG_LIST, 1, &[obj3]);
        let reused = heap
            .list_concat_owned(unique_prefix, obj3_list)
            .expect("reuse prefix");
        assert_eq!(reused.ptr_word_idx(), backing_ptr);
        let obj4 = heap.alloc_string("d".into());
        let obj4_list = heap.construct_tagged(TAG_LIST, 1, &[obj4]);
        let res2 = heap.list_concat_owned(reused, obj4_list).expect("append");

        heap.drop_values(vec![base, extended, res, res2])
            .expect("drop");
        heap.finish().expect("no leaks");
    }

    #[test]
    fn list_concat_owned_respects_byte_limit_without_leaking() {
        let mut heap = FlatHeap::new();
        let base = int_list(&mut heap, &[1, 2, 3]);
        let tail = int_list(&mut heap, &[4, 5, 6]);
        let limit = heap.live_bytes() + 8;
        heap.set_byte_limit(Some(limit));
        let err = heap
            .list_concat_owned(base, tail)
            .expect_err("limit exceeded");
        assert_eq!(err, Error::LimitExceeded(LimitKind::HeapMemory));
        assert!(heap.byte_limit_hit());
        heap.finish().expect("operands dropped without leaking");
    }
}
