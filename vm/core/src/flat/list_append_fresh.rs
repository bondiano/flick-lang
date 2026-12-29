//! Prefix-slice unwrapping, fresh fallback, and tests for
//! [`super::list_append`].

use super::heap::{FlatHeap, FlatId};
use super::layout::{HEADER_WORDS, OBJ_LIST, block_size, item_words};
use super::val::FlatVal;
use crate::heap::Error;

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

        let (first, _) = self.item_place(backing_ptr, prefix_len);
        let (end, _) = self.item_place(backing_ptr, self.list_len(backing_ptr));
        let dead = &self.words[first..end];
        let dead = dead.iter().map(|&item| FlatVal::from_raw(item)).collect();
        self.set_list_len(backing_ptr, prefix_len);
        if let Err(err) = self.drop_values(dead) {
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
        let (left_id, _, left_len) = left_view;
        let total = left_len
            .checked_add(right_view.2)
            .ok_or(Error::ConstructorFieldOverflow)?;
        let (first, stride) = item_words(self.word0(left_id.word_idx));
        let words = block_size(first + total * stride);
        if let Err(err) = self.reserve_growth_bytes(words * 8) {
            self.drop_values(vec![left, right])?;
            return Err(err);
        }

        let out = match self.items_header(left_id.word_idx) {
            Some(header) => self.alloc_flat_list(header, total),
            None => self.alloc_inline_header(OBJ_LIST, 0, 0, 0, words, 0),
        };
        let ptr = self.check_ptr(out)?;
        let mut len = 0;
        for (list, view) in [(left, left_view), (right, right_view)] {
            match self.take_tail(list, view, ptr) {
                Ok(tail) => self.extend_unique_list(ptr, len, &tail, words, out),
                Err(err) => {
                    if len == 0 {
                        self.drop_val(right)?;
                    }
                    self.drop_val(out)?;
                    return Err(err);
                }
            };
            len += view.2;
        }
        if let Err(err) = self.check_byte_limit() {
            let _ = self.drop_val(out);
            return Err(err);
        }
        Ok(out)
    }
}

#[cfg(test)]
mod list_append_tests {
    use super::super::interners::TAG_LIST;
    use super::*;
    use crate::sandbox::LimitKind;

    fn int_list(heap: &mut FlatHeap, values: &[i32]) -> FlatVal {
        let vals: Vec<FlatVal> = values.iter().copied().map(FlatVal::from_int).collect();
        heap.construct_tagged(TAG_LIST, vals.len(), &vals)
    }

    fn collect_ints(heap: &FlatHeap, value: FlatVal) -> Vec<i32> {
        let (id, off, len) = heap.list_view(value).expect("list view");
        let items = (off..off + len).map(|i| heap.slot(id.word_idx, i));
        items.map(|item| item.as_int().expect("int")).collect()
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
    fn a_growing_list_stays_in_blocks() {
        let mut heap = FlatHeap::new();
        let mut acc = int_list(&mut heap, &[]);
        let step = 1000;
        for start in (0..200_000).step_by(1000) {
            let tail = int_list(&mut heap, &(start..start + step).collect::<Vec<_>>());
            acc = heap.list_concat_owned(acc, tail).expect("append");
        }
        assert_eq!(collect_ints(&heap, acc), (0..200_000).collect::<Vec<_>>());
        assert_eq!(heap.flat_stats.cold_objects_allocated, 0);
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
