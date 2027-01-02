//! O(1) amortized in-place `$list` concatenation for unaliased [`FlatHeap`]
//! backings and unique zero-offset `OBJ_LIST_SLICE` prefixes.

use std::ops::Range;

use super::heap::{FlatHeap, FlatId};
use super::layout::{
    HEADER_WORDS, OBJ_LIST_SLICE, block_class, block_size, is_list, item_words, pack_word1,
    with_aux, word0_kind, word0_refcount, word1_aux_id, word1_cap_words,
};
use super::val::FlatVal;
use crate::heap::Error;
use crate::sandbox::LimitKind;

#[derive(Clone, Copy)]
enum FlatAppendTarget {
    Whole(u32),
    PrefixSlice {
        slice_ptr: u32,
        backing_ptr: u32,
        prefix_len: usize,
    },
}

/// Items on their way to the end of a list: objects or, side by side, the words
/// they have in a list of that layout.
pub(super) struct Tail {
    values: Vec<FlatVal>,
    len: usize,
    are_words: bool,
}

impl FlatHeap {
    fn has_room_for(&self, bytes: usize) -> bool {
        (self.byte_limit).is_none_or(|cap| self.live_bytes.saturating_add(bytes) <= cap)
    }

    /// Whether there is a free block of `words`, or the memory and the addresses
    /// for a new one.
    fn can_take_block(&mut self, words: usize) -> bool {
        if self.free.get(block_class(words)).is_some_and(|&it| it != 0) {
            return true;
        }
        let end = self.words.len().checked_add(words);
        end.is_some_and(|end| u32::try_from(end).is_ok()) && self.words.try_reserve(words)
    }

    pub(super) fn reserve_growth_bytes(&mut self, extra_bytes: usize) -> Result<(), Error> {
        if !self.has_room_for(extra_bytes) || !self.can_take_block(extra_bytes.div_ceil(8)) {
            self.byte_limit_exceeded = true;
            return Err(Error::LimitExceeded(LimitKind::HeapMemory));
        }
        Ok(())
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
            _ if is_list(w0) => Ok(Some(FlatAppendTarget::Whole(ptr))),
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
                let is_unique = word0_refcount(bw0) == 1 && is_list(bw0);
                Ok(is_unique.then_some(FlatAppendTarget::PrefixSlice {
                    slice_ptr: ptr,
                    backing_ptr,
                    prefix_len: len,
                }))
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
        Ok((word0_refcount(w0) == 1 && is_list(w0)).then_some(ptr))
    }

    /// Whether the items of `list` can change, as nothing else has it.
    pub fn is_own_list(&self, list: FlatVal) -> Result<bool, Error> {
        Ok(self.reuse_enabled && self.is_unique_flat_list(list)?.is_some())
    }

    /// Takes the words of all items out of the list at `ptr`, which has one
    /// owner.
    fn take_item_words(&mut self, ptr: u32) -> Vec<FlatVal> {
        let (first, stride) = self.item_place(ptr, 0);
        let words = &self.words[first..first + self.list_len(ptr) * stride];
        let words = words.iter().map(|&word| FlatVal::from_raw(word)).collect();
        self.set_list_len(ptr, 0);
        words
    }

    pub(super) fn list_len(&self, ptr: u32) -> usize {
        word1_aux_id(self.word1(ptr)) as usize
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "no longer than the words of the heap"
    )]
    pub(super) fn set_list_len(&mut self, ptr: u32, len: usize) {
        self.words[ptr as usize + 1] = with_aux(self.word1(ptr), len as u32);
    }

    /// The words of `len` items from `offset` on, counted for one more owner.
    pub(super) fn copy_item_words(
        &mut self,
        src_ptr: u32,
        offset: usize,
        len: usize,
    ) -> Result<Vec<FlatVal>, Error> {
        let (first, stride) = self.item_place(src_ptr, offset);
        let count = len * stride;
        let mut out = Vec::new();
        if out.try_reserve(count).is_err() {
            self.byte_limit_exceeded = true;
            return Err(Error::LimitExceeded(LimitKind::HeapMemory));
        }
        if offset + len > self.list_len(src_ptr) {
            return Err(Error::PatternKind("list"));
        }
        for at in first..first + count {
            match self.dup(FlatVal::from_raw(self.words[at])) {
                Ok(v) => out.push(v),
                Err(err) => {
                    self.drop_values(out)?;
                    return Err(err);
                }
            }
        }
        Ok(out)
    }

    /// Lets the `items` of the list at `right` go to the end of the one at
    /// `left`: both get the same layout, unless only `left` is flat and could
    /// take those items apart.
    fn align_layouts(&mut self, left: u32, right: u32, mut items: Range<usize>) {
        let header = self.items_header(left);
        let other = self.items_header(right);
        let fits = header == other
            || other.is_none()
                && header
                    .is_some_and(|header| items.all(|at| self.fits(header, self.slot(right, at))));
        if !fits {
            self.box_items(left);
            self.box_items(right);
        }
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
        let (left_id, _, left_len) = left_view;
        let (right_id, right_off, right_len) = right_view;

        if left_len == 0 {
            self.drop_val(left)?;
            return Ok(right);
        }
        if right_len == 0 {
            self.drop_val(right)?;
            return Ok(left);
        }
        let right_items = right_off..right_off + right_len;
        self.align_layouts(left_id.word_idx, right_id.word_idx, right_items);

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
        let (target_ptr, old_len, slice) = match target {
            FlatAppendTarget::Whole(ptr) => (ptr, self.list_len(ptr), None),
            FlatAppendTarget::PrefixSlice {
                slice_ptr,
                backing_ptr,
                prefix_len,
            } => (backing_ptr, prefix_len, Some(slice_ptr)),
        };
        let new_len = old_len
            .checked_add(right_len)
            .ok_or(Error::ConstructorFieldOverflow)?;
        let (first, stride) = item_words(self.word0(target_ptr));
        let needed = first + new_len * stride;
        let mut words = word1_cap_words(self.word1(target_ptr));
        if needed > words {
            // room for as many items again, unless only less fits
            words = block_size(needed + old_len * stride);
            if !self.has_room_for(words * 8) {
                words = block_size(needed);
            }
            if let Err(err) = self.reserve_growth_bytes(words * 8) {
                self.drop_values(vec![left, right])?;
                return Err(err);
            }
        }

        let tail = match self.take_tail(right, (right_id, right_off, right_len), target_ptr) {
            Ok(tail) => tail,
            Err(err) => {
                self.drop_val(left)?;
                return Err(err);
            }
        };

        let result_val = if let Some(slice_ptr) = slice {
            match self.unwrap_flat_prefix_slice(left, slice_ptr, target_ptr, old_len) {
                Ok(v) => v,
                Err(err) => {
                    let _ = self.drop_values(tail.values);
                    return Err(err);
                }
            }
        } else {
            left
        };

        self.stats.reuses += 1;
        Ok(self.extend_unique_list(target_ptr, old_len, &tail, words, result_val))
    }

    /// The items that `view` shows of `list`, which this takes, for the end of
    /// the list at `target`.
    pub(super) fn take_tail(
        &mut self,
        list: FlatVal,
        (backing, offset, len): (FlatId, usize, usize),
        target: u32,
    ) -> Result<Tail, Error> {
        let are_words = self.items_header(backing.word_idx) == self.items_header(target);
        let values = if let Some(ptr) = self.is_unique_flat_list(list)? {
            Ok(self.take_item_words(ptr))
        } else {
            self.copy_item_words(backing.word_idx, offset, len)
        };
        let dropped = self.drop_val(list);
        let values = values?;
        dropped?;
        Ok(Tail {
            values,
            len,
            are_words,
        })
    }

    /// Adds `tail` to the `old_len` items of `list`, which is at `ptr` and has
    /// one owner, in a block of at least `words`.
    pub(super) fn extend_unique_list(
        &mut self,
        mut ptr: u32,
        old_len: usize,
        tail: &Tail,
        words: usize,
        mut list: FlatVal,
    ) -> FlatVal {
        let (first, stride) = item_words(self.word0(ptr));
        let old_words = first + old_len * stride;
        if words > word1_cap_words(self.word1(ptr)) {
            ptr = self.move_to_larger_block(ptr, old_words, words);
            let gen14 = self.stamp_gen(ptr);
            list = FlatVal::ptr(ptr, gen14);
        }
        let first = ptr as usize + old_words;
        if tail.are_words {
            let to = &mut self.words[first..first + tail.values.len()];
            for (word, value) in to.iter_mut().zip(&tail.values) {
                *word = value.raw();
            }
        } else {
            for (at, &item) in tail.values.iter().enumerate() {
                self.take_apart(item, first + at * stride);
            }
        }
        self.set_list_len(ptr, old_len + tail.len);
        list
    }

    /// Moves the list at `ptr`, which has one owner, with its first `used` words
    /// to a block of `words`, and frees its own.
    pub(super) fn move_to_larger_block(&mut self, ptr: u32, used: usize, words: usize) -> u32 {
        let (from, cap) = (ptr as usize, word1_cap_words(self.word1(ptr)));
        let larger = self.alloc_block(words);
        self.words.copy_within(from..from + used, larger as usize);
        self.words[larger as usize + 1] = pack_word1(0, words, 0);
        self.free_block(ptr, cap);
        self.add_live_bytes((words - cap) * 8);
        larger
    }
}
