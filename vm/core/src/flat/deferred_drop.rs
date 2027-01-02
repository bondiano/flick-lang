//! Releases objects without asking the host for memory. An object that lost its
//! last reference joins a list threaded through the object headers, and a drop
//! budget bounds how much of that list one operation works through.

use std::mem;

use super::cold::ColdObject;
use super::heap::FlatHeap;
use super::layout::{
    HEADER_WORDS, OBJ_CELL, OBJ_FLAG_SCRATCH_ARENA, inline_slots, is_list, object_slots, with_aux,
    word0_flags, word0_kind, word0_refcount, word0_with_refcount, word1_aux_id, word1_cap_words,
};
use super::val::FlatVal;
use crate::heap::{Data, Error};

/// Whether an object is a list whose items take a step each when it is dropped.
/// The size of the block tells, as the length goes down on the way.
pub(super) const fn is_long_list(w0: u64, w1: u64) -> bool {
    is_list(w0) && inline_slots(word1_cap_words(w1) - HEADER_WORDS).is_none()
}

/// The items such a list still has.
const fn waiting_items(w0: u64, w1: u64) -> usize {
    if is_long_list(w0, w1) {
        word1_aux_id(w1) as usize
    } else {
        0
    }
}

impl FlatHeap {
    /// Returns the per-drop work budget (`None` means unbounded eager freeing).
    #[must_use]
    pub const fn drop_budget(&self) -> Option<usize> {
        self.drop_budget
    }

    /// Sets the maximum number of deferred drop steps performed eagerly per
    /// `drop_val` / `drop_values` call. `None` restores unbounded eager drops.
    pub const fn set_drop_budget(&mut self, budget: Option<usize>) {
        self.drop_budget = budget;
    }

    /// Whether a drop left objects for [`Self::drain_drops`].
    #[must_use]
    pub const fn has_pending_drops(&self) -> bool {
        self.dead != 0
    }

    /// Counts the drop steps already known to wait: one for a dead object and
    /// one for each entry of a long one.
    #[must_use]
    pub fn pending_drop_count(&self) -> usize {
        let mut count = 0;
        let mut ptr = self.dead;
        while ptr != 0 {
            let (w0, w1) = (self.word0(ptr), self.word1(ptr));
            let entries = Self::cold_idx_of_header(w0, w1)
                .and_then(|idx| self.cold_get(idx))
                .and_then(ColdObject::entries);
            count += 1 + entries.map_or_else(|| waiting_items(w0, w1), Vec::len);
            ptr = word0_refcount(w0);
        }
        count
    }

    const fn should_defer_drops(&self) -> bool {
        self.drop_budget.is_some() && self.live_eager_finalizers == 0
    }

    pub(crate) fn is_eager_finalizer_cold(obj: &ColdObject) -> bool {
        matches!(
            obj,
            ColdObject::Leaf(leaf)
                if matches!(
                    &**leaf,
                    Data::Continuation { .. }
                        | Data::ForeignHandle { .. }
                        | Data::ForeignCycle { .. }
                )
        )
    }

    /// Takes one reference away. An object that had no other joins the dead,
    /// linked through its count, and the answer is `true`.
    #[inline]
    pub(crate) fn release_ref(&mut self, val: FlatVal) -> Result<bool, Error> {
        if !val.is_ptr() {
            return Ok(false);
        }
        let ptr = self.check_ptr(val)?;
        let w0 = self.words[ptr as usize];
        if (word0_flags(w0) & OBJ_FLAG_SCRATCH_ARENA) != 0 {
            self.scratch.stats.rc_ops_skipped += 1;
            return Ok(false);
        }
        self.stats.drops += 1;
        if self.dec_rc(ptr) > 1 {
            return Ok(false);
        }
        self.words[ptr as usize] = word0_with_refcount(w0, self.dead);
        self.dead = ptr;
        Ok(true)
    }

    /// Works through the dead: all of them, or a budget's worth.
    pub(crate) fn settle_drops(&mut self) -> Result<(), Error> {
        let budget = match self.drop_budget {
            Some(budget) if self.should_defer_drops() => budget,
            _ => usize::MAX,
        };
        self.drain_drops(budget).map(drop)
    }

    /// Takes the newest dead object apart and returns the steps spent, at least
    /// one and at most `budget`. The entries of a long object go first, one
    /// step each, and the object waits below any of them that dies.
    fn release_newest(&mut self, budget: usize) -> Result<usize, Error> {
        let ptr = self.dead;
        let w0 = self.words[ptr as usize];
        let w1 = self.words[ptr as usize + 1];
        let cold_idx = Self::cold_idx_of_header(w0, w1);
        if let Some(idx) = cold_idx {
            let steps = self.release_entries(ptr, idx, budget)?;
            if steps > 0 {
                return Ok(steps);
            }
        }
        let items = waiting_items(w0, w1);
        if items > 0 {
            return self.release_items(ptr, items, budget);
        }
        self.dead = word0_refcount(w0);
        for slot in 0..object_slots(w0, w1) {
            let child = self.words[ptr as usize + HEADER_WORDS + slot];
            self.release_ref(FlatVal::from_raw(child))?;
        }
        let cap_words = Self::block_cap_words(w0, w1);
        let mut bytes = cap_words * 8;
        if let Some(cold_obj) = cold_idx.and_then(|idx| self.take_cold(idx)) {
            bytes += cold_obj.byte_size();
            self.note_cold_drop(&cold_obj);
            let mut released = Ok(false);
            cold_obj.each_child(&mut |child| {
                if released.is_ok() {
                    released = self.release_ref(child);
                }
            });
            released?;
        }
        self.clear_layout_flag(ptr, w0);
        self.stats.frees += 1;
        self.stats.cells_freed += usize::from(word0_kind(w0) == OBJ_CELL);
        self.stats.live_objects -= 1;
        self.sub_live_bytes(bytes);
        self.free_block(ptr, cap_words);
        Ok(1)
    }

    /// Releases items of the dead list at `ptr` from its end, a step each.
    #[expect(clippy::cast_possible_truncation, reason = "less than the length")]
    fn release_items(&mut self, ptr: u32, len: usize, budget: usize) -> Result<usize, Error> {
        let mut left = len;
        while left > 0 && len - left < budget && self.dead == ptr {
            left -= 1;
            let (first, words) = self.item_place(ptr, left);
            self.words[ptr as usize + 1] = with_aux(self.word1(ptr), left as u32);
            for at in first..first + words {
                self.release_ref(FlatVal::from_raw(self.words[at]))?;
            }
        }
        Ok(len - left)
    }

    fn release_entries(&mut self, ptr: u32, idx: u32, budget: usize) -> Result<usize, Error> {
        let Some(obj) = self.cold_get_mut(idx) else {
            return Ok(0);
        };
        let before = obj.byte_size();
        let Some(mut entries) = obj.entries_mut().map(mem::take) else {
            return Ok(0);
        };
        let mut steps = 0;
        while steps < budget
            && self.dead == ptr
            && let Some(entry) = entries.pop()
        {
            steps += 1;
            self.release_ref(entry)?;
        }
        if let Some(obj) = self.cold_get_mut(idx) {
            if let Some(slot) = obj.entries_mut() {
                *slot = entries;
            }
            let after = obj.byte_size();
            self.sub_live_bytes(before - after);
        }
        Ok(steps)
    }

    /// Spends up to `budget` steps on the dead, the newest first, and returns
    /// the steps spent.
    pub fn drain_drops(&mut self, budget: usize) -> Result<usize, Error> {
        let mut spent = 0;
        while spent < budget && self.dead != 0 {
            spent += self.release_newest(budget - spent)?;
        }
        Ok(spent)
    }

    /// Releases every object that is still waiting.
    pub fn drain_all_drops(&mut self) -> Result<usize, Error> {
        self.drain_drops(usize::MAX)
    }

    /// Drains deferred drops until `self.live_bytes <= cap` or the queue is empty.
    pub(crate) fn drain_drops_until_under_limit(&mut self) {
        let Some(cap) = self.byte_limit else {
            return;
        };
        while self.dead != 0 && self.live_bytes > cap {
            if self.drain_drops(64).unwrap_or(0) == 0 {
                break;
            }
        }
    }

    pub fn set_byte_limit(&mut self, limit: Option<usize>) {
        self.byte_limit = limit;
        if let Some(cap) = limit
            && self.live_bytes > cap
        {
            self.drain_drops_until_under_limit();
            if self.live_bytes > cap {
                self.byte_limit_exceeded = true;
            }
        }
    }

    fn note_cold_drop(&mut self, obj: &ColdObject) {
        if Self::is_eager_finalizer_cold(obj) {
            self.live_eager_finalizers = self.live_eager_finalizers.saturating_sub(1);
        }
        if let ColdObject::Leaf(leaf) = obj
            && let Data::Continuation { execution, id } = &**leaf
        {
            self.dropped_continuations.push((*execution, *id));
        }
    }

    #[must_use]
    pub const fn take_byte_limit_exceeded(&mut self) -> bool {
        let exceeded = self.byte_limit_exceeded;
        self.byte_limit_exceeded = false;
        exceeded
    }

    #[must_use]
    pub fn byte_limit_hit(&self) -> bool {
        self.byte_limit_exceeded || self.byte_limit.is_some_and(|cap| self.live_bytes > cap)
    }

    pub fn add_live_bytes(&mut self, bytes: usize) {
        self.live_bytes = self.live_bytes.saturating_add(bytes);
        if let Some(cap) = self.byte_limit
            && self.live_bytes > cap
        {
            self.drain_drops_until_under_limit();
            if self.live_bytes > cap {
                self.byte_limit_exceeded = true;
            }
        }
        self.peak_live_bytes = self.peak_live_bytes.max(self.live_bytes);
    }

    pub fn sub_live_bytes(&mut self, bytes: usize) {
        self.live_bytes = self.live_bytes.saturating_sub(bytes);
    }
}
