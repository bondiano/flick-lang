//! Objects that native code makes in the heap.
//!
//! Between [`FlatHeap::begin_new_objects`] and either
//! [`FlatHeap::adopt_new_objects`] or [`FlatHeap::abandon_new_objects`], native
//! code builds objects in free blocks of the heap and past its last word. A
//! pointer to such an object carries [`NEW_OBJECT_GEN`], which no other pointer
//! has, so telling the two kinds apart reads no memory. New objects have exact
//! counts. Of the older ones native code changes only cells, as
//! [`super::native_cells`] describes: its caller holds the arguments, and with
//! them everything older that the code can reach.
//!
//! Undoing a call is therefore cheap: the heap forgets the words past its end,
//! links the free blocks that were taken again and restores the cells. Those are
//! the only traces.
//!
//! What native code needs to know lives in one block of the heap, laid out by
//! [`state`]. It has the header of a free block, but no list names it.

#![expect(
    clippy::cast_possible_truncation,
    reason = "addresses in the heap have 32 bits"
)]

use std::mem;
use std::ops::Range;

use super::cold::ColdObject;
use super::heap::{FREE_CLASSES, FlatHeap};
use super::layout::{
    HEADER_WORDS, OBJ_BIGINT, OBJ_CELL, OBJ_CLOSURE, OBJ_FREE, OBJ_STRING, OBJ_UTF16, block_class,
    object_slots, pack_word1, word0_kind, word0_refcount, word1_aux_id,
};
use super::native_cells::NO_CELL;
use super::val::FlatVal;
use crate::heap::Error;

/// Marks a pointer to an object of the running native call. The heap itself
/// gives out generations from 1 in debug builds, and only 0 in release builds.
pub const NEW_OBJECT_GEN: u16 = if cfg!(debug_assertions) { 0 } else { 1 };

/// The words of the largest block native code takes. Twice as many bytes do not
/// fit the 32 bits it has.
pub const MAX_NEW_WORDS: usize = 1 << 28;

/// The block that native code reads and writes, in words from its start. Native
/// addresses count bytes, and the lists count words, as in the heap.
pub mod state {
    use super::FREE_CLASSES;

    /// The address after the last new object at the end of the heap.
    pub const TAIL: usize = 2;
    /// The address no object at the end may pass.
    pub const LIMIT: usize = 3;
    /// The address of the next entry of the log.
    pub const LOG_NEXT: usize = 4;
    /// The address after the last entry of the log.
    pub const LOG_END: usize = 5;
    /// The bytes that new objects may still take from the heap.
    pub const LEFT: usize = 6;
    /// The address of the older cell that was written last.
    pub const WRITTEN: usize = 7;
    /// The fuel below which a loop goes back to the machine.
    pub const PAUSE: usize = 8;
    /// The fuel that the last import call used up.
    pub const WORK: usize = 9;
    /// The first free block of each size among the new objects.
    pub const OWN_FREE: usize = 10;
    /// The first free block of each size that the heap still offers.
    pub const HEAP_FREE: usize = OWN_FREE + FREE_CLASSES;
    /// The free blocks taken from the heap, a word each.
    pub const LOG: usize = HEAP_FREE + FREE_CLASSES;
    pub const LOG_ENTRIES: usize = 256;
    pub const WORDS: usize = LOG + LOG_ENTRIES;
}

/// Two values of a function that native code left: the number of the place and
/// the bits of both.
pub type Kept = (u32, [u64; 2]);

/// The words that are ready past the end of the heap when a call starts.
const HEADROOM: usize = 4096;

/// No object ends past this word, so the address after a block of up to
/// [`PLAIN_CAP`] words fits the 32 bits native code has.
const MAX_WORDS: usize = (1 << 29) - (1 << 16);

impl FlatVal {
    /// Whether this points to an object of the running native call.
    #[must_use]
    pub const fn is_new_object(self) -> bool {
        self.is_ptr() && self.ptr_debug_gen14() == NEW_OBJECT_GEN
    }
}

const fn address(word: usize) -> u64 {
    (word * 8) as u64
}

impl FlatHeap {
    /// Prepares for native code that makes objects and returns the address of
    /// the [`state`] block. `None` when the words are not pinned or full.
    pub fn begin_new_objects(&mut self) -> Option<u32> {
        if self.native.state == 0 {
            let at = self.words.len();
            self.words.commit(at + state::WORDS)?;
            self.words.resize(at + state::WORDS, 0);
            #[cfg(debug_assertions)]
            self.word_gens.resize(at + state::WORDS, 0);
            self.words[at + 1] = pack_word1(0, state::WORDS, 0);
            self.native.state = at;
        }
        let at = self.native.state;
        let len = self.words.len();
        self.native.start = len;
        let limit = self.room_for(len + HEADROOM)?;
        let log = address(at + state::LOG);
        let left =
            (self.byte_limit).map_or(usize::MAX, |bytes| bytes.saturating_sub(self.live_bytes));
        self.words[at + state::TAIL] = address(len);
        self.words[at + state::LIMIT] = address(limit);
        self.words[at + state::LOG_NEXT] = log;
        self.words[at + state::LOG_END] = log + address(state::LOG_ENTRIES);
        self.words[at + state::LEFT] = u32::try_from(left).unwrap_or(u32::MAX).into();
        self.words[at + state::WRITTEN] = NO_CELL;
        self.native.read = 0;
        let offered = &mut self.words[at + state::HEAP_FREE..][..FREE_CLASSES];
        for (offered, &free) in offered.iter_mut().zip(&self.free) {
            *offered = free.into();
        }
        u32::try_from(address(at)).ok()
    }

    /// Lets new objects take no more than `bytes` from the heap.
    pub fn limit_new_objects(&mut self, bytes: u32) {
        let left = &mut self.words[self.native.state + state::LEFT];
        *left = (*left).min(bytes.into());
    }

    /// Sets the fuel below which a loop that native code entered pauses.
    pub fn pause_loops_below(&mut self, fuel: i64) {
        self.words[self.native.state + state::PAUSE] = fuel.cast_unsigned();
    }

    /// Makes room for `cap` more words at the end. `false` when there is none.
    pub fn grow_new_objects(&mut self, cap: u32) -> bool {
        let at = self.native.state;
        let tail = self.words[at + state::TAIL] as usize / 8;
        let needed = tail + cap as usize;
        let made = tail - self.words.len();
        let Some(limit) = (self.room_for(needed + made)).or_else(|| self.room_for(needed)) else {
            return false;
        };
        self.words[at + state::LIMIT] = address(limit);
        needed <= limit
    }

    /// Commits the first `len` words and returns how many there are.
    fn room_for(&mut self, len: usize) -> Option<usize> {
        let committed = self.words.commit(len.min(MAX_WORDS))?;
        Some(committed.min(MAX_WORDS))
    }

    /// Empties the log and returns the address of its next entry.
    pub fn take_log(&mut self) -> u32 {
        let at = self.native.state;
        let next = self.words[at + state::LOG_NEXT] as usize / 8;
        let entries = &self.words[at + state::LOG..next];
        (self.native.taken).extend(entries.iter().map(|&entry| word1_aux_id(entry)));
        self.words[at + state::LOG_NEXT] = address(at + state::LOG);
        address(at + state::LOG) as u32
    }

    /// Keeps values of a function that native code leaves.
    pub fn keep_values(&mut self, values: Kept) {
        self.native.kept.push(values);
    }

    /// Takes what [`Self::keep_values`] kept, the innermost function first.
    pub fn take_kept_values(&mut self) -> Vec<Kept> {
        mem::take(&mut self.native.kept)
    }

    /// Frees the closure `value` and returns its slots, whose values the caller owns
    /// then. `None` unless it is a new object with the code `code`, which only one
    /// pointer may lead to.
    pub fn take_new_closure(&mut self, value: FlatVal, code: u32) -> Option<Vec<u64>> {
        let ptr = value.ptr_word_idx().filter(|_| value.is_new_object())? as usize;
        self.reach_new_objects();
        let (w0, w1) = (self.words[ptr], self.words[ptr + 1]);
        if word0_kind(w0) != OBJ_CLOSURE || word1_aux_id(w1) != code {
            return None;
        }
        debug_assert_eq!(word0_refcount(w0), 1);
        let taken = self.words[slots(ptr, w0, w1)].to_vec();
        // the size stays in the other word
        self.words[ptr] = 0;
        Some(taken)
    }

    /// Makes the new objects at the end a part of the words.
    fn reach_new_objects(&mut self) {
        let tail = self.words[self.native.state + state::TAIL] as usize / 8;
        if tail > self.words.len() {
            self.words.extend_committed(tail);
            #[cfg(debug_assertions)]
            self.word_gens.resize(tail, 0);
        }
    }

    /// Forgets every new object.
    pub fn abandon_new_objects(&mut self) {
        let next = self.native.state + state::HEAP_FREE;
        self.restore_cells();
        self.take_log();
        // the last block taken goes back first, which restores each list
        while let Some(ptr) = self.native.taken.pop() {
            let ptr = ptr as usize;
            let cap = self.block_words(ptr);
            let first = next + block_class(cap);
            self.words[ptr] = 0;
            self.words[ptr + 1] = pack_word1(word1_aux_id(self.words[first]), cap, 0);
            self.words[first] = ptr as u64;
        }
        debug_assert!(
            (self.words[next..].iter().zip(&self.free))
                .all(|(&offered, &free)| offered == u64::from(free))
        );
        self.forget_own_free();
        self.abandon_texts();
    }

    fn forget_own_free(&mut self) {
        let own = self.native.state + state::OWN_FREE;
        self.words[own..own + FREE_CLASSES].fill(0);
    }

    /// Makes the new objects ordinary ones, and `roots` pointers the caller owns.
    /// Another pointer to each new `Ref` goes to `refs`.
    ///
    /// # Errors
    ///
    /// When a root is no value of this heap.
    pub fn adopt_new_objects(
        &mut self,
        roots: &mut [FlatVal],
        refs: &mut Vec<FlatVal>,
    ) -> Result<(), Error> {
        let at = self.native.state;
        let written: Vec<_> = self.written_cells().collect();
        let start = self.native.start;
        self.take_log();
        self.adopt_texts();
        self.reach_new_objects();
        if self.words.len() > start || !self.native.taken.is_empty() {
            #[cfg(debug_assertions)]
            {
                let contents = (written.iter())
                    .map(|&cell| FlatVal::from_raw(self.words[cell + HEADER_WORDS]));
                let roots: Vec<_> = roots.iter().copied().chain(contents).collect();
                self.check_new_counts(start, &roots);
            }

            let mut end = start;
            self.each_new_block(start, |heap, ptr| {
                if !heap.adopt(ptr) {
                    return;
                }
                if word0_kind(heap.words[ptr]) == OBJ_CELL {
                    heap.stats.cells_allocated += 1;
                    heap.inc_rc(ptr as u32);
                    refs.push(heap.settled(FlatVal::ptr(ptr as u32, NEW_OBJECT_GEN)));
                }
                if ptr >= start {
                    end = ptr + heap.block_words(ptr);
                }
            });
            for (free, &offered) in (self.free.iter_mut()).zip(&self.words[at + state::HEAP_FREE..])
            {
                *free = word1_aux_id(offered);
            }
            self.forget_own_free();
            self.each_new_block(start, |heap, ptr| {
                if ptr < end && word0_kind(heap.words[ptr]) == OBJ_FREE {
                    heap.free_block(ptr as u32, heap.block_words(ptr));
                }
            });
            self.words.resize(end, 0);
            #[cfg(debug_assertions)]
            self.word_gens.truncate(end);
            self.native.taken.clear();
        }
        for root in roots {
            *root = self.owned(*root)?;
        }
        if written.is_empty() {
            return Ok(());
        }
        let before = self.keep_cells(&written);
        for cell in written {
            let contents = self.owned(FlatVal::from_raw(self.words[cell + HEADER_WORDS]))?;
            self.words[cell + HEADER_WORDS] = contents.raw();
        }
        // only now, as this can free a cell that was written
        self.drop_values(before)
    }

    /// A pointer the heap counts for `value`, which native code counted itself
    /// if it is a new object.
    fn owned(&mut self, value: FlatVal) -> Result<FlatVal, Error> {
        if value.is_new_object() {
            Ok(self.settled(value))
        } else {
            self.dup(value)
        }
    }

    /// Runs `visit` with each block native code took, live or free. Those at the
    /// end of the heap start at `start`.
    fn each_new_block(&mut self, start: usize, mut visit: impl FnMut(&mut Self, usize)) {
        for entry in 0..self.native.taken.len() {
            visit(self, self.native.taken[entry] as usize);
        }
        let mut ptr = start;
        while ptr < self.words.len() {
            visit(self, ptr);
            ptr += self.block_words(ptr);
        }
    }

    fn block_words(&self, ptr: usize) -> usize {
        Self::block_cap_words(self.words[ptr], self.words[ptr + 1])
    }

    /// Takes in the object at `ptr`; `false` when the block is free.
    fn adopt(&mut self, ptr: usize) -> bool {
        let w0 = self.words[ptr];
        if word0_kind(w0) == OBJ_FREE {
            return false;
        }
        for slot in slots(ptr, w0, self.words[ptr + 1]) {
            let child = FlatVal::from_raw(self.words[slot]);
            if child.is_new_object() {
                self.words[slot] = self.settled(child).raw();
            } else if let Some(older) = child.ptr_word_idx() {
                self.inc_rc(older);
            }
        }
        self.stats.allocations += 1;
        self.stats.live_objects += 1;
        self.stats.peak_live_objects = self.stats.peak_live_objects.max(self.stats.live_objects);
        let outside = if matches!(word0_kind(w0), OBJ_STRING | OBJ_UTF16 | OBJ_BIGINT) {
            self.flat_stats.string_allocations += usize::from(word0_kind(w0) == OBJ_STRING);
            (self.cold_get(word1_aux_id(self.words[ptr + 1]))).map_or(0, ColdObject::byte_size)
        } else {
            self.flat_stats.inline_objects_allocated += 1;
            0
        };
        self.add_live_bytes(self.block_words(ptr) * 8 + outside);
        true
    }

    /// The pointer the heap itself gives to the object `new` points to.
    fn settled(&mut self, new: FlatVal) -> FlatVal {
        let ptr = new.ptr_word_idx().expect("a pointer to a new object");
        #[cfg(debug_assertions)]
        if self.word_gens[ptr as usize] == 0 {
            self.stamp_gen(ptr);
        }
        self.ptr_val_at(ptr)
    }

    /// Checks that the count of each new object is that of the pointers to it.
    #[cfg(debug_assertions)]
    fn check_new_counts(&mut self, start: usize, roots: &[FlatVal]) {
        self.add_new_pointers(start, roots, u64::wrapping_sub);
        // what is left of a count belongs to no pointer
        self.each_new_block(start, |heap, ptr| {
            let w0 = heap.words[ptr];
            assert!(
                word0_kind(w0) == OBJ_FREE || word0_refcount(w0) == 0,
                "the count of the new object at {ptr} is off: {w0:#x}"
            );
        });
        self.add_new_pointers(start, roots, u64::wrapping_add);
    }

    /// Changes the count of each new object by the pointers to it.
    #[cfg(debug_assertions)]
    fn add_new_pointers(&mut self, start: usize, roots: &[FlatVal], add: fn(u64, u64) -> u64) {
        let count = |heap: &mut Self, value: FlatVal| {
            if value.is_new_object() {
                let ptr = value.ptr_word_idx().expect("a pointer to a new object") as usize;
                assert_ne!(word0_kind(heap.words[ptr]), OBJ_FREE, "freed: {ptr}");
                heap.words[ptr] = add(heap.words[ptr], 1 << 32);
            }
        };
        for &root in roots {
            count(self, root);
        }
        self.each_new_block(start, |heap, ptr| {
            let w0 = heap.words[ptr];
            if word0_kind(w0) != OBJ_FREE {
                slots(ptr, w0, heap.words[ptr + 1])
                    .for_each(|slot| count(heap, FlatVal::from_raw(heap.words[slot])));
            }
        });
    }
}

/// The words of the slots of the object at `ptr`, which starts with `w0` and
/// `w1`.
fn slots(ptr: usize, w0: u64, w1: u64) -> Range<usize> {
    let first = ptr + HEADER_WORDS;
    first..first + object_slots(w0, w1)
}

#[cfg(test)]
#[path = "native_objects_tests.rs"]
mod tests;
