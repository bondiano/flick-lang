//! Objects that native code makes in the heap.
//!
//! Between [`FlatHeap::begin_new_objects`] and either
//! [`FlatHeap::adopt_new_objects`] or [`FlatHeap::abandon_new_objects`], native
//! code builds objects in free blocks of the heap and past its last word. A
//! pointer to such an object carries [`NEW_OBJECT_GEN`], which no other pointer
//! has, so telling the two kinds apart reads no memory. New objects have exact
//! counts. Native code changes no older object: its caller holds the arguments,
//! and with them everything older that the code can reach.
//!
//! Undoing a call is therefore cheap: the heap forgets the words past its end
//! and links the free blocks that were taken again. Those are the only traces.
//!
//! What native code needs to know lives in one block of the heap, laid out by
//! [`state`]. It has the header of a free block, but no list names it.

use std::ops::Range;

use super::heap::FlatHeap;
#[cfg(debug_assertions)]
use super::layout::word0_refcount;
use super::layout::{
    HEADER_WORDS, OBJ_FREE, pack_word1, word0_kind, word0_slot_count, word1_aux_id, word1_cap_words,
};
use super::val::FlatVal;
use crate::heap::Error;

/// Marks a pointer to an object of the running native call. The heap itself
/// gives out generations from 1 in debug builds, and only 0 in release builds.
pub const NEW_OBJECT_GEN: u16 = if cfg!(debug_assertions) { 0 } else { 1 };

/// The free lists native code uses: blocks of 2 to 16 words, a list per size.
pub const NATIVE_FREE_CLASSES: usize = 15;

/// The block that native code reads and writes, in words from its start. Native
/// addresses count bytes, and the lists count words, as in the heap.
pub mod state {
    use super::NATIVE_FREE_CLASSES;

    /// The address after the last new object at the end of the heap.
    pub const TAIL: usize = 2;
    /// The address no object at the end may pass.
    pub const LIMIT: usize = 3;
    /// The address of the next entry of the log.
    pub const LOG_NEXT: usize = 4;
    /// The address after the last entry of the log.
    pub const LOG_END: usize = 5;
    /// The first free block of each size among the new objects.
    pub const OWN_FREE: usize = 6;
    /// The first free block of each size that the heap still offers.
    pub const HEAP_FREE: usize = OWN_FREE + NATIVE_FREE_CLASSES;
    /// The free blocks taken from the heap, a word each. When the log is full,
    /// new objects go to the end of the heap.
    pub const LOG: usize = HEAP_FREE + NATIVE_FREE_CLASSES;
    pub const LOG_ENTRIES: usize = 2048;
    pub const WORDS: usize = LOG + LOG_ENTRIES;
}

/// The words that are ready past the end of the heap when a call starts.
const HEADROOM: usize = 4096;

/// No object ends past this word, so the address after any block, the largest
/// included, fits the 32 bits native code has.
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
            let cap = u16::try_from(state::WORDS).expect("a block of the heap");
            self.words[at + 1] = pack_word1(0, cap, 0);
            self.native.state = at;
        }
        let at = self.native.state;
        let len = self.words.len();
        let limit = self.room_for(len + HEADROOM)?;
        let log = address(at + state::LOG);
        // under a limit on bytes every new word counts, so none hides in a block
        let entries = if self.byte_limit.is_some() {
            0
        } else {
            state::LOG_ENTRIES
        };
        self.words[at + state::TAIL] = address(len);
        self.words[at + state::LIMIT] = address(limit);
        self.words[at + state::LOG_NEXT] = log;
        self.words[at + state::LOG_END] = log + address(entries);
        for class in 0..NATIVE_FREE_CLASSES {
            self.words[at + state::HEAP_FREE + class] = u64::from(self.free[class]);
        }
        u32::try_from(address(at)).ok()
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

    /// Commits the first `len` words and returns how many new objects may use.
    fn room_for(&mut self, len: usize) -> Option<usize> {
        let mut limit = self.words.commit(len.min(MAX_WORDS))?.min(MAX_WORDS);
        if let Some(bytes) = self.byte_limit {
            let left = bytes.saturating_sub(self.live_bytes) / 8;
            limit = limit.min(self.words.len() + left);
        }
        Some(limit)
    }

    fn taken_blocks(&self) -> usize {
        let at = self.native.state;
        (self.words[at + state::LOG_NEXT] - address(at + state::LOG)) as usize / 8
    }

    fn taken_block(&self, entry: usize) -> usize {
        word1_aux_id(self.words[self.native.state + state::LOG + entry]) as usize
    }

    /// Forgets every new object.
    pub fn abandon_new_objects(&mut self) {
        let next = self.native.state + state::HEAP_FREE;
        // the last block taken goes back first, which restores each list
        for entry in (0..self.taken_blocks()).rev() {
            let ptr = self.taken_block(entry);
            let cap = word1_cap_words(self.words[ptr + 1]);
            let first = next + cap as usize - HEADER_WORDS;
            self.words[ptr] = 0;
            self.words[ptr + 1] = pack_word1(word1_aux_id(self.words[first]), cap, 0);
            self.words[first] = ptr as u64;
        }
        debug_assert!(
            (self.free.iter().zip(&self.words[next..]))
                .take(NATIVE_FREE_CLASSES)
                .all(|(&free, &restored)| u64::from(free) == restored)
        );
        self.forget_own_free();
    }

    fn forget_own_free(&mut self) {
        let own = self.native.state + state::OWN_FREE;
        self.words[own..own + NATIVE_FREE_CLASSES].fill(0);
    }

    /// Makes the new objects ordinary ones, and `roots` pointers the caller owns.
    ///
    /// # Errors
    ///
    /// When a root is no value of this heap.
    pub fn adopt_new_objects(&mut self, roots: &mut [FlatVal]) -> Result<(), Error> {
        let at = self.native.state;
        let start = self.words.len();
        let tail = self.words[at + state::TAIL] as usize / 8;
        if tail > start || self.taken_blocks() > 0 {
            self.words.extend_committed(tail);
            #[cfg(debug_assertions)]
            self.word_gens.resize(tail, 0);
            #[cfg(debug_assertions)]
            self.check_new_counts(start, roots);

            let mut end = start;
            self.each_new_block(start, |heap, ptr| {
                if heap.adopt(ptr) && ptr >= start {
                    end = ptr + word1_cap_words(heap.words[ptr + 1]) as usize;
                }
            });
            for class in 0..NATIVE_FREE_CLASSES {
                self.free[class] = word1_aux_id(self.words[at + state::HEAP_FREE + class]);
            }
            self.forget_own_free();
            self.each_new_block(start, |heap, ptr| {
                if ptr < end && word0_kind(heap.words[ptr]) == OBJ_FREE {
                    heap.free_block(ptr as u32, word1_cap_words(heap.words[ptr + 1]));
                }
            });
            self.words.resize(end, 0);
            #[cfg(debug_assertions)]
            self.word_gens.truncate(end);
        }
        for root in roots {
            *root = if root.is_new_object() {
                self.settled(*root)
            } else {
                self.dup(*root)?
            };
        }
        Ok(())
    }

    /// Runs `visit` with each block native code took, live or free. Those at the
    /// end of the heap start at `start`.
    fn each_new_block(&mut self, start: usize, mut visit: impl FnMut(&mut Self, usize)) {
        for entry in 0..self.taken_blocks() {
            let ptr = self.taken_block(entry);
            visit(self, ptr);
        }
        let mut ptr = start;
        while ptr < self.words.len() {
            visit(self, ptr);
            ptr += word1_cap_words(self.words[ptr + 1]) as usize;
        }
    }

    /// Takes in the object at `ptr`; `false` when the block is free.
    fn adopt(&mut self, ptr: usize) -> bool {
        let w0 = self.words[ptr];
        if word0_kind(w0) == OBJ_FREE {
            return false;
        }
        for slot in slots(ptr, w0) {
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
        self.flat_stats.inline_objects_allocated += 1;
        self.add_live_bytes(word1_cap_words(self.words[ptr + 1]) as usize * 8);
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
        roots.iter().for_each(|&root| count(self, root));
        self.each_new_block(start, |heap, ptr| {
            let w0 = heap.words[ptr];
            if word0_kind(w0) != OBJ_FREE {
                slots(ptr, w0).for_each(|slot| count(heap, FlatVal::from_raw(heap.words[slot])));
            }
        });
    }
}

/// The words of the slots of the object at `ptr`, whose first word is `w0`.
fn slots(ptr: usize, w0: u64) -> Range<usize> {
    let first = ptr + HEADER_WORDS;
    first..first + word0_slot_count(w0) as usize
}

#[cfg(test)]
#[path = "native_objects_tests.rs"]
mod tests;
