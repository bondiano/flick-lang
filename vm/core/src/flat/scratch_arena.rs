//! Bounded slab bump-pointer scratch arenas inside [`FlatHeap`] (`#2564`).
//!
//! Strictly `#![forbid(unsafe_code)]` and `wasm32`-clean. Objects allocated
//! into a scratch arena carry [`OBJ_FLAG_SCRATCH_ARENA`] so RC dup/drop/reuse
//! skip all refcount traffic in O(1). Objects holding ordinary RC children
//! register on the scope's LIFO finalizer list, oversized spike slabs above
//! [`SCRATCH_MAX_RETAINED_WORDS`] are freed back to `FlatHeap` immediately on
//! scope reset, and debug builds invalidate generations on reset/pop to trap
//! any dangling reference as [`Error::InvalidObject`].

use std::mem;

use crate::heap::Error;

use super::heap::FlatHeap;
use super::interners::{ShapeId, TAG_LIST, TagId};
use super::layout::{
    HEADER_WORDS, OBJ_FLAG_ORDINARY_TAG, OBJ_FLAG_SCRATCH_ARENA, OBJ_LIST, OBJ_RECORD, OBJ_TAGGED,
    block_size, inline_slots, object_slots, pack_word0, pack_word1, word0_flags, word0_kind,
};
use super::val::FlatVal;

/// Initial scratch slab size: 128 words = 1 KiB (allocated lazily on first use).
pub const SCRATCH_INIT_SLAB_WORDS: usize = 128;

/// Maximum retained scratch slab words per scope across resets: 32,768 words = 256 KiB.
pub const SCRATCH_MAX_RETAINED_WORDS: usize = 32 * 1024;

/// Instrumentation counters for [`FlatHeap`] bounded scratch arenas.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FlatScratchStats {
    pub scopes_opened: u64,
    pub scopes_closed: u64,
    pub scope_resets: u64,
    pub scratch_allocs: u64,
    pub scratch_bytes: u64,
    pub rc_ops_skipped: u64,
    pub finalizers_run: u64,
    pub spike_slabs_freed: u64,
    pub live_scratch_bytes: u64,
    pub peak_scratch_bytes: u64,
}

#[derive(Debug)]
struct ScratchSlab {
    base: u32,
    cap_words: usize,
    used_words: usize,
    is_spike: bool,
}

#[derive(Debug)]
struct ScratchScope {
    id: u64,
    slabs: Vec<ScratchSlab>,
    cur_slab: usize,
    live_words: usize,
    finalizable_ptrs: Vec<u32>,
    init_slab_words: usize,
    max_retained_words: usize,
}

#[derive(Debug, Default)]
pub(crate) struct ScratchState {
    scopes: Vec<ScratchScope>,
    next_id: u64,
    pub(crate) stats: FlatScratchStats,
}

impl ScratchState {
    #[must_use]
    pub(crate) const fn open_scopes(&self) -> usize {
        self.scopes.len()
    }
}

impl FlatHeap {
    #[must_use]
    pub const fn scratch_stats(&self) -> FlatScratchStats {
        self.scratch.stats
    }

    /// Opens a lazy bounded scratch arena scope (allocates zero slab words
    /// until the first scratch allocation occurs).
    pub fn push_scratch_scope(&mut self) -> u64 {
        self.scratch.next_id = self.scratch.next_id.wrapping_add(1).max(1);
        let id = self.scratch.next_id;
        self.scratch.scopes.push(ScratchScope {
            id,
            slabs: Vec::new(),
            cur_slab: 0,
            live_words: 0,
            finalizable_ptrs: Vec::new(),
            init_slab_words: SCRATCH_INIT_SLAB_WORDS,
            max_retained_words: SCRATCH_MAX_RETAINED_WORDS,
        });
        self.scratch.stats.scopes_opened += 1;
        id
    }

    /// Allocates an inline tagged constructor / tuple / list inside scratch
    /// scope `scope_id`, falling back to ordinary RC if the object is too large
    /// or would exceed a tight sandbox `byte_limit`.
    pub fn alloc_scratch_tagged(
        &mut self,
        scope_id: u64,
        tag: TagId,
        ordinary_fields: usize,
        fields: &[FlatVal],
    ) -> FlatVal {
        if fields.is_empty() && ordinary_fields == 0 && !tag.as_str().starts_with('$') {
            return FlatVal::nominal(tag.raw());
        }
        let total_words = HEADER_WORDS + fields.len();
        let is_list = tag == TAG_LIST && ordinary_fields == fields.len();
        let header = if is_list {
            let Ok(len) = u32::try_from(fields.len()) else {
                return self.construct_tagged(tag, ordinary_fields, fields);
            };
            [
                pack_word0(OBJ_LIST, OBJ_FLAG_SCRATCH_ARENA, 0, u32::MAX),
                pack_word1(len, total_words, 0),
            ]
        } else {
            let (Some(sc), Ok(ord)) = (inline_slots(fields.len()), u16::try_from(ordinary_fields))
            else {
                return self.construct_tagged(tag, ordinary_fields, fields);
            };
            let ord_flag = if ordinary_fields == fields.len() {
                OBJ_FLAG_ORDINARY_TAG
            } else {
                0
            };
            [
                pack_word0(OBJ_TAGGED, ord_flag | OBJ_FLAG_SCRATCH_ARENA, sc, u32::MAX),
                pack_word1(tag.raw(), total_words, ord),
            ]
        };

        let Some(ptr) = self.bump_alloc_in_scope(scope_id, total_words) else {
            return self.construct_tagged(tag, ordinary_fields, fields);
        };
        let gen14 = self.stamp_gen(ptr);
        let base = ptr as usize;
        self.words[base] = header[0];
        self.words[base + 1] = header[1];
        for (i, &f) in fields.iter().enumerate() {
            self.words[base + HEADER_WORDS + i] = f.raw();
        }
        self.register_scratch_finalizer(scope_id, ptr, fields);
        FlatVal::ptr(ptr, gen14)
    }

    /// Allocates an inline record inside scratch scope `scope_id`, falling back
    /// to ordinary RC if the object is too large or exceeds a tight `byte_limit`.
    pub fn alloc_scratch_record(
        &mut self,
        scope_id: u64,
        shape: ShapeId,
        fields: &[FlatVal],
    ) -> FlatVal {
        let Some(sc) = inline_slots(fields.len()) else {
            return self.alloc_record_shaped(shape, fields);
        };
        let total_words = HEADER_WORDS + fields.len();
        let Some(ptr) = self.bump_alloc_in_scope(scope_id, total_words) else {
            return self.alloc_record_shaped(shape, fields);
        };
        let gen14 = self.stamp_gen(ptr);
        let base = ptr as usize;
        // Immortal sentinel `rc = u32::MAX` ensures every `rc == 1` uniqueness
        // guard (`UnpackOwned`, `record_update`, `list_append`, `DropReuse`)
        // automatically treats scratch objects as non-unique without extra checks.
        self.words[base] = pack_word0(OBJ_RECORD, OBJ_FLAG_SCRATCH_ARENA, sc, u32::MAX);
        self.words[base + 1] = pack_word1(shape.raw(), total_words, 0);
        for (i, &f) in fields.iter().enumerate() {
            self.words[base + HEADER_WORDS + i] = f.raw();
        }
        self.register_scratch_finalizer(scope_id, ptr, fields);
        FlatVal::ptr(ptr, gen14)
    }

    /// Resets scratch scope `scope_id` for reuse (e.g. tail-recursion / loop
    /// iteration): runs LIFO finalizers for mixed RC children, invalidates
    /// debug generations, and frees oversized spike slabs above the cap.
    pub fn reset_scratch_scope(&mut self, scope_id: u64) -> Result<(), Error> {
        let Some(pos) = self.find_scope_pos(scope_id) else {
            return Ok(());
        };
        let fin_ptrs = mem::take(&mut self.scratch.scopes[pos].finalizable_ptrs);
        self.run_scratch_finalizers(fin_ptrs)?;

        let Some(pos) = self.find_scope_pos(scope_id) else {
            return Ok(());
        };
        let max_ret = self.scratch.scopes[pos].max_retained_words;
        let old_slabs = mem::take(&mut self.scratch.scopes[pos].slabs);
        let mut kept_slabs = Vec::with_capacity(old_slabs.len().min(4));
        let mut kept_words = 0usize;
        let mut freed_words = 0usize;
        let mut spikes_freed = 0u64;

        for mut slab in old_slabs {
            self.invalidate_slab_words(&slab);
            let can_keep =
                !slab.is_spike && (kept_slabs.is_empty() || kept_words + slab.cap_words <= max_ret);
            if can_keep {
                slab.used_words = 0;
                kept_words += slab.cap_words;
                kept_slabs.push(slab);
            } else {
                freed_words += slab.cap_words;
                spikes_freed += 1;
                self.free_block(slab.base, slab.cap_words);
            }
        }

        let scope = &mut self.scratch.scopes[pos];
        scope.slabs = kept_slabs;
        scope.cur_slab = 0;
        scope.live_words = kept_words;
        if freed_words > 0 {
            let bytes = freed_words * 8;
            self.sub_live_bytes(bytes);
            self.scratch.stats.live_scratch_bytes = self
                .scratch
                .stats
                .live_scratch_bytes
                .saturating_sub(bytes as u64);
            self.scratch.stats.spike_slabs_freed += spikes_freed;
        }
        self.scratch.stats.scope_resets += 1;
        Ok(())
    }

    /// Closes scratch scope `scope_id`, running LIFO finalizers for mixed RC
    /// children and freeing all slabs back to [`FlatHeap`].
    pub fn pop_scratch_scope(&mut self, scope_id: u64) -> Result<(), Error> {
        let Some(pos) = self.find_scope_pos(scope_id) else {
            return Ok(());
        };
        let scope = self.scratch.scopes.remove(pos);
        self.run_scratch_finalizers(scope.finalizable_ptrs)?;
        let mut freed_words = 0usize;
        for slab in &scope.slabs {
            self.invalidate_slab_words(slab);
            freed_words += slab.cap_words;
            self.free_block(slab.base, slab.cap_words);
        }
        if freed_words > 0 {
            let bytes = freed_words * 8;
            self.sub_live_bytes(bytes);
            self.scratch.stats.live_scratch_bytes = self
                .scratch
                .stats
                .live_scratch_bytes
                .saturating_sub(bytes as u64);
        }
        self.scratch.stats.scopes_closed += 1;
        Ok(())
    }

    /// Closes any remaining open scratch scopes in LIFO order (used on full
    /// machine teardown / abort cleanup).
    pub fn pop_all_scratch_scopes(&mut self) -> Result<(), Error> {
        let mut first_err = None;
        while let Some(id) = self.scratch.scopes.last().map(|s| s.id) {
            if let Err(err) = self.pop_scratch_scope(id) {
                first_err.get_or_insert(err);
            }
        }
        match first_err {
            Some(err) => Err(err),
            None => Ok(()),
        }
    }

    fn find_scope_pos(&self, scope_id: u64) -> Option<usize> {
        self.scratch.scopes.iter().rposition(|s| s.id == scope_id)
    }

    /// Whether `val` lives in a scratch arena, which releases it as a whole.
    #[must_use]
    pub fn is_scratch(&self, val: FlatVal) -> bool {
        val.ptr_word_idx()
            .is_some_and(|ptr| word0_flags(self.words[ptr as usize]) & OBJ_FLAG_SCRATCH_ARENA != 0)
    }

    /// Has the scope release the counted fields of the object at `ptr`. A field
    /// that could be in the arena can be counted all the same: its object was
    /// too large, or the arena was not in use yet when it was built.
    fn register_scratch_finalizer(&mut self, scope_id: u64, ptr: u32, fields: &[FlatVal]) {
        if fields.iter().any(|&f| f.is_ptr() && !self.is_scratch(f))
            && let Some(pos) = self.find_scope_pos(scope_id)
        {
            self.scratch.scopes[pos].finalizable_ptrs.push(ptr);
        }
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "slab offsets stay within FlatHeap 32-bit word address space"
    )]
    fn bump_alloc_in_scope(&mut self, scope_id: u64, words_needed: usize) -> Option<u32> {
        let pos = self.find_scope_pos(scope_id)?;
        // Fast bump path in the current slab.
        {
            let scope = &mut self.scratch.scopes[pos];
            if let Some(slab) = scope.slabs.get_mut(scope.cur_slab)
                && slab.used_words + words_needed <= slab.cap_words
            {
                let ptr = slab.base + slab.used_words as u32;
                slab.used_words += words_needed;
                self.scratch.stats.scratch_allocs += 1;
                self.scratch.stats.scratch_bytes += (words_needed * 8) as u64;
                return Some(ptr);
            }
            // Try advancing into already-retained reset slabs.
            while scope.cur_slab + 1 < scope.slabs.len() {
                scope.cur_slab += 1;
                let slab = &mut scope.slabs[scope.cur_slab];
                if slab.used_words + words_needed <= slab.cap_words {
                    let ptr = slab.base + slab.used_words as u32;
                    slab.used_words += words_needed;
                    self.scratch.stats.scratch_allocs += 1;
                    self.scratch.stats.scratch_bytes += (words_needed * 8) as u64;
                    return Some(ptr);
                }
            }
        }

        // Slow path: allocate a new bounded slab from FlatHeap.
        let (next_cap, is_spike) = {
            let scope = &self.scratch.scopes[pos];
            let prev_cap = scope
                .slabs
                .last()
                .map_or(scope.init_slab_words, |s| s.cap_words.saturating_mul(2));
            let target = prev_cap.min(scope.max_retained_words).max(words_needed);
            let cap = block_size(target);
            let spike = cap > scope.max_retained_words
                || scope.live_words.saturating_add(cap) > scope.max_retained_words;
            (cap, spike)
        };
        let slab_bytes = next_cap.saturating_mul(8);
        if let Some(limit) = self.byte_limit
            && self.live_bytes.saturating_add(slab_bytes) > limit
        {
            return None;
        }
        let base = self.alloc_block(next_cap);
        self.add_live_bytes(slab_bytes);
        self.scratch.stats.live_scratch_bytes += slab_bytes as u64;
        self.scratch.stats.peak_scratch_bytes = self
            .scratch
            .stats
            .peak_scratch_bytes
            .max(self.scratch.stats.live_scratch_bytes);

        let scope = &mut self.scratch.scopes[pos];
        scope.live_words = scope.live_words.saturating_add(next_cap);
        scope.slabs.push(ScratchSlab {
            base,
            cap_words: next_cap,
            used_words: words_needed,
            is_spike,
        });
        scope.cur_slab = scope.slabs.len() - 1;
        self.scratch.stats.scratch_allocs += 1;
        self.scratch.stats.scratch_bytes += (words_needed * 8) as u64;
        Some(base)
    }

    fn run_scratch_finalizers(&mut self, ptrs: Vec<u32>) -> Result<(), Error> {
        let mut any_dead = false;
        for ptr in ptrs.into_iter().rev() {
            let base = ptr as usize;
            let w0 = self.words[base];
            let w1 = self.words[base + 1];
            let kind = word0_kind(w0);
            if !matches!(kind, OBJ_TAGGED | OBJ_LIST | OBJ_RECORD) {
                continue;
            }
            let sc = object_slots(w0, w1);
            for i in 0..sc {
                let raw = self.words[base + HEADER_WORDS + i];
                self.words[base + HEADER_WORDS + i] = 0;
                if self.release_ref(FlatVal::from_raw(raw))? {
                    any_dead = true;
                }
            }
            self.scratch.stats.finalizers_run += 1;
        }
        if any_dead {
            self.settle_drops()?;
        }
        Ok(())
    }

    fn invalidate_slab_words(&mut self, slab: &ScratchSlab) {
        #[cfg(debug_assertions)]
        {
            let start = slab.base as usize;
            let end = start + slab.used_words;
            self.word_gens[start..end].fill(0);
            self.words[start..end].fill(0);
        }
        #[cfg(not(debug_assertions))]
        {
            let _ = slab;
        }
    }
}
