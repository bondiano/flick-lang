//! Core [`FlatHeap`] storage: flat `u64` word buffer with size-classed free
//! lists, 2-word compact headers, optional debug-only generation validation, and
//! cold object side slab.

use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use flick_core::ir::memory::{CellLayout, CodeId};
use flick_vm_heap::HeapWords;

#[cfg(debug_assertions)]
use crate::heap::ObjectId;
use crate::heap::{ArenaView, Error, Stats};
use crate::record_shapes::RecordShapeConfig;

use super::cold::ColdObject;
#[cfg(debug_assertions)]
use super::layout::{GEN14_MASK, OBJ_FREE, word0_refcount};
use super::layout::{
    HEADER_WORDS, OBJ_AGGREGATE, OBJ_BOXED_AGG, OBJ_BOXED_F64, OBJ_CLOSURE, OBJ_I64,
    OBJ_LIST_SLICE, OBJ_RECORD, OBJ_REUSE_TOKEN, OBJ_TAGGED, OBJ_U64, OBJ_VAR_CELL, SCALAR64_WORDS,
    pack_word0, pack_word1, word0_flags, word0_kind, word1_aux_id, word1_cap_words,
};
use super::val::FlatVal;

static NEXT_FLAT_HEAP_ID: AtomicU64 = AtomicU64::new(1);

const EXACT_FREE_MAX_WORDS: usize = 16;
const LARGE_BUCKETS: [usize; 14] = [
    24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 1024, 2048, 4096, 8192,
];
/// The class of blocks above every bucket, which differ in size.
const UNBOUNDED_CLASS: usize = EXACT_FREE_MAX_WORDS - 1 + LARGE_BUCKETS.len();
const FREE_CLASSES: usize = UNBOUNDED_CLASS + 1;

/// Opaque identity of a [`FlatHeap`] instance for cross-heap checks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HeapIdentity(pub u64);

/// Opaque heap object identifier backed by flat word offset + debug generation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct FlatId {
    pub word_idx: u32,
    pub gen14: u16,
}

impl FlatId {
    #[inline]
    #[must_use]
    pub const fn to_ptr_val(self) -> FlatVal {
        FlatVal::ptr(self.word_idx, self.gen14)
    }

    #[inline]
    #[must_use]
    pub const fn from_ptr_val(val: FlatVal) -> Option<Self> {
        match val.ptr_word_idx() {
            Some(word_idx) => Some(Self {
                word_idx,
                gen14: val.ptr_debug_gen14(),
            }),
            None => None,
        }
    }
}

/// Owned linear cause root on [`FlatHeap`] (not `Copy` so callers track drop).
#[derive(Debug, PartialEq, Eq)]
pub struct FlatCause {
    val: FlatVal,
}

impl FlatCause {
    #[inline]
    #[must_use]
    pub(crate) const fn from_val_unchecked(val: FlatVal) -> Self {
        Self { val }
    }

    #[inline]
    #[must_use]
    pub const fn into_val(self) -> FlatVal {
        self.val
    }

    #[inline]
    #[must_use]
    pub const fn val(&self) -> FlatVal {
        self.val
    }

    #[inline]
    #[must_use]
    pub fn object_id(&self) -> FlatId {
        FlatId::from_ptr_val(self.val).expect("FlatCause must hold pointer")
    }
}

/// Extra counters specific to [`FlatHeap`] (in addition to standard [`Stats`]).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FlatStats {
    pub string_allocations: usize,
    pub generation_checks: usize,
    pub inline_objects_allocated: usize,
    pub cold_objects_allocated: usize,
    /// Plain-data `@c "struct"` objects allocated in C layout.
    pub c_structs_allocated: usize,
}

#[derive(Clone, Debug)]
pub struct FlatArenaView {
    pub arena: FlatId,
    pub execution: usize,
    pub index: usize,
    pub closed: bool,
}

pub struct FlatHeap {
    pub(crate) identity: u64,
    pub(crate) words: HeapWords,
    /// The first free block of each size class. A free block names the next in
    /// its second word, so freeing asks for no memory.
    free: [u32; FREE_CLASSES],
    pub(crate) cold: Vec<Option<ColdObject>>,
    cold_free: Vec<u32>,
    pub(crate) arena_views: Vec<FlatArenaView>,
    pub(crate) owner_contexts: Vec<(u64, usize)>,
    pub(crate) owners_overflow: Vec<(u64, usize, usize)>,
    #[cfg(debug_assertions)]
    pub(crate) word_gens: Vec<u32>,
    #[cfg(debug_assertions)]
    next_gen: u32,
    pub(crate) stats: Stats,
    pub(crate) flat_stats: FlatStats,
    pub(crate) live_bytes: usize,
    pub(crate) peak_live_bytes: usize,
    pub(crate) byte_limit: Option<usize>,
    pub(crate) byte_limit_exceeded: bool,
    pub(crate) current_module: Option<String>,
    /// Execution and id of each continuation that was dropped.
    pub(crate) dropped_continuations: Vec<(usize, usize)>,
    pub(crate) cell_layouts: BTreeMap<u32, CellLayout>,
    pub(crate) reuse_enabled: bool,
    pub(crate) record_shape_config: RecordShapeConfig,
    pub(crate) ir_codes: Arc<[CodeId]>,
    pub(crate) execution: usize,
    /// The newest object without references, linked through its count.
    pub(crate) dead: u32,
    pub(crate) drop_budget: Option<usize>,
    pub(crate) live_eager_finalizers: usize,
}

impl Default for FlatHeap {
    fn default() -> Self {
        Self::new()
    }
}

impl FlatHeap {
    #[must_use]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "initial next_gen masked to 14 bits"
    )]
    pub fn new() -> Self {
        let identity = NEXT_FLAT_HEAP_ID.fetch_add(1, Ordering::Relaxed);
        Self {
            identity,
            words: HeapWords::from_vec(vec![0]), // word 0 reserved as null
            free: [0; FREE_CLASSES],
            cold: Vec::new(),
            cold_free: Vec::new(),
            arena_views: Vec::new(),
            owner_contexts: Vec::new(),
            owners_overflow: Vec::new(),
            #[cfg(debug_assertions)]
            word_gens: vec![0],
            #[cfg(debug_assertions)]
            next_gen: ((identity as u32) & 0x3FFF).max(1),
            stats: Stats::default(),
            flat_stats: FlatStats::default(),
            live_bytes: 0,
            peak_live_bytes: 0,
            byte_limit: None,
            byte_limit_exceeded: false,
            current_module: None,
            dropped_continuations: Vec::new(),
            cell_layouts: BTreeMap::new(),
            reuse_enabled: true,
            record_shape_config: RecordShapeConfig::Named,
            ir_codes: Arc::from([]),
            execution: 0,
            dead: 0,
            drop_budget: None,
            live_eager_finalizers: 0,
        }
    }

    pub(crate) fn clear_layout_flag(&mut self, ptr: u32, w0: u64) {
        if (word0_flags(w0) & super::layout::OBJ_FLAG_HAS_LAYOUT) != 0 {
            self.cell_layouts.remove(&ptr);
        }
    }

    #[must_use]
    pub const fn live_bytes(&self) -> usize {
        self.live_bytes
    }

    #[must_use]
    pub const fn peak_live_bytes(&self) -> usize {
        self.peak_live_bytes
    }

    #[must_use]
    pub const fn byte_limit(&self) -> Option<usize> {
        self.byte_limit
    }

    pub const fn clear_byte_limit_exceeded(&mut self) {
        self.byte_limit_exceeded = false;
    }

    #[must_use]
    pub const fn has_dropped_continuations(&self) -> bool {
        !self.dropped_continuations.is_empty()
    }

    pub const fn record_cell_detached_on_teardown(&mut self) {
        self.stats.cells_detached_on_teardown += 1;
    }

    pub fn pop_dropped_continuation(&mut self, execution: usize) -> Option<usize> {
        let found = |&(owner, _): &(usize, usize)| owner == execution;
        let at = self.dropped_continuations.iter().position(found)?;
        Some(self.dropped_continuations.swap_remove(at).1)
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

    pub fn set_allocation_module(&mut self, module: Option<&str>) -> Option<String> {
        let prev = self.current_module.take();
        self.current_module = module.map(ToOwned::to_owned);
        prev
    }

    pub fn restore_allocation_module(&mut self, prev: Option<String>) {
        self.current_module = prev;
    }

    pub fn finish(&self) -> Result<Stats, Error> {
        if self.stats.live_objects != 0 {
            return Err(Error::LiveObjects(self.stats.live_objects));
        }
        Ok(self.stats)
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "size-class word counts fit within u16"
    )]
    pub(crate) fn rounded_words(needed: usize) -> u16 {
        let min_words = needed.max(2);
        if min_words <= EXACT_FREE_MAX_WORDS {
            return min_words as u16;
        }
        for &cap in &LARGE_BUCKETS {
            if min_words <= cap {
                return cap as u16;
            }
        }
        u16::try_from(min_words).unwrap_or(u16::MAX)
    }

    fn free_class(cap_words: u16) -> usize {
        let cap = cap_words as usize;
        if cap <= EXACT_FREE_MAX_WORDS {
            return cap - 2;
        }
        let bucket = LARGE_BUCKETS.iter().position(|&words| words == cap);
        bucket.map_or(UNBOUNDED_CLASS, |at| EXACT_FREE_MAX_WORDS - 1 + at)
    }

    /// Unlinks a free block of exactly `cap_words`; only the last class has to
    /// look past its first block.
    fn take_free_block(&mut self, cap_words: u16) -> Option<u32> {
        let class = Self::free_class(cap_words);
        let mut prev = 0;
        let mut ptr = self.free[class];
        while ptr != 0 {
            let link = self.words[ptr as usize + 1];
            let next = word1_aux_id(link);
            if word1_cap_words(link) == cap_words {
                if prev == 0 {
                    self.free[class] = next;
                } else {
                    let cap = word1_cap_words(self.words[prev as usize + 1]);
                    self.words[prev as usize + 1] = pack_word1(next, cap, 0);
                }
                return Some(ptr);
            }
            prev = ptr;
            ptr = next;
        }
        None
    }

    pub(crate) fn alloc_block(&mut self, cap_words: u16) -> u32 {
        if let Some(ptr) = self.take_free_block(cap_words) {
            return ptr;
        }
        let ptr = u32::try_from(self.words.len()).expect("FlatHeap 32-bit word limit exceeded");
        self.words.resize(self.words.len() + cap_words as usize, 0);
        #[cfg(debug_assertions)]
        self.word_gens.resize(self.words.len(), 0);
        ptr
    }

    pub(crate) fn free_block(&mut self, ptr: u32, cap_words: u16) {
        let class = Self::free_class(cap_words);
        self.words[ptr as usize] = 0;
        self.words[ptr as usize + 1] = pack_word1(self.free[class], cap_words, 0);
        self.free[class] = ptr;
        #[cfg(debug_assertions)]
        {
            self.word_gens[ptr as usize] = 0;
        }
    }

    #[cfg(debug_assertions)]
    #[expect(clippy::cast_possible_truncation, reason = "bounded by 14-bit gen")]
    pub(crate) fn stamp_gen(&mut self, ptr: u32) -> u16 {
        self.next_gen = self.next_gen.wrapping_add(1).max(1);
        let gen14 = (self.next_gen as u16 & (GEN14_MASK as u16)).max(1);
        self.word_gens[ptr as usize] = self.next_gen;
        gen14
    }

    #[cfg(not(debug_assertions))]
    #[inline]
    pub(crate) const fn stamp_gen(&mut self, _ptr: u32) -> u16 {
        0
    }

    #[cfg(debug_assertions)]
    #[inline]
    #[must_use]
    #[expect(clippy::cast_possible_truncation, reason = "bounded by 14-bit gen")]
    pub fn ptr_val_at(&self, ptr: u32) -> FlatVal {
        let gen14 = (self.word_gens[ptr as usize] as u16 & (GEN14_MASK as u16)).max(1);
        FlatVal::ptr(ptr, gen14)
    }

    #[cfg(not(debug_assertions))]
    #[inline]
    #[must_use]
    pub const fn ptr_val_at(&self, ptr: u32) -> FlatVal {
        FlatVal::ptr(ptr, 0)
    }

    /// Validates pointer in debug builds; skips generation checks in release.
    #[cfg(debug_assertions)]
    #[inline]
    #[expect(clippy::cast_possible_truncation, reason = "gen14 & identity fit")]
    pub fn check_ptr(&self, val: FlatVal) -> Result<u32, Error> {
        let Some(ptr) = val.ptr_word_idx() else {
            return Err(Error::ExpectedObject);
        };
        let idx = ptr as usize;
        if idx == 0 || idx + 1 >= self.words.len() {
            return Err(Error::InvalidObject(ObjectId::from_raw(
                self.identity as usize,
                idx,
                0,
            )));
        }
        let stored_gen = self.word_gens[idx];
        let expected_gen14 = val.ptr_debug_gen14();
        let w0 = self.words[idx];
        if stored_gen == 0
            || ((stored_gen as u16) & (GEN14_MASK as u16)).max(1) != expected_gen14
            || word0_kind(w0) == OBJ_FREE
            || word0_refcount(w0) == 0
        {
            return Err(Error::InvalidObject(ObjectId::from_raw(
                self.identity as usize,
                idx,
                stored_gen as usize,
            )));
        }
        Ok(ptr)
    }

    /// Release hot path: zero generation check overhead.
    #[cfg(not(debug_assertions))]
    #[inline]
    pub fn check_ptr(&self, val: FlatVal) -> Result<u32, Error> {
        val.ptr_word_idx().ok_or(Error::ExpectedObject)
    }

    #[cfg(debug_assertions)]
    #[inline]
    pub fn check_id(&self, id: FlatId) -> Result<u32, Error> {
        self.check_ptr(id.to_ptr_val())
    }

    #[cfg(not(debug_assertions))]
    #[inline]
    pub const fn check_id(&self, id: FlatId) -> Result<u32, Error> {
        Ok(id.word_idx)
    }

    #[inline]
    #[expect(clippy::cast_possible_truncation, reason = "SCALAR64_WORDS is 2")]
    pub(crate) fn block_cap_words(w0: u64, w1: u64) -> u16 {
        match word0_kind(w0) {
            OBJ_I64 | OBJ_U64 | OBJ_BOXED_F64 => SCALAR64_WORDS as u16,
            _ => word1_cap_words(w1),
        }
    }

    pub fn block_bytes(&self, ptr: u32) -> usize {
        let w0 = self.words[ptr as usize];
        let w1 = self.words[ptr as usize + 1];
        let cap = Self::block_cap_words(w0, w1) as usize;
        let base = cap * 8;
        if let Some(cold_idx) = Self::cold_idx_of_header(w0, w1)
            && let Some(obj) = self.cold.get(cold_idx as usize).and_then(Option::as_ref)
        {
            return base + obj.byte_size();
        }
        base
    }

    #[inline]
    pub(crate) fn cold_idx_of_header(w0: u64, w1: u64) -> Option<u32> {
        match word0_kind(w0) {
            OBJ_I64 | OBJ_U64 | OBJ_BOXED_F64 | OBJ_VAR_CELL | OBJ_LIST_SLICE | OBJ_REUSE_TOKEN => {
                None
            }
            OBJ_TAGGED | OBJ_RECORD | OBJ_CLOSURE | OBJ_AGGREGATE => {
                if (word0_flags(w0) & super::layout::OBJ_FLAG_COLD_PAYLOAD) != 0 {
                    Some(word1_aux_id(w1))
                } else {
                    None
                }
            }
            OBJ_BOXED_AGG => {
                let aux = word1_aux_id(w1);
                if aux == u32::MAX { None } else { Some(aux) }
            }
            _ => Some(word1_aux_id(w1)),
        }
    }

    pub(crate) fn push_cold(&mut self, obj: ColdObject) -> u32 {
        if Self::is_eager_finalizer_cold(&obj) {
            self.live_eager_finalizers += 1;
            self.dropped_continuations
                .reserve(self.live_eager_finalizers);
            let _ = self.drain_all_drops();
        }
        self.flat_stats.cold_objects_allocated += 1;
        if let Some(idx) = self.cold_free.pop() {
            self.cold[idx as usize] = Some(obj);
            idx
        } else {
            let idx = u32::try_from(self.cold.len()).expect("FlatHeap cold slab overflow");
            self.cold.push(Some(obj));
            if self.cold_free.capacity() < self.cold.capacity() {
                self.cold_free.reserve_exact(self.cold.capacity());
            }
            idx
        }
    }

    pub(crate) fn alloc_inline_header(
        &mut self,
        kind: u8,
        flags: u8,
        slot_count: u16,
        aux_id: u32,
        total_words: usize,
        meta: u16,
    ) -> FlatVal {
        let cap_words = Self::rounded_words(total_words);
        let ptr = self.alloc_block(cap_words);
        let gen14 = self.stamp_gen(ptr);
        self.words[ptr as usize] = pack_word0(kind, flags, slot_count, 1);
        self.words[ptr as usize + 1] = pack_word1(aux_id, cap_words, meta);
        self.stats.allocations += 1;
        self.stats.live_objects += 1;
        self.stats.peak_live_objects = self.stats.peak_live_objects.max(self.stats.live_objects);
        self.flat_stats.inline_objects_allocated += 1;
        self.add_live_bytes(cap_words as usize * 8);
        FlatVal::ptr(ptr, gen14)
    }

    #[expect(clippy::cast_possible_truncation, reason = "HEADER_WORDS is 2")]
    pub(crate) fn alloc_cold(&mut self, kind: u8, flags: u8, obj: ColdObject) -> FlatVal {
        let extra = obj.byte_size();
        let cold_idx = self.push_cold(obj);
        let cap_words = HEADER_WORDS as u16;
        let ptr = self.alloc_block(cap_words);
        let gen14 = self.stamp_gen(ptr);
        self.words[ptr as usize] = pack_word0(kind, flags, 0, 1);
        self.words[ptr as usize + 1] = pack_word1(cold_idx, cap_words, 0);
        self.stats.allocations += 1;
        self.stats.live_objects += 1;
        self.stats.peak_live_objects = self.stats.peak_live_objects.max(self.stats.live_objects);
        self.add_live_bytes(cap_words as usize * 8 + extra);
        FlatVal::ptr(ptr, gen14)
    }

    #[expect(clippy::cast_possible_truncation, reason = "SCALAR64_WORDS is 2")]
    pub fn alloc_scalar64(&mut self, kind: u8, payload: u64) -> FlatVal {
        let ptr = self.alloc_block(SCALAR64_WORDS as u16);
        let gen14 = self.stamp_gen(ptr);
        self.words[ptr as usize] = pack_word0(kind, 0, 0, 1);
        self.words[ptr as usize + 1] = payload;
        self.stats.allocations += 1;
        self.stats.live_objects += 1;
        self.stats.peak_live_objects = self.stats.peak_live_objects.max(self.stats.live_objects);
        self.flat_stats.inline_objects_allocated += 1;
        self.add_live_bytes(SCALAR64_WORDS * 8);
        FlatVal::ptr(ptr, gen14)
    }

    #[inline]
    #[must_use]
    pub fn word0(&self, ptr: u32) -> u64 {
        self.words[ptr as usize]
    }

    #[inline]
    #[must_use]
    pub fn word1(&self, ptr: u32) -> u64 {
        self.words[ptr as usize + 1]
    }

    #[inline]
    #[must_use]
    pub fn slot(&self, ptr: u32, idx: usize) -> FlatVal {
        FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS + idx])
    }

    #[inline]
    pub fn set_slot(&mut self, ptr: u32, idx: usize, val: FlatVal) {
        self.words[ptr as usize + HEADER_WORDS + idx] = val.raw();
    }

    #[inline]
    #[must_use]
    pub fn cold_get(&self, cold_idx: u32) -> Option<&ColdObject> {
        self.cold.get(cold_idx as usize).and_then(Option::as_ref)
    }

    #[inline]
    pub fn cold_get_mut(&mut self, cold_idx: u32) -> Option<&mut ColdObject> {
        self.cold
            .get_mut(cold_idx as usize)
            .and_then(Option::as_mut)
    }

    pub(crate) fn take_cold(&mut self, cold_idx: u32) -> Option<ColdObject> {
        let taken = self.cold.get_mut(cold_idx as usize).and_then(Option::take);
        if taken.is_some() {
            self.cold_free.push(cold_idx);
        }
        taken
    }

    pub fn alloc_arena_view(&mut self, arena: FlatId, execution: usize, index: usize) -> FlatVal {
        let idx = u32::try_from(self.arena_views.len()).expect("arena_view overflow");
        self.arena_views.push(FlatArenaView {
            arena,
            execution,
            index,
            closed: false,
        });
        FlatVal::arena_view_idx(idx)
    }

    pub fn get_arena_view(&self, val: FlatVal) -> Result<&FlatArenaView, Error> {
        let idx = val.as_arena_view_idx().ok_or(Error::ExpectedArena)?;
        self.arena_views
            .get(idx as usize)
            .ok_or(Error::ForeignArena)
    }
}

// Keep unused ArenaView import quiet until marshal uses it.
const _: fn(&ArenaView) = |_| {};
