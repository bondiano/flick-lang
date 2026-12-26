//! Record allocation, open/guarded field lookup, `_tag` metadata reads,
//! in-place unique record update, and `FlatHeap` record-shape configuration.

use std::mem;

use crate::heap::{Error, Stats};
use crate::record_shapes::{RecordShapeConfig, canonical_record_key_cmp};

use super::cold::ColdObject;
use super::heap::{FlatHeap, FlatStats, HeapIdentity};
use super::interners::{FieldId, ShapeId, TagId, intern_shape};
use super::layout::{
    HEADER_WORDS, OBJ_AGGREGATE, OBJ_BOXED_AGG, OBJ_FLAG_COLD_PAYLOAD, OBJ_FLAG_REORDERED_RECORD,
    OBJ_RECORD, OBJ_TAGGED, word0_flags, word0_kind, word0_refcount, word0_slot_count,
    word1_aux_id,
};
use super::val::FlatVal;

impl FlatHeap {
    #[must_use]
    pub const fn identity(&self) -> u64 {
        self.identity
    }

    #[must_use]
    pub const fn heap_identity(&self) -> HeapIdentity {
        HeapIdentity(self.identity)
    }

    #[must_use]
    pub fn pack_owner(&mut self, execution: usize, index: usize) -> FlatVal {
        self.pack_owner_for(self.identity, execution, index)
    }

    #[must_use]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "bounded 13-bit context index and checked u32 slots"
    )]
    pub fn pack_owner_for(
        &mut self,
        heap_identity: u64,
        execution: usize,
        index: usize,
    ) -> FlatVal {
        if let Ok(index32) = u32::try_from(index) {
            let ctx = (heap_identity, execution);
            if let Some(pos) = self.owner_contexts.iter().position(|&c| c == ctx) {
                return FlatVal::owner_ctx(pos as u16, index32);
            }
            if self.owner_contexts.len() < 8192 {
                let pos = self.owner_contexts.len() as u16;
                self.owner_contexts.push(ctx);
                return FlatVal::owner_ctx(pos, index32);
            }
        }
        let full = (heap_identity, execution, index);
        if let Some(pos) = self.owners_overflow.iter().position(|&e| e == full)
            && let Ok(slot) = u32::try_from(pos)
        {
            return FlatVal::owner_overflow(slot);
        }
        let slot = u32::try_from(self.owners_overflow.len()).expect("FlatHeap owner overflow");
        self.owners_overflow.push(full);
        FlatVal::owner_overflow(slot)
    }

    pub fn owner_parts(&self, val: FlatVal) -> Result<(u64, usize, usize), Error> {
        if let Some((ctx13, idx)) = val.owner_ctx_parts() {
            let &(heap_id, exec) = self
                .owner_contexts
                .get(ctx13 as usize)
                .ok_or(Error::ForeignOwner)?;
            return Ok((heap_id, exec, idx as usize));
        }
        if let Some(slot) = val.owner_overflow_slot() {
            return self
                .owners_overflow
                .get(slot as usize)
                .copied()
                .ok_or(Error::ForeignOwner);
        }
        Err(Error::ExpectedOwner)
    }

    pub fn verify_owner(&self, val: FlatVal) -> Result<(usize, usize), Error> {
        let (heap_id, exec, index) = self.owner_parts(val)?;
        if heap_id != self.identity {
            return Err(Error::ForeignOwner);
        }
        Ok((exec, index))
    }

    #[must_use]
    pub fn stats(&self) -> Stats {
        self.stats
    }

    /// The words the heap takes up, those of free blocks included.
    #[must_use]
    pub fn size_in_words(&self) -> usize {
        self.words.len()
    }

    #[must_use]
    pub const fn flat_stats(&self) -> FlatStats {
        self.flat_stats
    }

    #[must_use]
    pub const fn record_shape_config(&self) -> RecordShapeConfig {
        self.record_shape_config
    }

    pub const fn set_record_shape_config(&mut self, config: RecordShapeConfig) {
        self.record_shape_config = config;
    }

    pub fn alloc_record_shaped(&mut self, shape: ShapeId, fields: &[FlatVal]) -> FlatVal {
        self.alloc_record_with_flags(shape, fields, 0)
    }

    pub fn alloc_record_shaped_reordered(&mut self, shape: ShapeId, fields: &[FlatVal]) -> FlatVal {
        self.alloc_record_with_flags(shape, fields, OBJ_FLAG_REORDERED_RECORD)
    }

    fn alloc_record_with_flags(
        &mut self,
        shape: ShapeId,
        fields: &[FlatVal],
        extra_flags: u8,
    ) -> FlatVal {
        if let Ok(sc) = u16::try_from(fields.len())
            && sc < u16::MAX
        {
            let val = self.alloc_inline_header(
                OBJ_RECORD,
                extra_flags,
                sc,
                shape.raw(),
                HEADER_WORDS + sc as usize,
                0,
            );
            let ptr = val.ptr_word_idx().expect("inline record ptr");
            for (i, &f) in fields.iter().enumerate() {
                self.words[ptr as usize + HEADER_WORDS + i] = f.raw();
            }
            return val;
        }
        self.alloc_cold(
            OBJ_RECORD,
            extra_flags | OBJ_FLAG_COLD_PAYLOAD,
            ColdObject::LargeRecord {
                shape,
                fields: fields.to_vec(),
            },
        )
    }

    pub fn alloc_record_named(&mut self, mut named: Vec<(FieldId, FlatVal)>) -> FlatVal {
        if self.record_shape_config == RecordShapeConfig::Named {
            let field_ids: Vec<FieldId> = named.iter().map(|&(f, _)| f).collect();
            let vals: Vec<FlatVal> = named.into_iter().map(|(_, v)| v).collect();
            let shape = intern_shape(&field_ids);
            return self.alloc_record_shaped(shape, &vals);
        }
        let was_sorted = named
            .windows(2)
            .all(|pair| canonical_record_key_cmp(pair[0].0.as_str(), pair[1].0.as_str()).is_lt());
        if !was_sorted {
            let n = named.len();
            let mut gap = 1usize;
            while gap < n / 3 {
                gap = gap * 3 + 1;
            }
            while gap > 0 {
                for i in gap..n {
                    let mut j = i;
                    while j >= gap
                        && canonical_record_key_cmp(named[j - gap].0.as_str(), named[j].0.as_str())
                            .is_gt()
                    {
                        named.swap(j - gap, j);
                        j -= gap;
                    }
                }
                gap /= 3;
            }
        }
        let field_ids: Vec<FieldId> = named.iter().map(|&(f, _)| f).collect();
        let vals: Vec<FlatVal> = named.into_iter().map(|(_, v)| v).collect();
        let shape = intern_shape(&field_ids);
        if was_sorted {
            self.alloc_record_shaped(shape, &vals)
        } else {
            self.alloc_record_shaped_reordered(shape, &vals)
        }
    }

    #[must_use]
    pub fn nominal_tag_id_of(&self, val: FlatVal) -> Option<TagId> {
        if let Some(tid) = val.as_nominal_tag_id() {
            return Some(TagId::from_raw(tid));
        }
        let ptr = self.check_ptr(val).ok()?;
        let w0 = self.words[ptr as usize];
        let w1 = self.words[ptr as usize + 1];
        match word0_kind(w0) {
            OBJ_TAGGED | OBJ_AGGREGATE => {
                if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0 {
                    match self.cold_get(word1_aux_id(w1)) {
                        Some(
                            ColdObject::LargeTagged { tag, .. }
                            | ColdObject::LargeAggregate { tag, .. },
                        ) => Some(*tag),
                        _ => None,
                    }
                } else {
                    Some(TagId::from_raw(word1_aux_id(w1)))
                }
            }
            OBJ_BOXED_AGG => {
                if let Some(ColdObject::BoxedAgg { value, .. }) = self.cold_get(word1_aux_id(w1)) {
                    self.nominal_tag_id_of(*value)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    #[inline]
    pub fn record_field_by_id(
        &mut self,
        val: FlatVal,
        field: FieldId,
        cached_shape_slot: Option<&mut u64>,
    ) -> Result<FlatVal, Error> {
        if field.as_str() == "_tag"
            && let Some(tid) = self.nominal_tag_id_of(val)
        {
            return Ok(self.alloc_string(tid.as_str().to_owned()));
        }
        let Ok(ptr) = self.check_ptr(val) else {
            return Err(Error::ExpectedRecord);
        };
        let w0 = self.words[ptr as usize];
        if word0_kind(w0) != OBJ_RECORD {
            return Err(Error::ExpectedRecord);
        }
        let w1 = self.words[ptr as usize + 1];
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0 {
            let cold_idx = word1_aux_id(w1);
            let child = match self.cold_get(cold_idx) {
                Some(ColdObject::LargeRecord { shape, fields }) => {
                    let slot = shape
                        .get()
                        .slot_of(field)
                        .ok_or_else(|| Error::MissingNamedField(field.as_str().to_owned()))?;
                    fields[slot]
                }
                Some(ColdObject::CStruct(data)) => {
                    let slot = data
                        .shape()
                        .and_then(|shape| shape.get().slot_of(field))
                        .ok_or_else(|| Error::MissingNamedField(field.as_str().to_owned()))?;
                    data.field(slot).ok_or(Error::ExpectedRecord)?
                }
                _ => return Err(Error::ExpectedRecord),
            };
            return self.dup(child);
        }
        let shape_raw = word1_aux_id(w1);
        let slot = if let Some(cache) = cached_shape_slot {
            let cached = *cache;
            if cached != 0 && u32::try_from(cached >> 16).ok() == Some(shape_raw) {
                (cached & 0xFFFF) as usize
            } else {
                let s = ShapeId::from_raw(shape_raw)
                    .get()
                    .slot_of(field)
                    .ok_or_else(|| Error::MissingNamedField(field.as_str().to_owned()))?;
                *cache = (u64::from(shape_raw) << 16) | (s as u64);
                s
            }
        } else {
            ShapeId::from_raw(shape_raw)
                .get()
                .slot_of(field)
                .ok_or_else(|| Error::MissingNamedField(field.as_str().to_owned()))?
        };
        let child = FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS + slot]);
        self.dup(child)
    }

    pub fn update_record(
        &mut self,
        object: FlatVal,
        updates: &[(FieldId, FlatVal)],
    ) -> Result<FlatVal, Error> {
        let ptr = self.check_ptr(object)?;
        let w0 = self.words[ptr as usize];
        if word0_kind(w0) != OBJ_RECORD {
            self.drop_val(object)?;
            for &(_, v) in updates {
                self.drop_val(v)?;
            }
            return Err(Error::ExpectedRecord);
        }
        let w1 = self.words[ptr as usize + 1];
        let rc = word0_refcount(w0);
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
            let shape = ShapeId::from_raw(word1_aux_id(w1)).get();
            let count = word0_slot_count(w0) as usize;
            if rc == 1 {
                self.stats.reuses += 1;
                for &(fid, new_val) in updates {
                    let Some(slot) = shape.slot_of(fid) else {
                        self.drop_val(object)?;
                        return Err(Error::MissingNamedField(fid.as_str().to_owned()));
                    };
                    let old = FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS + slot]);
                    self.words[ptr as usize + HEADER_WORDS + slot] = new_val.raw();
                    self.drop_val(old)?;
                }
                return Ok(object);
            }
            let mut slots = Vec::with_capacity(count);
            for i in 0..count {
                let child = FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS + i]);
                slots.push(self.dup(child)?);
            }
            for &(fid, new_val) in updates {
                let Some(slot) = shape.slot_of(fid) else {
                    self.drop_values(slots)?;
                    self.drop_val(object)?;
                    return Err(Error::MissingNamedField(fid.as_str().to_owned()));
                };
                let old = mem::replace(&mut slots[slot], new_val);
                self.drop_val(old)?;
            }
            self.drop_val(object)?;
            return Ok(self.alloc_record_shaped(shape.id, &slots));
        }
        self.drop_val(object)?;
        Err(Error::ExpectedRecord)
    }
}
