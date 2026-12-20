//! Runtime `FlatHeap` operations: strings, bytes, bigints, causes, cells,
//! arenas, lazy thunks, iterators, recovery, admission guards, and dictionary
//! closures.

use flick_core::ir::Lit;
use flick_core::ir::memory::{self, MemorySpan};

use super::cold::{
    ColdObject, FlatCauseData, FlatDictVal, FlatExitData, FlatIteratorState, FlatLazyState,
    FlatStoredReason,
};
use super::heap::{FlatCause, FlatHeap, FlatId};
use super::layout::{
    HEADER_WORDS, OBJ_AGGREGATE, OBJ_ARENA, OBJ_BIGINT, OBJ_BYTES, OBJ_CAUSE, OBJ_CELL, OBJ_COLD,
    OBJ_CONTEXT, OBJ_DICT, OBJ_EXIT, OBJ_FLAG_STRING_ASCII, OBJ_LAZY, OBJ_LIST_ITER, OBJ_RECOVERY,
    OBJ_REUSE_TOKEN, OBJ_SERVICE_TAG, OBJ_STRING, word0_kind, word1_aux_id,
};
use super::val::FlatVal;
use crate::arena_block::ArenaBlock;
use crate::causes::DefectSpec;
use crate::dict_labels::DictLabelId;
use crate::heap::{AsciiState, Error};
use crate::plugins_buffers::ByteBuf;

#[derive(Clone, Copy, Debug)]
pub enum FlatReason<'a> {
    Fail(FlatVal),
    Die(FlatVal),
    Interrupt {
        fiber_id: Option<usize>,
    },
    #[doc(hidden)]
    _Phantom(&'a ()),
}

impl FlatHeap {
    pub fn alloc_string(&mut self, text: String) -> FlatVal {
        self.flat_stats.string_allocations += 1;
        let is_ascii = text.is_ascii();
        let ascii = if is_ascii {
            AsciiState::Ascii
        } else {
            AsciiState::Unknown
        };
        let flags = if is_ascii { OBJ_FLAG_STRING_ASCII } else { 0 };
        self.alloc_cold(
            OBJ_STRING,
            flags,
            ColdObject::String {
                text,
                ascii,
                utf16_cache: None,
            },
        )
    }

    pub fn alloc_static_str(&mut self, text: &str) -> FlatVal {
        self.alloc_string(text.to_owned())
    }

    pub fn alloc_string_with_ascii(&mut self, text: String, ascii: AsciiState) -> FlatVal {
        self.flat_stats.string_allocations += 1;
        let resolved = match ascii {
            AsciiState::Unknown if text.is_ascii() => AsciiState::Ascii,
            other => other,
        };
        let flags = if resolved == AsciiState::Ascii {
            OBJ_FLAG_STRING_ASCII
        } else {
            0
        };
        self.alloc_cold(
            OBJ_STRING,
            flags,
            ColdObject::String {
                text,
                ascii: resolved,
                utf16_cache: None,
            },
        )
    }

    pub fn alloc_utf16(&mut self, units: Vec<u16>) -> FlatVal {
        self.alloc_cold(super::layout::OBJ_UTF16, 0, ColdObject::Utf16(units))
    }

    pub fn string_slice(&self, val: FlatVal) -> Result<&str, Error> {
        let ptr = self.check_ptr(val)?;
        if word0_kind(self.word0(ptr)) != OBJ_STRING {
            return Err(Error::ExpectedString);
        }
        match self.cold_get(word1_aux_id(self.word1(ptr))) {
            Some(ColdObject::String { text, .. }) => Ok(text.as_str()),
            _ => Err(Error::ExpectedString),
        }
    }

    pub fn alloc_bytes(&mut self, bytes: Vec<u8>) -> FlatVal {
        self.alloc_byte_buf(ByteBuf::Owned(bytes))
    }

    /// `Bytes` of the VM's own or, as a call's result, a plugin's buffer.
    pub fn alloc_byte_buf(&mut self, bytes: ByteBuf) -> FlatVal {
        self.alloc_cold(OBJ_BYTES, 0, ColdObject::Bytes(bytes))
    }

    /// The contents of a `Bytes` value, in place; a plugin's are taken out of
    /// it the first time. `Bytes` never change, and the buffer stays put while
    /// a reference to `val` is held.
    pub fn bytes_slice(&self, val: FlatVal) -> Result<&[u8], Error> {
        let ptr = self.check_ptr(val)?;
        if word0_kind(self.word0(ptr)) != OBJ_BYTES {
            return Err(Error::ExpectedObject);
        }
        match self.cold_get(word1_aux_id(self.word1(ptr))) {
            Some(ColdObject::Bytes(bytes)) => bytes.bytes(),
            _ => Err(Error::ExpectedObject),
        }
    }

    pub fn alloc_bigint(&mut self, text: String) -> FlatVal {
        self.alloc_cold(OBJ_BIGINT, 0, ColdObject::BigInt(text))
    }

    pub fn alloc_literal(&mut self, lit: &Lit) -> Result<FlatVal, Error> {
        Ok(match lit {
            Lit::Unit => FlatVal::UNIT,
            Lit::Bool(b) => FlatVal::from_bool(*b),
            Lit::Int(n) => FlatVal::from_int(*n),
            Lit::Int8(n) => FlatVal::from_int8(*n),
            Lit::Int16(n) => FlatVal::from_int16(*n),
            Lit::Int64(n) => self.from_int64(*n),
            Lit::UInt8(n) => FlatVal::from_uint8(*n),
            Lit::UInt16(n) => FlatVal::from_uint16(*n),
            Lit::UInt32(n) => FlatVal::from_uint32(*n),
            Lit::UInt64(n) => self.from_uint64(*n),
            Lit::Float(x) => self.from_float(*x),
            Lit::Float32(x) => FlatVal::from_float32(*x),
            Lit::BigInt(s) => self.alloc_bigint(s.clone()),
            Lit::String(s) => self.alloc_string(s.clone()),
        })
    }

    pub fn alloc_dict(&mut self, entries: Vec<(DictLabelId, FlatDictVal)>) -> FlatVal {
        self.alloc_cold(OBJ_DICT, 0, ColdObject::Dictionary { entries })
    }

    pub fn dict_entry(&self, dict: FlatVal, label: DictLabelId) -> Result<&FlatDictVal, Error> {
        let ptr = self.check_ptr(dict)?;
        if word0_kind(self.word0(ptr)) != OBJ_DICT {
            return Err(Error::ExpectedDictionary);
        }
        let cold_idx = word1_aux_id(self.word1(ptr));
        let Some(ColdObject::Dictionary { entries }) = self.cold_get(cold_idx) else {
            return Err(Error::ExpectedDictionary);
        };
        entries
            .iter()
            .find(|(id, _)| *id == label)
            .map(|(_, val)| val)
            .ok_or_else(|| Error::MissingMethod(label.as_str().to_owned()))
    }

    pub fn alloc_cell(&mut self, execution: usize, val: FlatVal) -> (FlatId, FlatVal) {
        let v = self.alloc_cold(
            OBJ_CELL,
            0,
            ColdObject::Cell {
                execution,
                contents: Some(val),
            },
        );
        (FlatId::from_ptr_val(v).expect("cell id"), v)
    }

    pub fn cell_read(&mut self, execution: usize, id: FlatId) -> Result<FlatVal, Error> {
        let ptr = self.check_id(id)?;
        if word0_kind(self.word0(ptr)) != OBJ_CELL {
            return Err(Error::ExpectedCell);
        }
        let inner = match self.cold_get(word1_aux_id(self.word1(ptr))) {
            Some(ColdObject::Cell {
                execution: ex,
                contents: Some(v),
            }) => {
                if *ex != execution {
                    return Err(Error::ForeignCell);
                }
                *v
            }
            _ => return Err(Error::ExpectedCell),
        };
        self.dup(inner)
    }

    pub fn cell_write(
        &mut self,
        execution: usize,
        id: FlatId,
        new_val: FlatVal,
    ) -> Result<(), Error> {
        let ptr = self.check_id(id)?;
        if word0_kind(self.word0(ptr)) != OBJ_CELL {
            self.drop_val(new_val)?;
            return Err(Error::ExpectedCell);
        }
        let cold_idx = word1_aux_id(self.word1(ptr));
        let Some(ColdObject::Cell {
            execution: ex,
            contents,
        }) = self.cold_get_mut(cold_idx)
        else {
            self.drop_val(new_val)?;
            return Err(Error::ExpectedCell);
        };
        if *ex != execution {
            self.drop_val(new_val)?;
            return Err(Error::ForeignCell);
        }
        let prev = contents.replace(new_val);
        if let Some(old) = prev {
            self.drop_val(old)?;
        }
        Ok(())
    }

    pub fn alloc_arena(&mut self, execution: usize) -> (FlatId, FlatVal) {
        self.alloc_placed_arena(execution, None)
    }

    /// An arena whose requests draw from `block`, with room for a slot per
    /// request the block can pay for.
    pub fn alloc_placed_arena(
        &mut self,
        execution: usize,
        block: Option<Box<ArenaBlock>>,
    ) -> (FlatId, FlatVal) {
        let slots = block
            .as_ref()
            .map_or(0, |b| ArenaBlock::max_requests(b.budget()));
        let v = self.alloc_cold(
            OBJ_ARENA,
            0,
            ColdObject::Arena {
                execution,
                contents: Vec::with_capacity(slots),
                block,
            },
        );
        (FlatId::from_ptr_val(v).expect("arena id"), v)
    }

    pub fn alloc_lazy(
        &mut self,
        execution: usize,
        local_owner: Option<usize>,
        thunk: FlatVal,
    ) -> (FlatId, FlatVal) {
        let v = self.alloc_cold(
            OBJ_LAZY,
            0,
            ColdObject::Lazy {
                execution,
                local_owner,
                state: Some(FlatLazyState::Pending(thunk)),
            },
        );
        (FlatId::from_ptr_val(v).expect("lazy id"), v)
    }

    pub fn alloc_iter(&mut self, execution: usize, state: FlatIteratorState) -> (FlatId, FlatVal) {
        let v = self.alloc_cold(OBJ_LIST_ITER, 0, ColdObject::Iterator { execution, state });
        (FlatId::from_ptr_val(v).expect("iter id"), v)
    }

    pub fn alloc_defect(&mut self, spec: DefectSpec, span: Option<MemorySpan>) -> FlatVal {
        self.alloc_cold(OBJ_COLD, 0, ColdObject::SpanDefect { spec, span })
    }

    pub fn alloc_service_tag(&mut self, key: String) -> FlatVal {
        self.flat_stats.string_allocations += 1;
        self.alloc_cold(OBJ_SERVICE_TAG, 0, ColdObject::ServiceTag { key })
    }

    pub fn alloc_context(&mut self, map: crate::StringMap<FlatVal>) -> FlatVal {
        self.alloc_cold(OBJ_CONTEXT, 0, ColdObject::Context(map))
    }

    pub fn alloc_recovery_result(
        &mut self,
        execution: usize,
        recovery_id: usize,
        selected: Option<FlatVal>,
    ) -> FlatVal {
        self.alloc_cold(
            OBJ_RECOVERY,
            0,
            ColdObject::RecoveryResult {
                execution,
                recovery_id,
                selected,
            },
        )
    }

    pub fn alloc_exit(&mut self, exit: FlatExitData) -> FlatVal {
        self.alloc_cold(OBJ_EXIT, 0, ColdObject::Exit(exit))
    }

    pub fn cause(
        &mut self,
        reasons: &[FlatReason<'_>],
        fuel: &mut u64,
    ) -> Result<FlatCause, Error> {
        if *fuel < reasons.len() as u64 + 1 {
            return Err(Error::OutOfFuel);
        }
        *fuel -= reasons.len() as u64;
        let mut stored = Vec::with_capacity(reasons.len());
        for reason in reasons {
            if *fuel == 0 {
                let cleanup: Vec<FlatVal> = stored
                    .into_iter()
                    .filter_map(|r| match r {
                        FlatStoredReason::Fail(v) | FlatStoredReason::Die(v) => Some(v),
                        FlatStoredReason::Interrupt { .. } => None,
                    })
                    .collect();
                self.drop_values(cleanup)?;
                return Err(Error::OutOfFuel);
            }
            *fuel -= 1;
            let sr = match reason {
                FlatReason::Fail(v) => {
                    if let Err(e) = self.admit_ordinary(*v) {
                        let cleanup: Vec<FlatVal> = stored
                            .into_iter()
                            .filter_map(|r| match r {
                                FlatStoredReason::Fail(val) | FlatStoredReason::Die(val) => {
                                    Some(val)
                                }
                                FlatStoredReason::Interrupt { .. } => None,
                            })
                            .collect();
                        self.drop_values(cleanup)?;
                        return Err(e);
                    }
                    FlatStoredReason::Fail(self.dup(*v)?)
                }
                FlatReason::Die(v) => {
                    self.admit_ordinary(*v)?;
                    FlatStoredReason::Die(self.dup(*v)?)
                }
                FlatReason::Interrupt { fiber_id } => FlatStoredReason::Interrupt {
                    fiber_id: *fiber_id,
                },
                FlatReason::_Phantom(()) => unreachable!(),
            };
            stored.push(sr);
        }
        if *fuel == 0 {
            let cleanup: Vec<FlatVal> = stored
                .into_iter()
                .filter_map(|r| match r {
                    FlatStoredReason::Fail(v) | FlatStoredReason::Die(v) => Some(v),
                    FlatStoredReason::Interrupt { .. } => None,
                })
                .collect();
            self.drop_values(cleanup)?;
            return Err(Error::OutOfFuel);
        }
        *fuel -= 1;
        let cval = self.alloc_cold(
            OBJ_CAUSE,
            0,
            ColdObject::Cause(FlatCauseData::plain(stored)),
        );
        Ok(FlatCause::from_val_unchecked(cval))
    }

    pub fn cause_reasons(&self, cause: &FlatCause) -> Result<&[FlatStoredReason], Error> {
        let ptr = self.check_ptr(cause.val())?;
        if word0_kind(self.word0(ptr)) != OBJ_CAUSE {
            return Err(Error::ExpectedCause);
        }
        match self.cold_get(word1_aux_id(self.word1(ptr))) {
            Some(ColdObject::Cause(data)) => Ok(&data.reasons),
            _ => Err(Error::ExpectedCause),
        }
    }

    pub fn dup_cause(&mut self, cause: &FlatCause) -> Result<FlatCause, Error> {
        let ptr = self.check_ptr(cause.val())?;
        if word0_kind(self.word0(ptr)) != OBJ_CAUSE {
            return Err(Error::ExpectedCause);
        }
        let duped = self.dup(cause.val())?;
        Ok(FlatCause::from_val_unchecked(duped))
    }

    pub fn cause_from_val(&self, val: FlatVal) -> Result<FlatCause, Error> {
        let ptr = self.check_ptr(val).map_err(|_| Error::ExpectedCause)?;
        if word0_kind(self.word0(ptr)) != OBJ_CAUSE {
            return Err(Error::ExpectedCause);
        }
        Ok(FlatCause::from_val_unchecked(val))
    }

    pub fn dup_cause_id(&mut self, id: FlatId) -> Result<FlatCause, Error> {
        let ptr = self.check_id(id)?;
        if word0_kind(self.word0(ptr)) != OBJ_CAUSE {
            return Err(Error::ExpectedCause);
        }
        let duped = self.dup_id(id)?;
        Ok(FlatCause::from_val_unchecked(duped))
    }

    pub fn drop_cause(&mut self, cause: FlatCause) -> Result<(), Error> {
        self.drop_val(cause.into_val())
    }

    pub fn elect_failure(
        &mut self,
        cause: &FlatCause,
        fuel: &mut u64,
    ) -> Result<Option<FlatCause>, Error> {
        let reasons_len = self.cause_reasons(cause)?.len();
        let cost = (reasons_len as u64).saturating_mul(2);
        if *fuel < cost {
            return Err(Error::OutOfFuel);
        }
        *fuel -= cost;
        let reasons = self.cause_reasons(cause)?;
        let has_die = reasons
            .iter()
            .any(|r| matches!(r, FlatStoredReason::Die(_)));
        let has_fail = reasons
            .iter()
            .any(|r| matches!(r, FlatStoredReason::Fail(_)));
        if !has_die || !has_fail {
            return Ok(None);
        }
        if *fuel < cost {
            return Err(Error::OutOfFuel);
        }
        *fuel -= cost;
        let converted: Vec<FlatReason<'_>> = self
            .cause_reasons(cause)?
            .iter()
            .map(|r| match r {
                FlatStoredReason::Fail(v) | FlatStoredReason::Die(v) => FlatReason::Die(*v),
                FlatStoredReason::Interrupt { fiber_id } => FlatReason::Interrupt {
                    fiber_id: *fiber_id,
                },
            })
            .collect();
        self.cause(&converted, fuel).map(Some)
    }

    pub fn cause_error(&self, cause: &FlatCause) -> Result<Error, Error> {
        let reasons = self.cause_reasons(cause)?;
        if let [FlatStoredReason::Die(v)] = reasons
            && let Ok(ptr) = self.check_ptr(*v)
            && let Some(ColdObject::SpanDefect { spec, .. }) =
                self.cold_get(word1_aux_id(self.word1(ptr)))
        {
            return Ok(spec.legacy_error());
        }
        Ok(Error::UnhandledFailure)
    }

    #[inline]
    pub fn admit_ordinary(&self, val: FlatVal) -> Result<(), Error> {
        if !val.is_ptr() {
            return if val.is_reuse_null() {
                Err(Error::ReuseTokenEscape)
            } else {
                Ok(())
            };
        }
        let ptr = self.check_ptr(val)?;
        let w0 = self.word0(ptr);
        match word0_kind(w0) {
            OBJ_REUSE_TOKEN => Err(Error::ReuseTokenEscape),
            OBJ_RECOVERY => Err(Error::RecoveryEscape),
            OBJ_AGGREGATE => self.admit_ordinary_aggregate(ptr, w0),
            _ => Ok(()),
        }
    }

    #[cold]
    #[inline(never)]
    fn admit_ordinary_aggregate(&self, ptr: u32, w0: u64) -> Result<(), Error> {
        let mut pending = Vec::new();
        let sc = super::layout::word0_slot_count(w0) as usize;
        for i in 0..sc {
            pending.push(FlatVal::from_raw(
                self.words[ptr as usize + HEADER_WORDS + i],
            ));
        }
        if sc == 0
            && let Some(ColdObject::LargeAggregate { fields, .. }) =
                self.cold_get(word1_aux_id(self.word1(ptr)))
        {
            pending.extend(fields.iter().copied());
        }
        while let Some(cur) = pending.pop() {
            if !cur.is_ptr() {
                if cur.is_reuse_null() {
                    return Err(Error::ReuseTokenEscape);
                }
                continue;
            }
            let cptr = self.check_ptr(cur)?;
            let cw0 = self.word0(cptr);
            match word0_kind(cw0) {
                OBJ_REUSE_TOKEN => return Err(Error::ReuseTokenEscape),
                OBJ_RECOVERY => return Err(Error::RecoveryEscape),
                OBJ_AGGREGATE => {
                    let csc = super::layout::word0_slot_count(cw0) as usize;
                    for i in 0..csc {
                        pending.push(FlatVal::from_raw(
                            self.words[cptr as usize + HEADER_WORDS + i],
                        ));
                    }
                    if csc == 0
                        && let Some(ColdObject::LargeAggregate { fields, .. }) =
                            self.cold_get(word1_aux_id(self.word1(cptr)))
                    {
                        pending.extend(fields.iter().copied());
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    pub fn admit_ordinary_slice(&self, vals: &[FlatVal]) -> Result<(), Error> {
        for &v in vals {
            self.admit_ordinary(v)?;
        }
        Ok(())
    }

    pub fn admit_reuse_candidate(&self, val: FlatVal) -> Result<(), Error> {
        if !val.is_ptr() {
            return Ok(());
        }
        let ptr = self.check_ptr(val)?;
        let w0 = self.word0(ptr);
        match word0_kind(w0) {
            OBJ_AGGREGATE => Err(Error::AggregateReuseCandidate),
            OBJ_RECOVERY => Err(Error::RecoveryEscape),
            _ => Ok(()),
        }
    }

    pub fn admit_not_reuse_token(&self, val: FlatVal) -> Result<(), Error> {
        if val.is_reuse_null() {
            return Err(Error::ReuseTokenEscape);
        }
        if val.ptr_word_idx().is_some() {
            let ptr = self.check_ptr(val)?;
            if word0_kind(self.word0(ptr)) == OBJ_REUSE_TOKEN {
                return Err(Error::ReuseTokenEscape);
            }
        }
        Ok(())
    }

    pub fn ensure_owned(&mut self, values: &[FlatVal]) -> Result<(), Error> {
        for &v in values {
            self.admit_not_reuse_token(v)?;
            if v.is_ptr() {
                let _ = self.check_ptr(v)?;
            }
        }
        Ok(())
    }
}

// Unused helper imports check.
const _: fn(memory::CodeId, AsciiState) = |_, _| {};
