//! Closure metadata inspection and in-place normalization for Engine sessions
//! on [`super::FlatHeap`].

use std::sync::Arc;

use flick_core::ir::memory::CodeId;

use super::cold::ColdObject;
use super::heap::{FlatHeap, FlatId};
use super::layout::{
    HEADER_WORDS, OBJ_CLOSURE, OBJ_FLAG_COLD_PAYLOAD, inline_slots, pack_word0, pack_word1,
    word0_flags, word0_kind, word0_refcount, word0_slot_count, word1_aux_id, word1_cap_words,
    word1_meta,
};
use super::val::FlatVal;
use crate::heap::Error;

impl FlatHeap {
    pub fn set_reuse_enabled(&mut self, enabled: bool) {
        self.reuse_enabled = enabled;
    }

    #[must_use]
    pub const fn is_reuse_enabled(&self) -> bool {
        self.reuse_enabled
    }

    pub fn set_ir_codes(&mut self, codes: &[CodeId]) {
        self.ir_codes = Arc::from(codes);
    }

    pub fn set_execution(&mut self, execution: usize) {
        self.execution = execution;
    }

    #[must_use]
    pub const fn execution(&self) -> usize {
        self.execution
    }

    #[must_use]
    pub fn ir_code_for_idx(&self, code_idx: u32) -> CodeId {
        self.ir_codes
            .get(code_idx as usize)
            .copied()
            .unwrap_or(code_idx)
    }

    /// Allocates an inline or cold closure.
    pub fn alloc_closure(
        &mut self,
        execution: usize,
        code: CodeId,
        captures: &[FlatVal],
    ) -> FlatVal {
        if let Some(sc) = inline_slots(captures.len())
            && let Ok(exec16) = u16::try_from(execution)
        {
            let val = self.alloc_inline_header(
                OBJ_CLOSURE,
                0,
                sc,
                code,
                HEADER_WORDS + sc as usize,
                exec16,
            );
            let ptr = val.ptr_word_idx().expect("inline closure ptr");
            for (i, &c) in captures.iter().enumerate() {
                self.words[ptr as usize + HEADER_WORDS + i] = c.raw();
            }
            return val;
        }
        self.alloc_cold(
            OBJ_CLOSURE,
            OBJ_FLAG_COLD_PAYLOAD,
            ColdObject::LargeClosure {
                execution,
                code,
                captures: captures.to_vec(),
            },
        )
    }

    #[inline]
    fn id_at_ptr(&self, ptr: u32) -> FlatId {
        FlatId::from_ptr_val(self.ptr_val_at(ptr)).expect("closure id")
    }

    pub fn closure_meta(&self, val: FlatVal) -> Result<(usize, CodeId), Error> {
        let ptr = self.check_ptr(val).map_err(|_| Error::ExpectedClosure)?;
        let w0 = self.word0(ptr);
        if word0_kind(w0) != OBJ_CLOSURE {
            return Err(Error::ExpectedClosure);
        }
        let w1 = self.word1(ptr);
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0 {
            match self.cold_get(word1_aux_id(w1)) {
                Some(ColdObject::LargeClosure {
                    execution, code, ..
                }) => Ok((*execution, *code)),
                _ => Err(Error::ExpectedClosure),
            }
        } else {
            Ok((word1_meta(w1) as usize, word1_aux_id(w1)))
        }
    }

    /// Returns `(execution, code, capture_count)` when `val` is a heap `OBJ_CLOSURE`.
    #[must_use]
    pub fn closure_info(&self, val: FlatVal) -> Option<(usize, CodeId, usize)> {
        let ptr = self.check_ptr(val).ok()?;
        let w0 = self.word0(ptr);
        if word0_kind(w0) != OBJ_CLOSURE {
            return None;
        }
        let w1 = self.word1(ptr);
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0 {
            match self.cold_get(word1_aux_id(w1)) {
                Some(ColdObject::LargeClosure {
                    execution,
                    code,
                    captures,
                }) => Some((*execution, *code, captures.len())),
                _ => None,
            }
        } else {
            Some((
                word1_meta(w1) as usize,
                word1_aux_id(w1),
                word0_slot_count(w0) as usize,
            ))
        }
    }

    /// Checks the identity of the only capture without cloning the environment.
    #[must_use]
    pub fn captures_only(&self, closure: FlatVal, value: FlatVal) -> bool {
        let Ok(ptr) = self.check_ptr(closure) else {
            return false;
        };
        let w0 = self.word0(ptr);
        if word0_kind(w0) != OBJ_CLOSURE {
            return false;
        }
        if word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD != 0 {
            return matches!(self.cold_get(word1_aux_id(self.word1(ptr))),
                Some(ColdObject::LargeClosure { captures, .. }) if captures.as_slice() == [value]);
        }
        word0_slot_count(w0) == 1 && self.slot(ptr, 0) == value
    }

    /// Returns a cloned vector of unowned capture [`FlatVal`]s when `val` is a heap `OBJ_CLOSURE`.
    #[must_use]
    pub fn closure_captures(&self, val: FlatVal) -> Option<Vec<FlatVal>> {
        let ptr = self.check_ptr(val).ok()?;
        let w0 = self.word0(ptr);
        if word0_kind(w0) != OBJ_CLOSURE {
            return None;
        }
        let w1 = self.word1(ptr);
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0 {
            match self.cold_get(word1_aux_id(w1)) {
                Some(ColdObject::LargeClosure { captures, .. }) => Some(captures.clone()),
                _ => None,
            }
        } else {
            let sc = word0_slot_count(w0) as usize;
            let base = ptr as usize + HEADER_WORDS;
            Some(
                self.words[base..base + sc]
                    .iter()
                    .map(|&bits| FlatVal::from_raw(bits))
                    .collect(),
            )
        }
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "FlatHeap word offsets fit u32"
    )]
    pub fn closure_ids_matching(
        &self,
        mut pred: impl FnMut(CodeId) -> bool,
    ) -> Vec<(FlatId, CodeId)> {
        let mut out = Vec::new();
        let mut ptr = 1usize;
        while ptr < self.words.len() {
            let w0 = self.words[ptr];
            let w1 = self.words[ptr + 1];
            let cap = Self::block_cap_words(w0, w1).max(HEADER_WORDS);
            if word0_refcount(w0) > 0 && word0_kind(w0) == OBJ_CLOSURE {
                let code = if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0 {
                    match self.cold_get(word1_aux_id(w1)) {
                        Some(ColdObject::LargeClosure { code, .. }) => Some(*code),
                        _ => None,
                    }
                } else {
                    Some(word1_aux_id(w1))
                };
                if let Some(c) = code
                    && pred(c)
                {
                    out.push((self.id_at_ptr(ptr as u32), c));
                }
            }
            ptr += cap;
        }
        out
    }

    pub fn closure_parts_by_id(&self, id: FlatId) -> Result<(usize, CodeId, Vec<FlatVal>), Error> {
        let ptr = self.check_id(id).map_err(|_| Error::ExpectedClosure)?;
        let w0 = self.word0(ptr);
        if word0_kind(w0) != OBJ_CLOSURE {
            return Err(Error::ExpectedClosure);
        }
        let w1 = self.word1(ptr);
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0 {
            match self.cold_get(word1_aux_id(w1)) {
                Some(ColdObject::LargeClosure {
                    execution,
                    code,
                    captures,
                }) => Ok((*execution, *code, captures.clone())),
                _ => Err(Error::ExpectedClosure),
            }
        } else {
            let sc = word0_slot_count(w0) as usize;
            let base = ptr as usize + HEADER_WORDS;
            let raw = &self.words[base..base + sc];
            Ok((
                word1_meta(w1) as usize,
                word1_aux_id(w1),
                raw.iter().map(|&bits| FlatVal::from_raw(bits)).collect(),
            ))
        }
    }

    pub fn replace_closure(
        &mut self,
        id: FlatId,
        execution: usize,
        code: CodeId,
        new_caps: Vec<FlatVal>,
    ) -> Result<(), Error> {
        let ptr = self.check_id(id).map_err(|_| Error::ExpectedClosure)?;
        let w0 = self.word0(ptr);
        if word0_kind(w0) != OBJ_CLOSURE {
            self.drop_values(new_caps)?;
            return Err(Error::ExpectedClosure);
        }
        let w1 = self.word1(ptr);
        let rc = word0_refcount(w0);
        let cap_words = word1_cap_words(w1);
        let mut old_caps = Vec::new();
        if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0 {
            let cold_idx = word1_aux_id(w1);
            let old_bytes = self.cold_get(cold_idx).map_or(0, ColdObject::byte_size);
            if let Some(ColdObject::LargeClosure { captures, .. }) =
                self.cold.get_mut(cold_idx as usize).and_then(Option::take)
            {
                old_caps = captures;
            }
            let obj = ColdObject::LargeClosure {
                execution,
                code,
                captures: new_caps,
            };
            let new_bytes = obj.byte_size();
            self.sub_live_bytes(old_bytes);
            self.add_live_bytes(new_bytes);
            self.cold[cold_idx as usize] = Some(obj);
        } else {
            let old_sc = word0_slot_count(w0) as usize;
            let base = ptr as usize + HEADER_WORDS;
            old_caps.extend((0..old_sc).map(|i| FlatVal::from_raw(self.words[base + i])));
            let max_inline = cap_words.saturating_sub(HEADER_WORDS);
            if new_caps.len() <= max_inline
                && let Ok(sc) = u16::try_from(new_caps.len())
                && let Ok(exec16) = u16::try_from(execution)
            {
                self.words[ptr as usize] = pack_word0(OBJ_CLOSURE, 0, sc, rc);
                self.words[ptr as usize + 1] = pack_word1(code, cap_words, exec16);
                for (i, v) in new_caps.into_iter().enumerate() {
                    self.words[base + i] = v.raw();
                }
            } else {
                let obj = ColdObject::LargeClosure {
                    execution,
                    code,
                    captures: new_caps,
                };
                let extra = obj.byte_size();
                let cold_idx = self.push_cold(obj);
                self.words[ptr as usize] = pack_word0(OBJ_CLOSURE, OBJ_FLAG_COLD_PAYLOAD, 0, rc);
                self.words[ptr as usize + 1] = pack_word1(cold_idx, cap_words, 0);
                self.add_live_bytes(extra);
            }
        }
        self.drop_values(old_caps)
    }
}
