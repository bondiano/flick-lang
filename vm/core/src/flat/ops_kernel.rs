//! Kernel-facing `FlatHeap` runtime operations for cells, arenas, causes,
//! defects, and option/result/exit inspection.

use std::mem;

use super::cold::{ColdObject, FlatExitData, FlatStoredReason};
use super::heap::{FlatCause, FlatHeap, FlatId};
use super::interners::{TAG_ERR, TAG_NONE, TAG_OK, TAG_SOME, TAG_TUPLE, TagId};
use super::layout::{
    OBJ_AGGREGATE, OBJ_ARENA, OBJ_CAUSE, OBJ_CELL, OBJ_EXIT, OBJ_LOCAL_ARRAY, OBJ_TAGGED,
    OBJ_VAR_CELL, word0_kind, word1_aux_id,
};
use super::val::FlatVal;
use crate::causes::DefectSpec;
use crate::heap::{Data, Error, ObjectId};

impl FlatHeap {
    pub fn cell_allocate(&mut self, execution: usize, contents: FlatVal) -> (FlatVal, FlatVal) {
        let (_, cell_val) = self.alloc_cell(execution, contents);
        let handle = self.dup(cell_val).expect("dup cell");
        (handle, cell_val)
    }

    pub fn cell_read_val(&mut self, execution: usize, cell: FlatVal) -> Result<FlatVal, Error> {
        let id = FlatId::from_ptr_val(cell).ok_or(Error::ExpectedCell)?;
        self.cell_read(execution, id)
    }

    pub fn cell_write_val(
        &mut self,
        execution: usize,
        cell: FlatVal,
        replacement: FlatVal,
    ) -> Result<FlatVal, Error> {
        let id = FlatId::from_ptr_val(cell).ok_or(Error::ExpectedCell)?;
        let ptr = self.check_id(id)?;
        if word0_kind(self.word0(ptr)) != OBJ_CELL {
            self.drop_val(replacement)?;
            return Err(Error::ExpectedCell);
        }
        let cold_idx = word1_aux_id(self.word1(ptr));
        let Some(ColdObject::Cell {
            execution: ex,
            contents,
        }) = self.cold_get_mut(cold_idx)
        else {
            self.drop_val(replacement)?;
            return Err(Error::ExpectedCell);
        };
        if *ex != execution {
            self.drop_val(replacement)?;
            return Err(Error::ForeignCell);
        }
        contents.replace(replacement).ok_or(Error::ClosedCell)
    }

    pub fn cell_same(&self, execution: usize, l: FlatVal, r: FlatVal) -> Result<bool, Error> {
        let lid = FlatId::from_ptr_val(l).ok_or(Error::ExpectedCell)?;
        let rid = FlatId::from_ptr_val(r).ok_or(Error::ExpectedCell)?;
        for id in [lid, rid] {
            let ptr = self.check_id(id)?;
            if word0_kind(self.word0(ptr)) != OBJ_CELL {
                return Err(Error::ExpectedCell);
            }
            match self.cold_get(word1_aux_id(self.word1(ptr))) {
                Some(ColdObject::Cell {
                    execution: ex,
                    contents: Some(_),
                }) if *ex == execution => {}
                Some(ColdObject::Cell { execution: ex, .. }) if *ex != execution => {
                    return Err(Error::ForeignCell);
                }
                _ => return Err(Error::ClosedCell),
            }
        }
        Ok(lid == rid)
    }

    pub fn apply_modify_pair(
        &mut self,
        execution: usize,
        cell_id: FlatId,
        pair_val: FlatVal,
    ) -> Result<FlatVal, Error> {
        let Ok((tag, ord, len)) = self.tagged_info(pair_val) else {
            let _ = self.drop_val(pair_val);
            return Err(Error::ExpectedModifyPair);
        };
        if tag != TAG_TUPLE || ord != 2 || len != 2 {
            let _ = self.drop_val(pair_val);
            return Err(Error::ExpectedModifyPair);
        }
        let result = match self.project(pair_val, 0) {
            Ok(v) => v,
            Err(err) => {
                let _ = self.drop_val(pair_val);
                return Err(err);
            }
        };
        let replacement = match self.project(pair_val, 1) {
            Ok(v) => v,
            Err(err) => {
                let _ = self.drop_values(vec![result, pair_val]);
                return Err(err);
            }
        };
        let old = match self.cell_write_val(execution, cell_id.to_ptr_val(), replacement) {
            Ok(old) => old,
            Err(err) => {
                let _ = self.drop_values(vec![result, pair_val]);
                return Err(err);
            }
        };
        self.drop_values(vec![old, pair_val])?;
        Ok(result)
    }

    pub fn detach_cell(
        &mut self,
        root: FlatVal,
        detached: &mut Vec<FlatVal>,
    ) -> Result<bool, Error> {
        let ptr = self.check_ptr(root)?;
        let kind = word0_kind(self.word0(ptr));
        if kind == OBJ_CELL {
            let cold_idx = word1_aux_id(self.word1(ptr));
            let Some(ColdObject::Cell { contents, .. }) = self.cold_get_mut(cold_idx) else {
                return Err(Error::ExpectedCell);
            };
            return if let Some(val) = contents.take() {
                detached.push(val);
                Ok(true)
            } else {
                Ok(false)
            };
        }
        if kind == OBJ_ARENA {
            return self.arena_close(root, detached).map(|()| false);
        }
        if kind == OBJ_LOCAL_ARRAY {
            let cold_idx = word1_aux_id(self.word1(ptr));
            let Some(ColdObject::LocalArray { fields, .. }) = self.cold_get_mut(cold_idx) else {
                return Err(Error::ExpectedCell);
            };
            if fields.is_empty() {
                return Ok(false);
            }
            detached.extend(mem::take(fields));
            return Ok(true);
        }
        Err(Error::ExpectedCell)
    }

    pub fn detach_var(&mut self, root: FlatVal, detached: &mut Vec<FlatVal>) -> Result<(), Error> {
        let Ok(ptr) = self.check_ptr(root) else {
            return Ok(());
        };
        if word0_kind(self.word0(ptr)) == OBJ_VAR_CELL {
            let slot = self.slot(ptr, 0);
            if slot != FlatVal::UNIT {
                self.set_slot(ptr, 0, FlatVal::UNIT);
                detached.push(slot);
            }
        }
        Ok(())
    }

    pub fn arena_make(&mut self, execution: usize) -> (FlatId, FlatVal, FlatVal) {
        let (id, root) = self.alloc_arena(execution);
        let handle = self.dup(root).expect("dup arena");
        (id, handle, root)
    }

    pub fn arena_push(
        &mut self,
        execution: usize,
        arena_val: FlatVal,
        item: FlatVal,
    ) -> Result<FlatVal, Result<DefectSpec, Error>> {
        let Some(id) = FlatId::from_ptr_val(arena_val) else {
            let _ = self.drop_val(item);
            return Err(Err(Error::ExpectedArena));
        };
        let Ok(ptr) = self.check_id(id) else {
            let _ = self.drop_val(item);
            return Err(Ok(DefectSpec::arena_closed()));
        };
        if word0_kind(self.word0(ptr)) != OBJ_ARENA {
            let _ = self.drop_val(item);
            return Err(Err(Error::ExpectedArena));
        }
        let cold_idx = word1_aux_id(self.word1(ptr));
        let ColdObject::Arena {
            execution: ex,
            contents,
            ..
        } = self
            .cold_get_mut(cold_idx)
            .ok_or(Ok(DefectSpec::arena_closed()))?
        else {
            let _ = self.drop_val(item);
            return Err(Ok(DefectSpec::arena_closed()));
        };
        if *ex != execution {
            let _ = self.drop_val(item);
            return Err(Err(Error::ForeignArena));
        }
        let index = contents.len();
        contents.push(item);
        Ok(self.alloc_arena_view(id, execution, index))
    }

    pub fn arena_get_slot(
        &mut self,
        execution: usize,
        view_val: FlatVal,
    ) -> Result<FlatVal, Result<DefectSpec, Error>> {
        let view = self.get_arena_view(view_val).map_err(Err)?.clone();
        if view.execution != execution {
            return Err(Err(Error::ForeignArena));
        }
        if view.closed {
            return Err(Ok(DefectSpec::arena_closed()));
        }
        let Ok(ptr) = self.check_id(view.arena) else {
            return Err(Ok(DefectSpec::arena_closed()));
        };
        if word0_kind(self.word0(ptr)) != OBJ_ARENA {
            return Err(Ok(DefectSpec::arena_closed()));
        }
        let item = match self.cold_get(word1_aux_id(self.word1(ptr))) {
            Some(ColdObject::Arena {
                execution: ex,
                contents,
                ..
            }) => {
                if *ex != execution {
                    return Err(Err(Error::ForeignArena));
                }
                *contents
                    .get(view.index)
                    .ok_or(Err(Error::MissingArenaSlot(view.index)))?
            }
            _ => return Err(Ok(DefectSpec::arena_closed())),
        };
        self.dup(item).map_err(Err)
    }

    pub fn arena_close(
        &mut self,
        arena_root: FlatVal,
        detached: &mut Vec<FlatVal>,
    ) -> Result<(), Error> {
        let ptr = self.check_ptr(arena_root)?;
        if word0_kind(self.word0(ptr)) != OBJ_ARENA {
            return Err(Error::ExpectedArena);
        }
        let cold_idx = word1_aux_id(self.word1(ptr));
        for av in &mut self.arena_views {
            if av.arena.word_idx == ptr {
                av.closed = true;
            }
        }
        if let Some(ColdObject::Arena {
            contents, block, ..
        }) = self.cold_get_mut(cold_idx)
        {
            *block = None;
            detached.extend(mem::take(contents));
            Ok(())
        } else {
            Err(Error::ExpectedArena)
        }
    }

    pub fn extract_opt(&mut self, opt: FlatVal) -> Result<Option<FlatVal>, Error> {
        let Ok((tag, _, len)) = self.tagged_info(opt) else {
            self.drop_val(opt)?;
            return Err(Error::ExpectedOption);
        };
        let res = if tag == TAG_NONE {
            None
        } else if tag == TAG_SOME && len == 1 {
            Some(self.project(opt, 0)?)
        } else {
            self.drop_val(opt)?;
            return Err(Error::ExpectedOption);
        };
        self.drop_val(opt)?;
        Ok(res)
    }

    pub fn unpack_result(&mut self, val: FlatVal) -> Result<Result<FlatVal, FlatVal>, Error> {
        let Ok((tag, ord, len)) = self.tagged_info(val) else {
            return Err(Error::ExpectedResult);
        };
        if ord != 1 || len != 1 || (tag != TAG_OK && tag != TAG_ERR) {
            return Err(Error::ExpectedResult);
        }
        let payload = self.project(val, 0)?;
        if tag == TAG_ERR {
            Ok(Err(payload))
        } else {
            Ok(Ok(payload))
        }
    }

    pub fn extract_exit(&mut self, val: FlatVal) -> Result<FlatExitData, Error> {
        let Ok(ptr) = self.check_ptr(val) else {
            self.drop_val(val)?;
            return Err(Error::ExpectedExit);
        };
        if word0_kind(self.word0(ptr)) != OBJ_EXIT {
            self.drop_val(val)?;
            return Err(Error::ExpectedExit);
        }
        let Some(ColdObject::Exit(ex)) = self.cold_get(word1_aux_id(self.word1(ptr))) else {
            self.drop_val(val)?;
            return Err(Error::ExpectedExit);
        };
        let ex = *ex;
        let out = match ex {
            FlatExitData::Success(v) => FlatExitData::Success(self.dup(v)?),
            FlatExitData::Failure(v) => FlatExitData::Failure(self.dup(v)?),
        };
        self.drop_val(val)?;
        Ok(out)
    }

    pub fn first_defect_message(&self, cause_id: FlatId) -> Result<Option<String>, Error> {
        let ptr = self.check_id(cause_id)?;
        if word0_kind(self.word0(ptr)) != OBJ_CAUSE {
            return Err(Error::ExpectedCause);
        }
        let Some(ColdObject::Cause(data)) = self.cold_get(word1_aux_id(self.word1(ptr))) else {
            return Err(Error::ExpectedCause);
        };
        for r in &data.reasons {
            if let FlatStoredReason::Die(v) = r {
                if let Ok(dptr) = self.check_ptr(*v) {
                    match word0_kind(self.word0(dptr)) {
                        OBJ_TAGGED | OBJ_AGGREGATE => {
                            let tag = TagId::from_raw(word1_aux_id(self.word1(dptr)));
                            let s = tag.as_str();
                            return Ok(Some(s.rsplit('.').next().unwrap_or(s).to_owned()));
                        }
                        _ => match self.cold_get(word1_aux_id(self.word1(dptr))) {
                            Some(ColdObject::SpanDefect { spec, .. }) => {
                                return Ok(Some(spec.message()));
                            }
                            Some(ColdObject::String { text, .. }) => {
                                return Ok(Some(text.clone()));
                            }
                            Some(ColdObject::Leaf(d)) => {
                                if let Data::Defect(spec) = &**d {
                                    return Ok(Some(spec.message()));
                                }
                            }
                            _ => {}
                        },
                    }
                }
                return Ok(Some("unexpected defect".to_owned()));
            }
        }
        Ok(None)
    }

    pub fn raised_defect(&self, cause: &FlatCause) -> Result<Option<bool>, Error> {
        let reasons = self.cause_reasons(cause)?;
        let has = |defect: bool| {
            reasons.iter().any(|r| match r {
                FlatStoredReason::Die(_) => defect,
                FlatStoredReason::Fail(_) => !defect,
                FlatStoredReason::Interrupt { .. } => false,
            })
        };
        Ok(if has(true) {
            Some(true)
        } else {
            has(false).then_some(false)
        })
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "FlatHeap identities fit target pointer width"
    )]
    pub fn debug_object_id(&self, id: FlatId) -> ObjectId {
        ObjectId::from_raw(
            self.identity as usize,
            id.word_idx as usize,
            id.gen14 as usize,
        )
    }
}
