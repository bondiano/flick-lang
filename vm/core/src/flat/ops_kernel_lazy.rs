//! Kernel-facing `FlatHeap` runtime operations for lazy thunks, sequences,
//! and iterators.

use std::mem;

use flick_core::ir::memory::CodeId;

use super::cold::{ColdObject, FlatIteratorState, FlatLazyState, FlatSeqData};
use super::heap::{FlatCause, FlatHeap, FlatId};
use super::layout::{OBJ_LAZY, OBJ_LIST_ITER, OBJ_SEQ, word0_kind, word1_aux_id};
use super::val::FlatVal;
use crate::heap::Error;

#[derive(Debug)]
pub enum FlatLazyStep {
    Return(FlatVal),
    FailCause(FlatCause),
    Wait,
    Start(FlatVal),
}

#[derive(Clone, Debug)]
pub enum FlatSeqKind {
    ListBacking(FlatVal),
    Generator { code: CodeId, limit: Option<usize> },
}

#[derive(Clone, Debug)]
pub enum FlatSeqNext {
    Element(FlatVal),
    Exhausted,
    DriveGenerator(usize),
}

#[derive(Clone, Debug)]
pub enum FlatListIterBranch {
    Element(Option<FlatVal>),
    Exhausted,
    Fallback,
}

enum RawLazyTransition {
    DupVal(FlatVal),
    DupCause(FlatVal),
    Wait,
    StartDup(FlatVal),
    StartMove(FlatVal),
}

impl FlatHeap {
    pub fn force_lazy_step(
        &mut self,
        execution: usize,
        handle_val: FlatVal,
        active: usize,
        has_reset_frame: bool,
    ) -> Result<(FlatId, usize, FlatLazyStep), Error> {
        let id = FlatId::from_ptr_val(handle_val).ok_or(Error::ExpectedLazy)?;
        let ptr = self.check_id(id)?;
        if word0_kind(self.word0(ptr)) != OBJ_LAZY {
            return Err(Error::ExpectedLazy);
        }
        let cold_idx = word1_aux_id(self.word1(ptr));
        let (lazy_exec, transition) = {
            let Some(ColdObject::Lazy {
                execution: ex,
                local_owner,
                state,
            }) = self.cold_get_mut(cold_idx)
            else {
                return Err(Error::ExpectedLazy);
            };
            if *ex != execution {
                return Err(Error::ForeignLazy);
            }
            let lexec = *ex;
            let lowner = *local_owner;
            let raw = match state {
                Some(FlatLazyState::DoneOk(v)) => RawLazyTransition::DupVal(*v),
                Some(FlatLazyState::DoneCause(c)) => RawLazyTransition::DupCause(*c),
                Some(FlatLazyState::Running { owner, .. }) => {
                    if *owner == active {
                        return Err(Error::LazyCycle);
                    }
                    RawLazyTransition::Wait
                }
                Some(FlatLazyState::RunningLocal { .. }) => return Err(Error::LazyCycle),
                Some(FlatLazyState::Pending(_)) => {
                    let Some(FlatLazyState::Pending(task)) = state.take() else {
                        unreachable!()
                    };
                    if let Some(creator) = lowner {
                        if active != creator || has_reset_frame {
                            *state = Some(FlatLazyState::RunningLocal { task: Some(task) });
                            RawLazyTransition::StartDup(task)
                        } else {
                            *state = Some(FlatLazyState::RunningLocal { task: None });
                            RawLazyTransition::StartMove(task)
                        }
                    } else {
                        *state = Some(FlatLazyState::Running {
                            task,
                            owner: active,
                        });
                        RawLazyTransition::StartDup(task)
                    }
                }
                None => return Err(Error::ClosedLazy),
            };
            (lexec, raw)
        };
        let step = match transition {
            RawLazyTransition::DupVal(v) => FlatLazyStep::Return(self.dup(v)?),
            RawLazyTransition::DupCause(c) => {
                let d = self.dup(c)?;
                FlatLazyStep::FailCause(FlatCause::from_val_unchecked(d))
            }
            RawLazyTransition::Wait => FlatLazyStep::Wait,
            RawLazyTransition::StartDup(t) => FlatLazyStep::Start(self.dup(t)?),
            RawLazyTransition::StartMove(t) => FlatLazyStep::Start(t),
        };
        Ok((id, lazy_exec, step))
    }

    pub fn complete_lazy_ok(
        &mut self,
        execution: usize,
        lazy_id: FlatId,
        cached: FlatVal,
    ) -> Result<Option<FlatVal>, Error> {
        let ptr = self.check_id(lazy_id)?;
        let cold_idx = word1_aux_id(self.word1(ptr));
        let Some(ColdObject::Lazy {
            execution: ex,
            state,
            ..
        }) = self.cold_get_mut(cold_idx)
        else {
            self.drop_val(cached)?;
            return Err(Error::ExpectedLazy);
        };
        if *ex != execution {
            self.drop_val(cached)?;
            return Err(Error::ForeignLazy);
        }
        let prev = state.replace(FlatLazyState::DoneOk(cached));
        Ok(match prev {
            Some(
                FlatLazyState::Running { task, .. }
                | FlatLazyState::RunningLocal { task: Some(task) },
            ) => Some(task),
            _ => None,
        })
    }

    pub fn complete_lazy_cause(
        &mut self,
        execution: usize,
        lazy_id: FlatId,
        cause: FlatCause,
    ) -> Result<Option<FlatVal>, Error> {
        let ptr = self.check_id(lazy_id)?;
        let cold_idx = word1_aux_id(self.word1(ptr));
        let Some(ColdObject::Lazy {
            execution: ex,
            state,
            ..
        }) = self.cold_get_mut(cold_idx)
        else {
            self.drop_cause(cause)?;
            return Err(Error::ExpectedLazy);
        };
        if *ex != execution {
            self.drop_cause(cause)?;
            return Err(Error::ForeignLazy);
        }
        let prev = state.replace(FlatLazyState::DoneCause(cause.into_val()));
        Ok(match prev {
            Some(
                FlatLazyState::Running { task, .. }
                | FlatLazyState::RunningLocal { task: Some(task) },
            ) => Some(task),
            _ => None,
        })
    }

    pub fn handoff_lazy(
        &mut self,
        execution: usize,
        lazy_id: FlatId,
        next_fiber: usize,
    ) -> Result<Option<(usize, FlatVal)>, Error> {
        let ptr = self.check_id(lazy_id)?;
        let cold_idx = word1_aux_id(self.word1(ptr));
        let Some(ColdObject::Lazy {
            execution: ex,
            state,
            ..
        }) = self.cold_get_mut(cold_idx)
        else {
            return Err(Error::ExpectedLazy);
        };
        if *ex != execution {
            return Err(Error::ForeignLazy);
        }
        let lexec = *ex;
        let task = if let Some(FlatLazyState::Running { task, owner }) = state {
            *owner = next_fiber;
            Some(*task)
        } else {
            None
        };
        Ok(match task {
            Some(t) => Some((lexec, self.dup(t)?)),
            None => None,
        })
    }

    pub fn reset_lazy_pending(&mut self, execution: usize, lazy_id: FlatId) -> Result<(), Error> {
        let ptr = self.check_id(lazy_id)?;
        let cold_idx = word1_aux_id(self.word1(ptr));
        let Some(ColdObject::Lazy {
            execution: ex,
            state,
            ..
        }) = self.cold_get_mut(cold_idx)
        else {
            return Err(Error::ExpectedLazy);
        };
        if *ex != execution {
            return Err(Error::ForeignLazy);
        }
        if let Some(
            FlatLazyState::Running { task, .. } | FlatLazyState::RunningLocal { task: Some(task) },
        ) = state.take()
        {
            *state = Some(FlatLazyState::Pending(task));
        }
        Ok(())
    }

    pub fn detach_lazy(&mut self, root: FlatVal, detached: &mut Vec<FlatVal>) -> Result<(), Error> {
        let ptr = self.check_ptr(root)?;
        if word0_kind(self.word0(ptr)) != OBJ_LAZY {
            return Err(Error::ExpectedLazy);
        }
        let cold_idx = word1_aux_id(self.word1(ptr));
        if let Some(ColdObject::Lazy { state, .. }) = self.cold_get_mut(cold_idx)
            && let Some(prev) = state.take()
        {
            match prev {
                FlatLazyState::Pending(v)
                | FlatLazyState::Running { task: v, .. }
                | FlatLazyState::RunningLocal { task: Some(v) }
                | FlatLazyState::DoneOk(v)
                | FlatLazyState::DoneCause(v) => detached.push(v),
                FlatLazyState::RunningLocal { task: None } => {}
            }
        }
        Ok(())
    }

    pub fn alloc_seq(&mut self, data: FlatSeqData) -> FlatVal {
        self.alloc_cold(OBJ_SEQ, 0, ColdObject::Seq(data))
    }

    pub fn inspect_seq(&mut self, execution: usize, source: FlatVal) -> Result<FlatSeqKind, Error> {
        enum RawSeq {
            List(FlatVal),
            Gen(CodeId, Option<usize>),
        }
        if self.list_view(source).is_ok() {
            return Ok(FlatSeqKind::ListBacking(self.dup(source)?));
        }
        let ptr = self.check_ptr(source).map_err(|_| Error::ExpectedSeq)?;
        if word0_kind(self.word0(ptr)) != OBJ_SEQ {
            return Err(Error::ExpectedSeq);
        }
        let raw = match self.cold_get(word1_aux_id(self.word1(ptr))) {
            Some(ColdObject::Seq(FlatSeqData::FromList(list))) => RawSeq::List(*list),
            Some(ColdObject::Seq(FlatSeqData::Generator {
                execution: ex,
                code,
                limit,
                ..
            })) => {
                if *ex != execution {
                    return Err(Error::ForeignSeq);
                }
                RawSeq::Gen(*code, *limit)
            }
            _ => return Err(Error::ExpectedSeq),
        };
        Ok(match raw {
            RawSeq::List(inner) => FlatSeqKind::ListBacking(self.dup(inner)?),
            RawSeq::Gen(code, limit) => FlatSeqKind::Generator { code, limit },
        })
    }

    pub fn advance_iter(
        &mut self,
        execution: usize,
        iter_val: FlatVal,
    ) -> Result<FlatSeqNext, Error> {
        enum Step {
            Project(FlatVal, usize),
            Gen(usize),
            Done,
        }
        let ptr = self
            .check_ptr(iter_val)
            .map_err(|_| Error::ExpectedIterator)?;
        if word0_kind(self.word0(ptr)) != OBJ_LIST_ITER {
            return Err(Error::ExpectedIterator);
        }
        let cold_idx = word1_aux_id(self.word1(ptr));
        let step = match self.cold_get_mut(cold_idx) {
            Some(ColdObject::Iterator {
                execution: ex,
                state,
            }) => {
                if *ex != execution {
                    return Err(Error::ForeignIterator);
                }
                match state {
                    FlatIteratorState::List { backing, next, end } => {
                        if *next < *end {
                            let idx = *next;
                            *next += 1;
                            Step::Project(*backing, idx)
                        } else {
                            Step::Done
                        }
                    }
                    FlatIteratorState::Generator { id } => Step::Gen(*id),
                    FlatIteratorState::Exhausted => Step::Done,
                }
            }
            _ => return Err(Error::ExpectedIterator),
        };
        Ok(match step {
            Step::Project(backing, idx) => FlatSeqNext::Element(self.project(backing, idx)?),
            Step::Gen(id) => FlatSeqNext::DriveGenerator(id),
            Step::Done => FlatSeqNext::Exhausted,
        })
    }

    /// Fast-path list-iterator step for `Instr::SeqNextBranch` (`#2112`):
    /// advances in place without allocating an `Option` (and without touching
    /// element refcounts when `!need_elem`), returning `Fallback` untouched for
    /// generators, foreign executions, or non-iterators.
    pub fn advance_list_iter_branch(
        &mut self,
        execution: usize,
        iter_val: FlatVal,
        need_elem: bool,
    ) -> Result<FlatListIterBranch, Error> {
        let Ok(ptr) = self.check_ptr(iter_val) else {
            return Ok(FlatListIterBranch::Fallback);
        };
        if word0_kind(self.word0(ptr)) != OBJ_LIST_ITER {
            return Ok(FlatListIterBranch::Fallback);
        }
        let cold_idx = word1_aux_id(self.word1(ptr));
        let proj = match self.cold_get_mut(cold_idx) {
            Some(ColdObject::Iterator {
                execution: ex,
                state,
            }) if *ex == execution => match state {
                FlatIteratorState::List { backing, next, end } => {
                    if *next < *end {
                        let idx = *next;
                        *next += 1;
                        if need_elem {
                            Some((*backing, idx))
                        } else {
                            return Ok(FlatListIterBranch::Element(None));
                        }
                    } else {
                        return Ok(FlatListIterBranch::Exhausted);
                    }
                }
                FlatIteratorState::Exhausted => return Ok(FlatListIterBranch::Exhausted),
                FlatIteratorState::Generator { .. } => return Ok(FlatListIterBranch::Fallback),
            },
            _ => return Ok(FlatListIterBranch::Fallback),
        };
        let (backing, idx) = proj.expect("checked project");
        Ok(FlatListIterBranch::Element(Some(
            self.project(backing, idx)?,
        )))
    }

    pub fn close_iter(&mut self, execution: usize, iter_val: FlatVal) -> Result<(), Error> {
        let ptr = self
            .check_ptr(iter_val)
            .map_err(|_| Error::ExpectedIterator)?;
        if word0_kind(self.word0(ptr)) != OBJ_LIST_ITER {
            return Err(Error::ExpectedIterator);
        }
        let cold_idx = word1_aux_id(self.word1(ptr));
        let old = match self.cold_get_mut(cold_idx) {
            Some(ColdObject::Iterator {
                execution: ex,
                state,
            }) => {
                if *ex != execution {
                    return Err(Error::ForeignIterator);
                }
                mem::replace(state, FlatIteratorState::Exhausted)
            }
            _ => return Err(Error::ExpectedIterator),
        };
        if let FlatIteratorState::List { backing, .. } = old {
            self.drop_val(backing)?;
        }
        Ok(())
    }

    pub fn detach_iter(&mut self, root: FlatVal) -> Option<usize> {
        let Ok(ptr) = self.check_ptr(root) else {
            return None;
        };
        if word0_kind(self.word0(ptr)) != OBJ_LIST_ITER {
            return None;
        }
        let cold_idx = word1_aux_id(self.word1(ptr));
        let Some(ColdObject::Iterator { state, .. }) = self.cold_get_mut(cold_idx) else {
            return None;
        };
        let prev = mem::replace(state, FlatIteratorState::Exhausted);
        match prev {
            FlatIteratorState::List { backing, .. } => {
                let _ = self.drop_val(backing);
                None
            }
            FlatIteratorState::Generator { id } => Some(id),
            FlatIteratorState::Exhausted => None,
        }
    }
}
