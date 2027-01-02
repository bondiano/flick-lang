//! The failure of a `tail` arm on its way to the handler the arm belongs to.
//!
//! An operation called in a child fiber runs its arm there, and the handler is
//! in a parent. The failure travels as the error of a `Fail` that names the
//! handler, through the join, and no recovery on the way takes it for an error
//! of the code it passes.

use crate::causes::{CauseData, CauseToken, StoredReason};
use crate::flat::cold::{ColdObject, FlatCauseData, FlatStoredReason};
use crate::flat::layout::{OBJ_CAUSE, OBJ_COLD, word0_kind, word1_aux_id};
use crate::flat::{FlatCause, FlatHeap, FlatVal};
use crate::heap::{Data, Error, Heap, Value};

impl Heap {
    /// The failure `cause` of an arm, sent to `handler`.
    pub fn signal_cause(&mut self, handler: usize, cause: CauseToken) -> CauseToken {
        let cause = cause.into_value();
        let signal = self.allocate(Data::HandlerSignal { handler, cause });
        let sent = self.allocate(Data::Cause(CauseData::plain(vec![StoredReason::Fail(
            signal,
        )])));
        CauseToken::from_cause_value(self, sent).expect("a fresh cause")
    }

    /// The handler `error` is sent to, and the failure it holds.
    pub fn handler_signal(&self, error: &Value) -> Option<(usize, &Value)> {
        let Value::Object(token) = error else {
            return None;
        };
        match &self.object(token.id()).ok()?.data {
            Data::HandlerSignal { handler, cause } => Some((*handler, cause)),
            _ => None,
        }
    }

    /// Whether `cause` is on its way to a handler: a defect takes its place.
    pub fn cause_unwinds(&self, cause: &CauseToken) -> Result<bool, Error> {
        let reasons = self.cause_data(cause)?;
        Ok(!reasons.iter().any(|r| matches!(r, StoredReason::Die(_)))
            && reasons.iter().any(|r| self.is_signal(r)))
    }

    /// Whether `reason` is the failure of an arm sent to its handler.
    pub fn is_signal(&self, reason: &StoredReason) -> bool {
        matches!(reason, StoredReason::Fail(error) if self.handler_signal(error).is_some())
    }

    /// The failure that `cause` brings to `handler`.
    pub fn signalled_cause(
        &mut self,
        cause: &CauseToken,
        handler: usize,
    ) -> Result<Option<CauseToken>, Error> {
        let found = self.cause_data(cause)?.iter().find_map(|r| match r {
            StoredReason::Fail(error) => self
                .handler_signal(error)
                .filter(|(to, _)| *to == handler)
                .and_then(|(_, sent)| sent.object_id()),
            _ => None,
        });
        found.map(|id| self.dup_cause_id(id)).transpose()
    }
}

impl FlatHeap {
    /// As [`Heap::signal_cause`].
    pub fn signal_cause(&mut self, handler: usize, cause: FlatCause) -> FlatCause {
        let signal = self.alloc_cold(
            OBJ_COLD,
            0,
            ColdObject::HandlerSignal {
                handler,
                cause: cause.into_val(),
            },
        );
        let sent = self.alloc_cold(
            OBJ_CAUSE,
            0,
            ColdObject::Cause(FlatCauseData::plain(vec![FlatStoredReason::Fail(signal)])),
        );
        FlatCause::from_val_unchecked(sent)
    }

    /// As [`Heap::handler_signal`].
    pub fn handler_signal(&self, error: FlatVal) -> Option<(usize, FlatVal)> {
        let ptr = self.check_ptr(error).ok()?;
        if word0_kind(self.word0(ptr)) != OBJ_COLD {
            return None;
        }
        match self.cold_get(word1_aux_id(self.word1(ptr)))? {
            ColdObject::HandlerSignal { handler, cause } => Some((*handler, *cause)),
            _ => None,
        }
    }

    /// As [`Heap::cause_unwinds`].
    pub fn cause_unwinds(&self, cause: &FlatCause) -> Result<bool, Error> {
        let reasons = self.cause_reasons(cause)?;
        Ok(!reasons
            .iter()
            .any(|r| matches!(r, FlatStoredReason::Die(_)))
            && reasons.iter().any(|r| self.is_signal(r)))
    }

    /// As [`Heap::is_signal`].
    pub fn is_signal(&self, reason: &FlatStoredReason) -> bool {
        matches!(reason, FlatStoredReason::Fail(error) if self.handler_signal(*error).is_some())
    }

    /// As [`Heap::signalled_cause`].
    pub fn signalled_cause(
        &mut self,
        cause: &FlatCause,
        handler: usize,
    ) -> Result<Option<FlatCause>, Error> {
        let found = self.cause_reasons(cause)?.iter().find_map(|r| match r {
            FlatStoredReason::Fail(error) => self
                .handler_signal(*error)
                .filter(|(to, _)| *to == handler)
                .map(|(_, sent)| sent),
            _ => None,
        });
        found
            .map(|sent| self.dup(sent).and_then(|sent| self.cause_from_val(sent)))
            .transpose()
    }
}
