//! The failure of a `tail` arm whose handler is in a parent of the fiber: as a
//! signal it passes what is between them (see `flick_vm_core::handler_signals`).

use flick_vm_core::flat::{FlatCause, FlatHeap};
use flick_vm_core::{CauseToken, Error, Heap};

use crate::async_types::{FiberOutcome, FiberWaitKind};
use crate::kernel_heap::KernelHeap;

/// Signals of handlers in causes.
pub trait SignalHeap: KernelHeap {
    /// The failure `cause` of an arm, sent to the handler `activation`.
    fn k_signal_cause(&mut self, activation: usize, cause: Self::Cause) -> Self::Cause;
    /// Whether `cause` is on its way to a handler: no recovery and no exit takes it.
    fn k_cause_unwinds(&self, cause: &Self::Cause) -> Result<bool, Error>;
    /// The failure that `cause` brings to the handler `activation`.
    fn k_signalled_cause(
        &mut self,
        cause: &Self::Cause,
        activation: usize,
    ) -> Result<Option<Self::Cause>, Error>;
}

impl SignalHeap for Heap {
    fn k_signal_cause(&mut self, activation: usize, cause: CauseToken) -> CauseToken {
        self.signal_cause(activation, cause)
    }
    fn k_cause_unwinds(&self, cause: &CauseToken) -> Result<bool, Error> {
        self.cause_unwinds(cause)
    }
    fn k_signalled_cause(
        &mut self,
        cause: &CauseToken,
        activation: usize,
    ) -> Result<Option<CauseToken>, Error> {
        self.signalled_cause(cause, activation)
    }
}

impl SignalHeap for FlatHeap {
    fn k_signal_cause(&mut self, activation: usize, cause: FlatCause) -> FlatCause {
        self.signal_cause(activation, cause)
    }
    fn k_cause_unwinds(&self, cause: &FlatCause) -> Result<bool, Error> {
        self.cause_unwinds(cause)
    }
    fn k_signalled_cause(
        &mut self,
        cause: &FlatCause,
        activation: usize,
    ) -> Result<Option<FlatCause>, Error> {
        self.signalled_cause(cause, activation)
    }
}

/// Whether a fiber ended with a failure that is on its way to a handler.
pub fn outcome_unwinds<H: SignalHeap>(
    heap: &H,
    outcome: &FiberOutcome<H::Val, H::Cause>,
) -> Result<bool, Error> {
    match outcome {
        FiberOutcome::Failure(cause) => heap.k_cause_unwinds(cause),
        FiberOutcome::Success(_) | FiberOutcome::Running => Ok(false),
    }
}

/// What a wait for a fiber that ended gets: no exit holds a failure that is on its way to
/// a handler, so that one goes on in the fiber that waits, as if it joined.
pub fn ended_wait<H: SignalHeap, B>(
    heap: &H,
    outcome: &FiberOutcome<H::Val, H::Cause>,
    kind: FiberWaitKind<B>,
) -> Result<FiberWaitKind<B>, Error> {
    Ok(match kind {
        FiberWaitKind::Await(binding) if outcome_unwinds(heap, outcome)? => {
            FiberWaitKind::Join(binding)
        }
        kind => kind,
    })
}

/// Whether `cause` holds a typed failure for its handler: there is no defect to
/// take its place, and it is not on its way to another handler.
pub(crate) fn fails_typed<H: SignalHeap>(
    heap: &mut H,
    cause: &H::Cause,
    fuel: &mut u64,
) -> Result<bool, Error> {
    if heap.k_cause_has_die(cause)? {
        return Ok(false);
    }
    match heap.k_cause_first_fail(cause, fuel)? {
        Some(error) => heap.k_drop(error).map(|()| true),
        None => Ok(false),
    }
}
