//! Shared delimited discard transfers, frame unwinding helpers, defect escalation,
//! root draining, and control-flow unwrapping (`UnwrapOption`, `FromResult`).

use std::mem;

use flick_vm_core::{CauseToken, Data, Error, Heap, Reason, Value};
use flick_vm_stdlib::{FuelCounter, primitives};

use crate::handlers::Invocation;
use crate::scopes::{BracketOutcome, ClosingScopeState, ScopeOutcome, finalizer_roots};
use crate::value::KernelValue;

/// Continuation transfer action executed after a [`Discard`] finishes walking
/// and tearing down its captured frame slice.
pub enum TransferNext<Frames, V, B, Loop> {
    Invoke(usize),
    Raise,
    LoopContinue(Loop),
    DeliverValue {
        binding: B,
        value: V,
    },
    ReturnNone {
        binding: B,
    },
    DeliverNone {
        binding: B,
    },
    FinishGenerateStrict {
        binding: B,
        items: Vec<Value>,
    },
    ResumeRunning {
        saved_failure: Option<CauseToken>,
        propagate_exit: bool,
    },
    FinishCutoff,
    Chain(Box<Discard<Frames, V, B, Loop>>),
}

/// Active unwinding / discard transfer state walking `frames` bottom-to-top
/// before executing `next`.
pub struct Discard<Frames, V, B, Loop> {
    pub frames: Frames,
    pub owner: Option<usize>,
    pub next: TransferNext<Frames, V, B, Loop>,
    pub aborted: bool,
}

/// Boxed [`Discard`] alias keeping trait method signatures concise.
pub type DiscardState<Frames, V, B, Loop> = Discard<Frames, V, B, Loop>;

/// Alias for [`ClosingScopeState`] carrying a kernel [`Discard`] transfer.
pub type ClosingScopeForDiscard<Frames, V, B, Loop> =
    ClosingScopeState<V, B, Discard<Frames, V, B, Loop>>;

/// Returns a reference to the failure cause carried by `ResumeRunning { propagate_exit: true }`
/// when a scope / transfer fails with an exit.
pub fn peek_discard_exit_cause<Frames, V, B, Loop>(
    next: &TransferNext<Frames, V, B, Loop>,
) -> Option<&CauseToken> {
    match next {
        TransferNext::ResumeRunning {
            saved_failure,
            propagate_exit: true,
        } => saved_failure.as_ref(),
        _ => None,
    }
}

/// Detaches any saved failure cause carried through a chain of discard transfers.
pub fn take_saved_failure<Frames, V, B, Loop>(
    next: &mut TransferNext<Frames, V, B, Loop>,
) -> Option<CauseToken> {
    match next {
        TransferNext::ResumeRunning { saved_failure, .. } => saved_failure.take(),
        TransferNext::Chain(chained) => take_saved_failure(&mut chained.next),
        _ => None,
    }
}

/// Extracts any fatal defect cause from `outcome`, queueing non-fatal roots
/// into `roots` for batched release.
pub fn take_defect_outcome<V: KernelValue>(
    heap: &Heap,
    outcome: BracketOutcome<V>,
    roots: &mut Vec<Value>,
) -> Result<Option<CauseToken>, Error> {
    match outcome {
        BracketOutcome::Success(v) => {
            v.push_roots(roots);
            Ok(None)
        }
        BracketOutcome::Failure(cause) => {
            let has_die = heap
                .cause_reasons(&cause)?
                .any(|reason| matches!(reason, Reason::Die(_)));
            if has_die {
                Ok(Some(cause))
            } else {
                roots.push(cause.into_value());
                Ok(None)
            }
        }
    }
}

/// Host abstraction implemented by Reference and Engine `Machine` types to drive
/// shared discard transfers, defect escalation, and control-flow unwrapping.
pub trait UnwindHost {
    type Val: KernelValue;
    type Binding: Copy;
    type Frames;
    type Frame;
    type End;
    type Loop;

    fn u_heap(&self) -> &Heap;
    fn u_heap_mut(&mut self) -> &mut Heap;
    fn u_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64);
    fn u_current_owner_mut(&mut self) -> &mut usize;
    fn u_restore_evidence(&mut self);
    fn u_bump_handler_epoch(&mut self);

    fn u_restore_frames(&mut self, frames: Self::Frames);
    fn u_drain_captured_roots(&mut self, frames: Self::Frames, roots: &mut Vec<Value>);
    fn u_drain_loop_roots(loop_state: Self::Loop, roots: &mut Vec<Value>);
    fn u_invocations_remove(&mut self, id: usize) -> Option<Invocation<Self::Val, Self::Binding>>;

    #[expect(clippy::type_complexity, reason = "4-parameter generic Discard state")]
    fn u_take_discard(
        &mut self,
    ) -> Option<DiscardState<Self::Frames, Self::Val, Self::Binding, Self::Loop>>;
    fn u_set_discard(
        &mut self,
        discard: DiscardState<Self::Frames, Self::Val, Self::Binding, Self::Loop>,
    );
    fn u_pop_discard_frame(&mut self) -> Option<Self::Frame>;
    fn u_extend_discard_frames(&mut self, frames: Self::Frames);
    fn u_discard_frame_locals_and_resources(
        &mut self,
        frame: &mut Self::Frame,
        roots: &mut Vec<Value>,
    ) -> Result<Self::Frames, Error>;
    fn u_take_frame_end(frame: Self::Frame) -> Self::End;
    fn u_discard_frame_end(&mut self, end: Self::End, roots: Vec<Value>) -> Result<(), Error>;

    fn u_take_failure(&mut self) -> Option<CauseToken>;
    fn u_replace_failure(&mut self, cause: CauseToken) -> Option<CauseToken>;
    fn u_set_failure(&mut self, cause: CauseToken, elected: bool);
    fn u_set_ready(&mut self, id: usize);

    fn u_restart_loop(&mut self, loop_state: Self::Loop) -> Result<(), Error>;
    fn u_store_val(&mut self, binding: Self::Binding, val: Self::Val) -> Result<(), Error>;
    fn u_store_value(&mut self, binding: Self::Binding, val: Value) -> Result<(), Error>;
    fn u_complete_cutoff_frame(&mut self) -> Result<(), Error>;
}

/// Drains heap roots from `next`, replacing it with `TransferNext::Raise`.
pub fn drain_transfer_next_roots<H: UnwindHost>(
    host: &mut H,
    next: &mut TransferNext<H::Frames, H::Val, H::Binding, H::Loop>,
    roots: &mut Vec<Value>,
) {
    let old = mem::replace(next, TransferNext::Raise);
    match old {
        TransferNext::DeliverValue { value, .. } => value.push_roots(roots),
        TransferNext::LoopContinue(state) => H::u_drain_loop_roots(state, roots),
        TransferNext::FinishGenerateStrict { items, .. } => roots.extend(items),
        TransferNext::ResumeRunning { saved_failure, .. } => {
            if let Some(cause) = saved_failure {
                roots.push(cause.into_value());
            }
        }
        TransferNext::Chain(chained) => drain_discard_roots(host, *chained, roots),
        TransferNext::Invoke(id) => {
            if let Some(inv) = host.u_invocations_remove(id) {
                if let Some(callee) = inv.callee {
                    callee.push_roots(roots);
                }
                for arg in inv.arguments {
                    arg.push_roots(roots);
                }
            }
        }
        TransferNext::Raise
        | TransferNext::ReturnNone { .. }
        | TransferNext::DeliverNone { .. }
        | TransferNext::FinishCutoff => {}
    }
}

/// Drains every frame, continuation, and `next` root owned by `discard`.
pub fn drain_discard_roots<H: UnwindHost>(
    host: &mut H,
    mut discard: Discard<H::Frames, H::Val, H::Binding, H::Loop>,
    roots: &mut Vec<Value>,
) {
    host.u_drain_captured_roots(discard.frames, roots);
    drain_transfer_next_roots(host, &mut discard.next, roots);
}

/// Drains every owned root from `ClosingScopeState` using `drain_discard`.
pub fn drain_closing_scope_roots<H: UnwindHost>(
    host: &mut H,
    state: ClosingScopeForDiscard<H::Frames, H::Val, H::Binding, H::Loop>,
    roots: &mut Vec<Value>,
) {
    for fin in state.remaining {
        finalizer_roots(fin, roots);
    }
    if let Some(cause) = state.exit_override {
        roots.push(cause.into_value());
    }
    if let Some(cause) = state.finalizer_failure {
        roots.push(cause.into_value());
    }
    match state.outcome {
        ScopeOutcome::Normal { value, .. } => value.push_roots(roots),
        ScopeOutcome::Failure(cause) => roots.push(cause.into_value()),
        ScopeOutcome::Discard(discard) => drain_discard_roots(host, *discard, roots),
        ScopeOutcome::ChildClose {
            parent,
            inherited_exit,
        } => {
            if let Some(c) = inherited_exit {
                roots.push(c.into_value());
            }
            drain_closing_scope_roots(host, *parent, roots);
        }
    }
}

/// Escalates a fatal defect out of the active discard transfer back onto the
/// live frame stack.
pub fn escalate_discard_defect<H: UnwindHost>(
    host: &mut H,
    cause: CauseToken,
    mut roots: Vec<Value>,
) -> Result<(), Error> {
    if let Some(mut discard) = host.u_take_discard() {
        drain_transfer_next_roots(host, &mut discard.next, &mut roots);
        host.u_restore_frames(discard.frames);
        host.u_bump_handler_epoch();
        host.u_restore_evidence();
    }
    if let Some(prev) = host.u_replace_failure(cause) {
        roots.push(prev.into_value());
    }
    host.u_heap_mut().drop_values(roots)
}

/// Escalates a failure from an interrupted/cleanup action back onto a paused
/// discard transfer, joining causes when `discard` already preserved one.
pub fn escalate_paused_discard<H: UnwindHost>(
    host: &mut H,
    mut discard: Discard<H::Frames, H::Val, H::Binding, H::Loop>,
    fin_cause: CauseToken,
    elect_on_fail: bool,
) -> Result<(), Error> {
    let preserved = take_saved_failure(&mut discard.next);
    let mut roots = Vec::new();
    drain_transfer_next_roots(host, &mut discard.next, &mut roots);
    host.u_heap_mut().drop_values(roots)?;
    let combined = if let Some(prev) = preserved {
        let res = {
            let (heap, fuel) = host.u_heap_and_fuel_mut();
            primitives::join_causes(heap, &prev, &fin_cause, &mut FuelCounter(fuel))
        };
        host.u_heap_mut().drop_cause(prev)?;
        host.u_heap_mut().drop_cause(fin_cause)?;
        match res {
            Ok(c) => c,
            Err(err) => {
                let mut droots = Vec::new();
                drain_discard_roots(host, discard, &mut droots);
                host.u_heap_mut().drop_values(droots)?;
                return Err(err);
            }
        }
    } else {
        fin_cause
    };
    host.u_set_failure(combined, !elect_on_fail);
    host.u_restore_frames(discard.frames);
    host.u_bump_handler_epoch();
    host.u_restore_evidence();
    Ok(())
}

/// Steps one frame of an active [`Discard`] transfer or completes its `next`
/// continuation once no discarded frames remain.
pub fn discard_step<H: UnwindHost>(host: &mut H) -> Result<(), Error> {
    let Some(mut frame) = host.u_pop_discard_frame() else {
        return finish_discard(host);
    };
    let mut roots = Vec::new();
    let gen_frames = host.u_discard_frame_locals_and_resources(&mut frame, &mut roots)?;
    host.u_extend_discard_frames(gen_frames);
    let end = H::u_take_frame_end(frame);
    host.u_discard_frame_end(end, roots)
}

fn finish_discard<H: UnwindHost>(host: &mut H) -> Result<(), Error> {
    let discard = host.u_take_discard().expect("completed transfer");
    if let Some(owner) = discard.owner {
        *host.u_current_owner_mut() = owner;
    }
    match discard.next {
        TransferNext::Invoke(id) => {
            host.u_set_ready(id);
            Ok(())
        }
        TransferNext::Raise => Ok(()),
        TransferNext::LoopContinue(state) => {
            host.u_restore_evidence();
            host.u_restart_loop(state)
        }
        TransferNext::DeliverValue { binding, value } => {
            host.u_restore_evidence();
            host.u_store_val(binding, value)
        }
        TransferNext::ReturnNone { binding } | TransferNext::DeliverNone { binding } => {
            host.u_restore_evidence();
            let none = host.u_heap_mut().construct("Prelude.Option.None", vec![])?;
            host.u_store_value(binding, none)
        }
        TransferNext::FinishGenerateStrict { binding, items } => {
            host.u_restore_evidence();
            let list = host.u_heap_mut().construct("$list", items)?;
            host.u_store_value(binding, list)
        }
        TransferNext::ResumeRunning { saved_failure, .. } => {
            host.u_restore_evidence();
            if let Some(cause) = saved_failure {
                if let Some(existing) = host.u_take_failure() {
                    host.u_heap_mut().drop_cause(existing)?;
                }
                host.u_set_failure(cause, false);
            }
            Ok(())
        }
        TransferNext::FinishCutoff => host.u_complete_cutoff_frame(),
        TransferNext::Chain(chained) => {
            host.u_set_discard(*chained);
            Ok(())
        }
    }
}

/// Computes `Option` projection (`Some(x)` -> `Some(val)`, `None` -> `None`)
/// without disturbing operands until validated.
pub fn classify_option_value(heap: &mut Heap, val: &Value) -> Result<Option<Value>, Error> {
    let Value::Object(token) = val else {
        return Err(Error::ExpectedOption);
    };
    let (tag, ordinary_fields, total_fields) = match &heap.object(token.id())?.data {
        Data::Tagged {
            tag,
            ordinary_fields,
            fields,
            ..
        } => (tag.as_str(), *ordinary_fields, fields.len()),
        _ => return Err(Error::ExpectedOption),
    };
    match (tag, ordinary_fields, total_fields) {
        ("Prelude.Option.Some", 1, 1) => heap.project(val, 0).map(Some),
        ("Prelude.Option.None", 0, 0) => Ok(None),
        _ => Err(Error::ExpectedOption),
    }
}
