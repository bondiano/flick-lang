//! Shared effect invocation stepping, one-shot continuation application,
//! handler completion/failure, and handler-root cleanup.

use std::fmt;
use std::mem;

use flick_core::ir::memory::MemorySpan;
use flick_vm_core::{Error, IdMap};

use crate::evidence::OwnerEvidence;
use crate::handlers::{
    ActivationMap, CapturedContinuation, CapturedSlot, Invocation, InvocationEnd, Segment,
    activation_roots,
};
use crate::inherited::InheritedFrom;
use crate::kernel_heap::KernelHeap;
use crate::kernel_heap_rt::KernelRuntimeHeap;
use crate::signals::{SignalHeap, fails_typed};
use crate::value::{KernelCause, KernelValue};

/// Arguments bundled cleanly for [`apply_continuation`].
pub struct ApplyContinuationSpec<V, End> {
    pub callee: V,
    pub argument: V,
    pub execution: usize,
    pub id: usize,
    pub end: End,
    pub tail: bool,
}

/// Host abstraction implemented by Reference and Engine `Machine` types to drive
/// handler invocations and one-shot continuation transitions.
pub trait ContinuationHost {
    type Id: Copy + Eq + Ord + fmt::Debug;
    type Val: KernelValue<Id = Self::Id>;
    type Cause: KernelCause<Id = Self::Id>;
    type Heap: KernelRuntimeHeap<Id = Self::Id, Val = Self::Val, Cause = Self::Cause>;
    type Binding: Copy;
    type Frames;
    type End;
    type OpKey;
    type Scalar;
    type Memo;

    fn c_execution(&self) -> usize;
    fn c_heap_mut(&mut self) -> &mut Self::Heap;
    fn c_current_owner(&self) -> usize;
    fn c_set_current_owner(&mut self, owner: usize);
    fn c_set_current_evidence(&mut self, ev: Option<OwnerEvidence>);
    fn c_restore_evidence(&mut self);
    fn c_frames_len(&self) -> usize;
    fn c_frames_count(frames: &Self::Frames) -> usize;
    fn c_restore_frames(&mut self, frames: Self::Frames);
    fn c_drain_captured_roots(&mut self, frames: Self::Frames, roots: &mut Vec<Self::Val>);
    fn c_drain_end_roots(&mut self, end: Self::End, roots: &mut Vec<Self::Val>);
    fn c_set_last_defect_span(&mut self, span: Option<MemorySpan>);

    fn c_handler_epoch(&self) -> u64;
    fn c_set_handler_epoch(&mut self, epoch: u64);
    fn c_bump_handler_epoch(&mut self);

    fn c_transfer_fuel(&mut self, frames: usize) -> Result<(), Error>;
    fn c_check_stack_depth(&self, extra_frames: usize) -> Result<(), Error>;
    fn c_drop_val(&mut self, val: Self::Val) -> Result<(), Error>;
    fn c_store_val(&mut self, binding: Self::Binding, val: Self::Val) -> Result<(), Error>;

    fn c_take_pending(&mut self) -> Option<Self::Val>;
    fn c_set_pending(&mut self, val: Option<Self::Val>);
    fn c_take_pending_handler(&mut self) -> Option<Self::Val>;
    fn c_set_pending_handler(&mut self, val: Option<Self::Val>);
    fn c_take_failure_clear_elected(&mut self) -> Option<Self::Cause>;
    fn c_take_failure(&mut self) -> Option<Self::Cause>;
    fn c_set_failure(&mut self, cause: Self::Cause);
    fn c_heap_and_fuel_mut(&mut self) -> (&mut Self::Heap, &mut u64);
    fn c_set_inherited_from(&mut self, from: InheritedFrom);

    fn c_activations_mut(
        &mut self,
    ) -> &mut ActivationMap<Self::OpKey, Self::Val, Self::Scalar, Self::Memo>;
    fn c_segments_mut(&mut self) -> &mut IdMap<Segment<Self::Frames, Self::Binding>>;
    fn c_continuations_mut(&mut self) -> &mut IdMap<CapturedSlot<Self::Frames, Self::Binding>>;
    fn c_invocations_mut(&mut self) -> &mut IdMap<Invocation<Self::Val, Self::Binding>>;

    fn c_apply_invocation_step(
        &mut self,
        callee: Self::Val,
        arg: Self::Val,
        id: usize,
    ) -> Result<(), Error>;
    fn c_apply_discontinue(
        &mut self,
        callee: Self::Val,
        arg: Self::Val,
        cont_id: usize,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn c_apply_handler_return(
        &mut self,
        ret: Self::Val,
        value: Self::Val,
        binding: Self::Binding,
    ) -> Result<(), Error>;

    fn c_record_tail_unit_memo(&mut self, slot: Option<(usize, usize)>, value: &Self::Val);
    fn c_should_skip_interrupted_handler(&mut self) -> Result<bool, Error>;
    fn c_begin_recovery(&mut self, binding: Self::Binding) -> Result<(), Error>;

    fn c_end_is_store(end: &Self::End) -> Option<Self::Binding>;
    fn c_pop_tail_resume_binding(
        &mut self,
        cont_id: usize,
        caller_binding: Self::Binding,
    ) -> Option<Self::Binding>;
    fn c_retarget_handle_binding(
        captured: &mut CapturedContinuation<Self::Frames, Self::Binding>,
        target_binding: Self::Binding,
    );

    fn c_set_discontinue_discard(
        &mut self,
        frames: Self::Frames,
        binding: Self::Binding,
        value: Self::Val,
    );
    fn c_set_resume_failure_discard(&mut self, frames: Self::Frames, cause: Option<Self::Cause>);
    fn c_take_discard_roots(&mut self, roots: &mut Vec<Self::Val>);
}

/// Puts the frames back that performed a `tail` operation, and gives where its result
/// goes and where it is remembered. They are back also when the fuel ends here: the
/// limit unwinds them, and the scopes in them close.
fn restore_segment<H: ContinuationHost>(
    host: &mut H,
    id: usize,
) -> Result<(H::Binding, Option<(usize, usize)>), Error> {
    let count = H::c_frames_count(&host.c_segments_mut()[&id].frames);
    let charged = host.c_transfer_fuel(count);
    let segment = host.c_segments_mut().remove(&id).expect("parked tail body");
    host.c_set_current_owner(segment.owner);
    host.c_set_inherited_from(segment.inherited_from);
    let restore_epoch =
        host.c_frames_len() == segment.frame_base && host.c_handler_epoch() == segment.arm_epoch;
    host.c_restore_frames(segment.frames);
    if restore_epoch {
        host.c_set_handler_epoch(segment.saved_epoch);
    } else {
        host.c_bump_handler_epoch();
    }
    host.c_restore_evidence();
    charged.map(|()| (segment.binding, segment.memo_slot))
}

/// Steps one curried argument application or completion transition for `Invocation` `id`.
pub fn invoke_step<H: ContinuationHost>(host: &mut H, id: usize) -> Result<(), Error> {
    let (evidence, is_final_control) = {
        let inv = host
            .c_invocations_mut()
            .get(&id)
            .expect("pending invocation");
        (
            inv.evidence,
            inv.arguments.len() == 1 && matches!(inv.end, InvocationEnd::Control { .. }),
        )
    };
    host.c_set_current_evidence(evidence);
    if is_final_control {
        let mut inv = host
            .c_invocations_mut()
            .remove(&id)
            .expect("final invocation step");
        let callee = inv.callee.take().expect("invocation function");
        let arg = inv.arguments.pop_front().expect("continuation arg");
        let InvocationEnd::Control { cont_id, binding } = inv.end else {
            unreachable!("control invocation matched above");
        };
        return host.c_apply_discontinue(callee, arg, cont_id, binding);
    }
    let next_arg = host
        .c_invocations_mut()
        .get_mut(&id)
        .expect("pending invocation")
        .arguments
        .pop_front();
    if let Some(arg) = next_arg {
        let callee = host
            .c_invocations_mut()
            .get_mut(&id)
            .expect("pending invocation")
            .callee
            .take()
            .expect("invocation function");
        return host.c_apply_invocation_step(callee, arg, id);
    }
    let mut inv = host
        .c_invocations_mut()
        .remove(&id)
        .expect("completed invocation");
    let value = inv.callee.take().expect("invocation result");
    match inv.end {
        InvocationEnd::Tail(segment_id) => {
            let (binding, memo_slot) = match restore_segment(host, segment_id) {
                Ok(restored) => restored,
                Err(err) => {
                    host.c_drop_val(value)?;
                    return Err(err);
                }
            };
            host.c_record_tail_unit_memo(memo_slot, &value);
            host.c_store_val(binding, value)
        }
        InvocationEnd::Caller(binding) | InvocationEnd::Abort(binding) => {
            host.c_restore_evidence();
            host.c_store_val(binding, value)
        }
        InvocationEnd::Control { cont_id, binding } => {
            host.c_restore_evidence();
            if let Some(captured) = host
                .c_continuations_mut()
                .get_mut(&cont_id)
                .and_then(|slot| slot.continuation.take())
            {
                host.c_set_discontinue_discard(captured.frames, binding, value);
                Ok(())
            } else {
                host.c_store_val(binding, value)
            }
        }
    }
}

/// Resumes a captured one-shot delimited continuation once with `spec.argument`.
pub fn apply_continuation<H: ContinuationHost>(
    host: &mut H,
    spec: ApplyContinuationSpec<H::Val, H::End>,
) -> Result<(), Error> {
    if spec.execution != host.c_execution() {
        let mut roots = Vec::new();
        spec.callee.push_roots(&mut roots);
        spec.argument.push_roots(&mut roots);
        host.c_drain_end_roots(spec.end, &mut roots);
        host.c_heap_mut().k_drop_values(roots)?;
        return Err(Error::ForeignContinuation);
    }
    let Some(binding) = H::c_end_is_store(&spec.end) else {
        let mut roots = Vec::new();
        spec.callee.push_roots(&mut roots);
        spec.argument.push_roots(&mut roots);
        host.c_drain_end_roots(spec.end, &mut roots);
        host.c_heap_mut().k_drop_values(roots)?;
        return Err(Error::UnsupportedOperation(
            "non-call continuation application",
        ));
    };
    host.c_set_pending(Some(spec.argument));
    host.c_drop_val(spec.callee)?;
    let Some(mut captured) = host
        .c_continuations_mut()
        .get_mut(&spec.id)
        .and_then(|slot| slot.continuation.take())
    else {
        if let Some(arg) = host.c_take_pending() {
            host.c_drop_val(arg)?;
        }
        let span = host
            .c_continuations_mut()
            .get(&spec.id)
            .and_then(|slot| slot.perform_span);
        host.c_set_last_defect_span(span);
        return Err(Error::ResumeTwice);
    };
    let count = H::c_frames_count(&captured.frames);
    if let Err(err) = host
        .c_check_stack_depth(count)
        .and_then(|()| host.c_transfer_fuel(count))
    {
        if let Some(slot) = host.c_continuations_mut().get_mut(&spec.id) {
            slot.continuation = Some(captured);
        }
        return Err(err);
    }
    let target_binding = if spec.tail {
        host.c_pop_tail_resume_binding(spec.id, binding)
            .unwrap_or(binding)
    } else {
        binding
    };
    H::c_retarget_handle_binding(&mut captured, target_binding);
    host.c_set_current_owner(captured.owner);
    host.c_restore_frames(captured.frames);
    host.c_bump_handler_epoch();
    host.c_restore_evidence();
    let arg = host.c_take_pending().expect("resumed argument");
    host.c_store_val(captured.binding, arg)
}

/// Finishes a normal `handle` body return by running its optional return arm.
pub fn handler_returned<H: ContinuationHost>(
    host: &mut H,
    id: usize,
    binding: H::Binding,
) -> Result<(), Error> {
    let mut activation = host
        .c_activations_mut()
        .remove(&id)
        .expect("completed handler");
    host.c_bump_handler_epoch();
    host.c_set_current_owner(activation.owner);
    host.c_set_pending_handler(activation.ret.take());
    let mut roots = Vec::new();
    activation_roots(activation, &mut roots);
    host.c_heap_mut().k_drop_values(roots)?;
    let value = host.c_take_pending().expect("handler body value");
    if let Some(ret) = host.c_take_pending_handler() {
        host.c_apply_handler_return(ret, value, binding)
    } else {
        host.c_store_val(binding, value)
    }
}

/// Puts the failure that an arm run in a child sent to the handler `id` in place of the
/// one that brought it here.
fn take_signalled<H: ContinuationHost>(host: &mut H, id: usize) -> Result<bool, Error> {
    let Some(cause) = host.c_take_failure() else {
        return Ok(false);
    };
    match host.c_heap_mut().k_signalled_cause(&cause, id) {
        Ok(Some(sent)) => {
            host.c_set_failure(sent);
            host.c_heap_mut().k_drop_cause(cause)?;
            Ok(true)
        }
        other => {
            host.c_set_failure(cause);
            other.map(|_| false)
        }
    }
}

/// Dispatches an active error failure inside `handle` to its optional `errors` recovery arm.
pub fn handler_failed<H: ContinuationHost>(
    host: &mut H,
    id: usize,
    binding: H::Binding,
) -> Result<(), Error> {
    let mut activation = host
        .c_activations_mut()
        .remove(&id)
        .expect("failed handler");
    host.c_bump_handler_epoch();
    host.c_set_current_owner(activation.owner);
    let has_errors = activation.errors.is_some();
    host.c_set_pending_handler(activation.errors.take());
    let mut roots = Vec::new();
    activation_roots(activation, &mut roots);
    host.c_heap_mut().k_drop_values(roots)?;
    let arrived = take_signalled(host, id)?;
    if has_errors {
        // what an arm of this handler failed with is not its body's
        if arrived || host.c_should_skip_interrupted_handler()? {
            if let Some(sel) = host.c_take_pending_handler() {
                host.c_drop_val(sel)?;
            }
            return Ok(());
        }
        host.c_begin_recovery(binding)?;
    }
    Ok(())
}

/// Completes normal return from a `Control` arm by discarding any unresumed continuation.
pub fn discontinue_returned<H: ContinuationHost>(
    host: &mut H,
    cont_id: usize,
    binding: H::Binding,
) -> Result<(), Error> {
    let value = host.c_take_pending().expect("control arm result");
    if let Some(captured) = host
        .c_continuations_mut()
        .get_mut(&cont_id)
        .and_then(|slot| slot.continuation.take())
    {
        host.c_set_discontinue_discard(captured.frames, binding, value);
        Ok(())
    } else {
        host.c_store_val(binding, value)
    }
}

/// Unwinds and discards any unresumed continuation frames when a `Control` arm fails.
pub fn unwind_discontinue<H: ContinuationHost>(host: &mut H, cont_id: usize) {
    if let Some(captured) = host
        .c_continuations_mut()
        .get_mut(&cont_id)
        .and_then(|slot| slot.continuation.take())
    {
        let cause = host.c_take_failure_clear_elected();
        host.c_set_resume_failure_discard(captured.frames, cause);
    }
}

/// What a failure of the `tail` arm that runs for the call in segment `id` does: a typed
/// one is the handler's, and the frames between are discarded; a defect or an
/// interruption goes on from the call.
fn tail_arm_failed<H: ContinuationHost>(host: &mut H, id: usize) -> Result<(), Error> {
    let cause = host.c_take_failure_clear_elected().expect("arm failure");
    let typed = {
        let (heap, fuel) = host.c_heap_and_fuel_mut();
        fails_typed(heap, &cause, fuel)
    };
    let inherited = host.c_segments_mut()[&id].inherited_handler;
    match (typed, inherited) {
        (Ok(true), None) => {
            let segment = host.c_segments_mut().remove(&id).expect("failed segment");
            host.c_set_resume_failure_discard(segment.frames, Some(cause));
            Ok(())
        }
        (Ok(true), Some(handler)) => {
            let signal = host.c_heap_mut().k_signal_cause(handler, cause);
            host.c_set_failure(signal);
            restore_segment(host, id).map(drop)
        }
        (other, _) => {
            host.c_set_failure(cause);
            restore_segment(host, id)?;
            other.map(drop)
        }
    }
}

/// Unwinds an [`Invocation`] frame whose handler arm failed mid-application.
pub fn invocation_failed<H: ContinuationHost>(host: &mut H, id: usize) -> Result<(), Error> {
    let inv = host
        .c_invocations_mut()
        .remove(&id)
        .expect("failed invocation");
    let mut roots = Vec::new();
    for arg in inv.arguments {
        arg.push_roots(&mut roots);
    }
    if let Some(callee) = inv.callee {
        callee.push_roots(&mut roots);
    }
    host.c_heap_mut().k_drop_values(roots)?;
    match inv.end {
        // the failure goes on from the call
        InvocationEnd::Tail(seg_id) if host.c_segments_mut()[&seg_id].record => {
            restore_segment(host, seg_id)?;
        }
        InvocationEnd::Tail(seg_id) => tail_arm_failed(host, seg_id)?,
        InvocationEnd::Control { cont_id, .. } => unwind_discontinue(host, cont_id),
        InvocationEnd::Abort(_) | InvocationEnd::Caller(_) => {}
    }
    Ok(())
}

/// Drains every handler activation, segment, continuation, discard transfer,
/// and pending invocation into `roots` on teardown.
pub fn cleanup_handlers<H: ContinuationHost>(host: &mut H, roots: &mut Vec<H::Val>) {
    for activation in mem::take(host.c_activations_mut()).into_values() {
        activation_roots(activation, roots);
    }
    for segment in mem::take(host.c_segments_mut()).into_values() {
        host.c_drain_captured_roots(segment.frames, roots);
    }
    for slot in mem::take(host.c_continuations_mut()).into_values() {
        if let Some(captured) = slot.continuation {
            host.c_drain_captured_roots(captured.frames, roots);
        }
    }
    host.c_take_discard_roots(roots);
    for inv in mem::take(host.c_invocations_mut()).into_values() {
        if let Some(callee) = inv.callee {
            callee.push_roots(roots);
        }
        for arg in inv.arguments {
            arg.push_roots(roots);
        }
    }
}

/// Reclaims map tombstones for already-consumed or already-discontinued continuations.
pub fn drain_dropped_continuations<H: KernelRuntimeHeap, Frames, B>(
    heap: &mut H,
    execution: usize,
    continuations: &mut IdMap<CapturedSlot<Frames, B>>,
) {
    while let Some(id) = heap.k_pop_dropped_continuation(execution) {
        if continuations
            .get(&id)
            .is_some_and(|slot| slot.continuation.is_none())
        {
            continuations.remove(&id);
        }
    }
}
