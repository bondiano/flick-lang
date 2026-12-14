//! Shared exit reporting, failure payload extraction, frame variable/iterator
//! resource teardown, discard queue chaining, and execution cleanup helpers across
//! Reference and Engine VMs.

use std::collections::BTreeMap;
use std::fmt;
use std::mem;

use flick_vm_core::{DefectSpec, Error, charge_fuel_u64};

use crate::async_types::{FiberOutcome, FiberRecord, GeneratorRun, GeneratorSlot};
use crate::generators;
use crate::kernel_heap::{KernelHeap, KernelReason};
use crate::kernel_heap_rt::KernelRuntimeHeap;
use crate::unwind::{DiscardState, TransferNext};
use crate::value::{KernelCause, KernelLanguageExit, KernelOutcome, KernelValue};

/// Aliased generator slot map parameterized over [`CleanupHost`] associated types.
pub type CleanupGeneratorMap<Frames, Code, Binding, Val> =
    BTreeMap<usize, GeneratorSlot<Frames, Code, Binding, Val>>;

/// Host abstraction implemented by Reference and Engine `Machine` types to drive
/// exit conversion, error raising, frame-resource release, and execution teardown.
pub trait CleanupHost {
    type Id: Copy + Eq + Ord + fmt::Debug;
    type Val: KernelValue<Id = Self::Id>;
    type Cause: KernelCause<Id = Self::Id>;
    type Heap: KernelRuntimeHeap<Id = Self::Id, Val = Self::Val, Cause = Self::Cause>;
    type Binding: Copy;
    type Frames;
    type Loop;
    type Code: Copy;

    fn k_execution(&self) -> usize;
    fn k_current_owner(&self) -> usize;
    fn k_heap(&self) -> &Self::Heap;
    fn k_heap_mut(&mut self) -> &mut Self::Heap;
    fn k_heap_and_fuel_mut(&mut self) -> (&mut Self::Heap, &mut u64);

    fn k_scratch_mut(&mut self) -> &mut Vec<Self::Val>;
    fn k_push_scratch(&mut self, val: Self::Val);
    fn k_pop_scratch(&mut self) -> Option<Self::Val>;
    fn k_take_pending(&mut self) -> Option<Self::Val>;
    fn k_set_pending_val(&mut self, val: Self::Val);
    fn k_materialize_val(&mut self, val: Self::Val) -> Self::Val;

    fn k_failure_ref(&self) -> Option<&Self::Cause>;
    fn k_take_failure(&mut self) -> Option<Self::Cause>;
    fn k_set_failure_unelected(&mut self, cause: Self::Cause);
    fn k_clear_failure_elected(&mut self);

    #[expect(clippy::type_complexity, reason = "5-parameter generic Discard state")]
    fn k_take_discard(
        &mut self,
    ) -> Option<DiscardState<Self::Frames, Self::Val, Self::Binding, Self::Loop, Self::Cause>>;
    fn k_set_discard(
        &mut self,
        discard: DiscardState<Self::Frames, Self::Val, Self::Binding, Self::Loop, Self::Cause>,
    );
    fn k_generators_mut(
        &mut self,
    ) -> &mut CleanupGeneratorMap<Self::Frames, Self::Code, Self::Binding, Self::Val>;
    fn k_extend_captured(target: &mut Self::Frames, more: Self::Frames);
    fn k_drain_captured_roots(&mut self, frames: Self::Frames, roots: &mut Vec<Self::Val>);
    fn k_frames_is_empty(frames: &Self::Frames) -> bool;

    fn k_release_operands(&mut self) -> Result<(), Error>;
    fn k_restore_heap_limit(&mut self);
    fn k_cleanup_machine(&mut self) -> Result<(), Error>;
}

/// Releases any value or cause held by a `KernelOutcome`.
pub fn release_kernel_outcome<H: KernelHeap>(
    heap: &mut H,
    outcome: KernelOutcome<H::Val, H::Cause>,
) -> Result<(), Error> {
    match outcome {
        KernelOutcome::Returned(v) | KernelOutcome::Raised(v) => heap.k_drop(v),
        KernelOutcome::Failed(c) => heap.k_drop_cause(c),
        KernelOutcome::Fault(_) => Ok(()),
    }
}

/// Finishes execution, mapping `KernelLanguageExit` into `KernelOutcome` and
/// running deterministic leak-free cleanup before restoring heap limits.
pub fn finish<H: CleanupHost>(
    host: &mut H,
    result: Result<KernelLanguageExit<H::Val, H::Cause>, Error>,
) -> KernelOutcome<H::Val, H::Cause> {
    let outcome = match result.and_then(|exit| report_exit(host, exit)) {
        Ok(outcome) => outcome,
        Err(error) => KernelOutcome::Fault(error),
    };
    if let Err(error) = host.k_cleanup_machine() {
        let _ = release_kernel_outcome(host.k_heap_mut(), outcome);
        host.k_restore_heap_limit();
        return KernelOutcome::Fault(error);
    }
    host.k_restore_heap_limit();
    outcome
}

/// Converts a top-level `KernelLanguageExit` into `KernelOutcome`.
pub fn report_exit<H: CleanupHost>(
    host: &mut H,
    exit: KernelLanguageExit<H::Val, H::Cause>,
) -> Result<KernelOutcome<H::Val, H::Cause>, Error> {
    match exit {
        KernelLanguageExit::Success(value) => {
            host.k_push_scratch(value);
            let rep = host
                .k_scratch_mut()
                .last()
                .expect("success root")
                .clone_rep();
            host.k_heap_mut().k_admit_ordinary(&rep)?;
            Ok(KernelOutcome::Returned(
                host.k_pop_scratch().expect("ordinary success"),
            ))
        }
        KernelLanguageExit::Failure(cause) => {
            host.k_set_failure_unelected(cause);
            let single = {
                let failure = host.k_failure_ref().expect("failure root").object_id();
                let (heap, _) = host.k_heap_and_fuel_mut();
                let tmp = heap.k_dup_cause_id(failure)?;
                let res = heap.k_cause_single_fail(&tmp);
                heap.k_drop_cause(tmp)?;
                res?
            };
            if let Some(payload) = single {
                let charge_res = {
                    let (_, fuel) = host.k_heap_and_fuel_mut();
                    charge_fuel_u64(fuel, 1)
                };
                if let Err(err) = charge_res {
                    host.k_heap_mut().k_drop(payload)?;
                    return Err(err);
                }
                host.k_set_pending_val(payload);
                let failure = host.k_take_failure().expect("failure root");
                host.k_heap_mut().k_drop_cause(failure)?;
                let reg = host.k_take_pending().expect("staged payload value");
                Ok(KernelOutcome::Raised(host.k_materialize_val(reg)))
            } else {
                Ok(KernelOutcome::Failed(
                    host.k_take_failure().expect("failure root"),
                ))
            }
        }
    }
}

/// Raises the ordinary typed payload currently staged at the top of `scratch`.
pub fn raise_ordinary<H: CleanupHost>(host: &mut H) -> Result<(), Error> {
    let payload = host
        .k_scratch_mut()
        .last()
        .expect("staged typed payload")
        .clone_rep();
    let cause = {
        let (heap, fuel) = host.k_heap_and_fuel_mut();
        heap.k_cause(&[KernelReason::Fail(&payload)], fuel)?
    };
    host.k_set_failure_unelected(cause);
    host.k_release_operands()
}

/// Allocates `spec`, builds a `Reason::Die` cause, and enters failure unwinding.
pub fn raise_defect<H: CleanupHost>(host: &mut H, spec: DefectSpec) -> Result<(), Error> {
    {
        let (_, fuel) = host.k_heap_and_fuel_mut();
        charge_fuel_u64(fuel, 1)?;
    }
    let defect = host.k_heap_mut().k_alloc_defect(spec);
    host.k_push_scratch(defect);
    let payload = host
        .k_scratch_mut()
        .last()
        .expect("staged defect")
        .clone_rep();
    let cause = {
        let (heap, fuel) = host.k_heap_and_fuel_mut();
        heap.k_cause(&[KernelReason::Die(&payload)], fuel)?
    };
    host.k_set_failure_unelected(cause);
    host.k_release_operands()
}

/// Detaches every `Var` slot owned by `vars` and pushes both contents and
/// handles into `roots`.
pub fn detach_frame_vars<H: KernelHeap>(heap: &mut H, vars: Vec<H::Val>, roots: &mut Vec<H::Val>) {
    for root in &vars {
        let _ = heap.k_detach_var(root, roots);
    }
    roots.extend(vars);
}

/// Drains a frame's `iterators` list into `roots` (exhausting iterator handles
/// and reclaiming generator state) during full execution/captured teardown.
pub fn drain_frame_iterators<H: CleanupHost>(
    host: &mut H,
    iterators: Vec<H::Val>,
    roots: &mut Vec<H::Val>,
) {
    for root in &iterators {
        if let Some(id) = host.k_heap_mut().k_detach_iter(root, roots)
            && let Some(slot) = host.k_generators_mut().remove(&id)
        {
            match slot.run {
                GeneratorRun::Fresh { seq, .. } => roots.push(seq),
                GeneratorRun::Suspended { frames, .. } => {
                    host.k_drain_captured_roots(frames, roots);
                }
                GeneratorRun::Running | GeneratorRun::Done => {}
            }
        }
    }
    roots.extend(iterators);
}

/// Releases a popped/unwound frame's `vars` and `iterators`, returning any
/// suspended generator frames that must be discarded lazily.
pub fn release_frame_resources<H: CleanupHost>(
    host: &mut H,
    vars: Vec<H::Val>,
    iterators: Vec<H::Val>,
    mut gen_frames: H::Frames,
) -> Result<H::Frames, Error> {
    if vars.is_empty() && iterators.is_empty() {
        return Ok(gen_frames);
    }
    let mut roots = Vec::new();
    detach_frame_vars(host.k_heap_mut(), vars, &mut roots);
    for root in &iterators {
        if let Some(id) = host.k_heap_mut().k_detach_iter(root, &mut roots)
            && let Some(slot) = host.k_generators_mut().remove(&id)
        {
            match slot.run {
                GeneratorRun::Fresh { seq, .. } => roots.push(seq),
                GeneratorRun::Suspended { frames, .. } => {
                    H::k_extend_captured(&mut gen_frames, frames);
                }
                GeneratorRun::Running | GeneratorRun::Done => {}
            }
        }
    }
    roots.extend(iterators);
    host.k_heap_mut().k_drop_values(roots)?;
    Ok(gen_frames)
}

/// Queues suspended generator frames for unwinding/discontinuation discard before
/// resuming normal execution (or chaining onto an active discard transfer).
pub fn queue_discard_frames<H: CleanupHost>(host: &mut H, frames: H::Frames) {
    if H::k_frames_is_empty(&frames) {
        return;
    }
    let next = if let Some(prev) = host.k_take_discard() {
        TransferNext::Chain(Box::new(prev))
    } else {
        let saved_failure = host.k_take_failure();
        if saved_failure.is_some() {
            host.k_clear_failure_elected();
        }
        TransferNext::ResumeRunning {
            saved_failure,
            propagate_exit: false,
        }
    };
    let owner = host.k_current_owner();
    host.k_set_discard(DiscardState {
        frames,
        owner: Some(owner),
        next,
        aborted: false,
    });
}

/// Drains fiber-outcome, supervisor-hook, generator, recovery, and provider roots
/// common to both Reference and Engine teardown.
pub fn drain_fiber_outcomes_and_supervisors<H: KernelHeap, B>(
    heap: &H,
    fiber_table: &mut BTreeMap<usize, FiberRecord<B, H::Val, H::Cause, H::Id>>,
    roots: &mut Vec<H::Val>,
) {
    for rec in mem::take(fiber_table).into_values() {
        match rec.outcome {
            FiberOutcome::Running => {}
            FiberOutcome::Success(v) => roots.push(v),
            FiberOutcome::Failure(c) => roots.push(heap.k_cause_to_val(c)),
        }
        if let Some(sup) = rec.supervisor {
            roots.push(sup.callback);
            roots.extend(sup.services);
        }
    }
}

/// Drains generator slots into `roots` using caller-supplied captured frame drainer.
pub fn drain_generators<Frames, Code, Binding, V>(
    generators_map: &mut BTreeMap<usize, GeneratorSlot<Frames, Code, Binding, V>>,
    roots: &mut Vec<V>,
    drain_frames: impl FnMut(Frames, &mut Vec<V>),
) {
    let mut owned = mem::take(generators_map);
    generators::cleanup_generators(&mut owned, roots, drain_frames);
}
