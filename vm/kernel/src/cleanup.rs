//! Shared exit reporting, failure payload extraction, frame variable/iterator
//! resource teardown, discard queue chaining, and execution cleanup helpers across
//! Reference and Engine VMs.

use std::collections::BTreeMap;
use std::mem;

use flick_vm_core::{
    CauseToken, Data, DefectSpec, Error, Heap, IteratorState, LanguageExit, ProgramOutcome, Reason,
    Value, charge_fuel_u64,
};

use crate::async_types::{FiberOutcome, FiberRecord, GeneratorRun, GeneratorSlot};
use crate::generators;
use crate::unwind::{DiscardState, TransferNext};
use crate::value::KernelValue;

/// Aliased generator slot map parameterized over [`CleanupHost`] associated types.
pub type CleanupGeneratorMap<Frames, Code, Binding> =
    BTreeMap<usize, GeneratorSlot<Frames, Code, Binding>>;

/// Host abstraction implemented by Reference and Engine `Machine` types to drive
/// exit conversion, error raising, frame-resource release, and execution teardown.
pub trait CleanupHost {
    type Val: KernelValue;
    type Binding: Copy;
    type Frames;
    type Loop;
    type Code: Copy;

    fn k_execution(&self) -> usize;
    fn k_current_owner(&self) -> usize;
    fn k_heap(&self) -> &Heap;
    fn k_heap_mut(&mut self) -> &mut Heap;
    fn k_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64);

    fn k_scratch_mut(&mut self) -> &mut Vec<Value>;
    fn k_push_scratch(&mut self, val: Value);
    fn k_pop_scratch(&mut self) -> Option<Value>;
    fn k_take_pending(&mut self) -> Option<Self::Val>;
    fn k_set_pending_val(&mut self, val: Self::Val);
    fn k_materialize_val(&mut self, val: Self::Val) -> Value;

    fn k_failure_ref(&self) -> Option<&CauseToken>;
    fn k_take_failure(&mut self) -> Option<CauseToken>;
    fn k_set_failure_unelected(&mut self, cause: CauseToken);
    fn k_clear_failure_elected(&mut self);

    #[expect(clippy::type_complexity, reason = "4-parameter generic Discard state")]
    fn k_take_discard(
        &mut self,
    ) -> Option<DiscardState<Self::Frames, Self::Val, Self::Binding, Self::Loop>>;
    fn k_set_discard(
        &mut self,
        discard: DiscardState<Self::Frames, Self::Val, Self::Binding, Self::Loop>,
    );
    fn k_generators_mut(
        &mut self,
    ) -> &mut CleanupGeneratorMap<Self::Frames, Self::Code, Self::Binding>;
    fn k_extend_captured(target: &mut Self::Frames, more: Self::Frames);
    fn k_drain_captured_roots(&mut self, frames: Self::Frames, roots: &mut Vec<Value>);
    fn k_frames_is_empty(frames: &Self::Frames) -> bool;

    fn k_release_operands(&mut self) -> Result<(), Error>;
    fn k_restore_heap_limit(&mut self);
    fn k_cleanup_machine(&mut self) -> Result<(), Error>;
}

/// Finishes execution, mapping `LanguageExit` into `ProgramOutcome` and running
/// deterministic leak-free cleanup before restoring heap limits.
pub fn finish<H: CleanupHost>(host: &mut H, result: Result<LanguageExit, Error>) -> ProgramOutcome {
    let outcome = match result.and_then(|exit| report_exit(host, exit)) {
        Ok(outcome) => outcome,
        Err(error) => ProgramOutcome::Fault(error),
    };
    if let Err(error) = host.k_cleanup_machine() {
        let _ = outcome.release(host.k_heap_mut());
        host.k_restore_heap_limit();
        return ProgramOutcome::Fault(error);
    }
    host.k_restore_heap_limit();
    outcome
}

/// Converts a top-level `LanguageExit` into `ProgramOutcome`.
pub fn report_exit<H: CleanupHost>(
    host: &mut H,
    exit: LanguageExit,
) -> Result<ProgramOutcome, Error> {
    match exit {
        LanguageExit::Success(value) => {
            host.k_push_scratch(value);
            let rep = host
                .k_scratch_mut()
                .last()
                .expect("success root")
                .representation();
            host.k_heap_mut().admit_ordinary(&rep)?;
            Ok(ProgramOutcome::Returned(
                host.k_pop_scratch().expect("ordinary success"),
            ))
        }
        LanguageExit::Failure(cause) => {
            host.k_set_failure_unelected(cause);
            let is_ordinary = {
                let failure = host.k_failure_ref().expect("failure root");
                host.k_heap().ordinary_failure(failure)?.is_some()
            };
            if is_ordinary {
                Ok(ProgramOutcome::Raised(take_failure_payload(host)?))
            } else {
                Ok(ProgramOutcome::Failed(
                    host.k_take_failure().expect("failure root"),
                ))
            }
        }
    }
}

/// Duplicates and releases the ordinary `Fail` payload from the active failure.
pub fn take_failure_payload<H: CleanupHost>(host: &mut H) -> Result<Value, Error> {
    {
        let (_, fuel) = host.k_heap_and_fuel_mut();
        charge_fuel_u64(fuel, 1)?;
    }
    let rep = host
        .k_heap()
        .ordinary_failure(host.k_failure_ref().expect("failure root"))?
        .expect("singleton ordinary Fail")
        .representation();
    let dup = host.k_heap_mut().dup(&rep)?;
    host.k_set_pending_val(H::Val::from_value(dup));
    let failure = host.k_take_failure().expect("failure root");
    host.k_heap_mut().drop_cause(failure)?;
    let reg = host.k_take_pending().expect("staged payload value");
    Ok(host.k_materialize_val(reg))
}

/// Raises the ordinary typed payload currently staged at the top of `scratch`.
pub fn raise_ordinary<H: CleanupHost>(host: &mut H) -> Result<(), Error> {
    let payload = host
        .k_scratch_mut()
        .last()
        .expect("staged typed payload")
        .representation();
    let cause = {
        let (heap, fuel) = host.k_heap_and_fuel_mut();
        heap.cause(&[Reason::Fail(&payload)], fuel)?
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
    let defect = host.k_heap_mut().allocate(Data::Defect(spec));
    host.k_push_scratch(defect);
    let payload = host
        .k_scratch_mut()
        .last()
        .expect("staged defect")
        .representation();
    let cause = {
        let (heap, fuel) = host.k_heap_and_fuel_mut();
        heap.cause(&[Reason::Die(&payload)], fuel)?
    };
    host.k_set_failure_unelected(cause);
    host.k_release_operands()
}

/// Detaches every `Data::Var` slot owned by `vars` and pushes both contents and
/// handles into `roots`.
pub fn detach_frame_vars(heap: &mut Heap, vars: Vec<Value>, roots: &mut Vec<Value>) {
    for root in &vars {
        if let Value::Object(token) = root
            && let Ok(object) = heap.object_mut(token.id())
            && let Data::Var { contents, .. } = &mut object.data
        {
            roots.extend(contents.take());
        }
    }
    roots.extend(vars);
}

/// Drains a frame's `iterators` list into `roots` (exhausting iterator handles
/// and reclaiming generator state) during full execution/captured teardown.
pub fn drain_frame_iterators<H: CleanupHost>(
    host: &mut H,
    iterators: Vec<Value>,
    roots: &mut Vec<Value>,
) {
    for root in &iterators {
        if let Value::Object(token) = root
            && let Ok(object) = host.k_heap_mut().object_mut(token.id())
            && let Data::Iterator { state, .. } = &mut object.data
        {
            let prev = mem::replace(state, IteratorState::Exhausted);
            match prev {
                IteratorState::List { backing, .. } => roots.push(backing),
                IteratorState::Generator { id } => {
                    if let Some(slot) = host.k_generators_mut().remove(&id) {
                        match slot.run {
                            GeneratorRun::Fresh { seq, .. } => roots.push(seq),
                            GeneratorRun::Suspended { frames, .. } => {
                                host.k_drain_captured_roots(frames, roots);
                            }
                            GeneratorRun::Running | GeneratorRun::Done => {}
                        }
                    }
                }
                IteratorState::Exhausted => {}
            }
        }
    }
    roots.extend(iterators);
}

/// Releases a popped/unwound frame's `vars` and `iterators`, returning any
/// suspended generator frames that must be discarded lazily.
pub fn release_frame_resources<H: CleanupHost>(
    host: &mut H,
    vars: Vec<Value>,
    iterators: Vec<Value>,
    mut gen_frames: H::Frames,
) -> Result<H::Frames, Error> {
    if vars.is_empty() && iterators.is_empty() {
        return Ok(gen_frames);
    }
    let mut roots = Vec::new();
    detach_frame_vars(host.k_heap_mut(), vars, &mut roots);
    for root in &iterators {
        if let Value::Object(token) = root
            && let Ok(object) = host.k_heap_mut().object_mut(token.id())
            && let Data::Iterator { state, .. } = &mut object.data
        {
            let prev = mem::replace(state, IteratorState::Exhausted);
            match prev {
                IteratorState::List { backing, .. } => roots.push(backing),
                IteratorState::Generator { id } => {
                    if let Some(slot) = host.k_generators_mut().remove(&id) {
                        match slot.run {
                            GeneratorRun::Fresh { seq, .. } => roots.push(seq),
                            GeneratorRun::Suspended { frames, .. } => {
                                H::k_extend_captured(&mut gen_frames, frames);
                            }
                            GeneratorRun::Running | GeneratorRun::Done => {}
                        }
                    }
                }
                IteratorState::Exhausted => {}
            }
        }
    }
    roots.extend(iterators);
    host.k_heap_mut().drop_values(roots)?;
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
pub fn drain_fiber_outcomes_and_supervisors<B>(
    fiber_table: &mut BTreeMap<usize, FiberRecord<B>>,
    roots: &mut Vec<Value>,
) {
    for rec in mem::take(fiber_table).into_values() {
        match rec.outcome {
            FiberOutcome::Running => {}
            FiberOutcome::Success(v) => roots.push(v),
            FiberOutcome::Failure(c) => roots.push(c.into_value()),
        }
        if let Some(sup) = rec.supervisor {
            roots.push(sup.callback);
            roots.extend(sup.services);
        }
    }
}

/// Drains generator slots into `roots` using caller-supplied captured frame drainer.
pub fn drain_generators<Frames, Code, Binding>(
    generators_map: &mut BTreeMap<usize, GeneratorSlot<Frames, Code, Binding>>,
    roots: &mut Vec<Value>,
    drain_frames: impl FnMut(Frames, &mut Vec<Value>),
) {
    let mut owned = mem::take(generators_map);
    generators::cleanup_generators(&mut owned, roots, drain_frames);
}
