//! Engine adapters for `flick-vm-kernel` handler invocations, continuation
//! resumption, discontinuation, and handler cleanup.

use flick_core::ir::memory::MemorySpan;
use flick_vm_core::Error;
use flick_vm_core::flat::{FlatCause, FlatHeap, FlatId, FlatVal};
use flick_vm_kernel::continuations::{
    self as kernel_continuations, ApplyContinuationSpec, ContinuationHost,
};
use flick_vm_kernel::inherited::InheritedFrom;

use super::machine::{
    Activation, CapturedContinuation, CapturedFrames, CapturedSlot, Discard, End, Invocation,
    Machine, OwnerEvidence, Segment, TransferNext,
};
use super::machine_try_fuse::UnitArmMemo;
use super::opt_scalar_handlers::FoldedScalarArm;

impl ContinuationHost for Machine<'_, '_> {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;
    type Heap = FlatHeap;
    type Binding = usize;
    type Frames = CapturedFrames;
    type End = End;
    type OpKey = usize;
    type Scalar = FoldedScalarArm;
    type Memo = UnitArmMemo;

    fn c_execution(&self) -> usize {
        self.execution
    }

    fn c_heap_mut(&mut self) -> &mut FlatHeap {
        self.heap
    }

    fn c_current_owner(&self) -> usize {
        self.current_owner
    }

    fn c_set_current_owner(&mut self, owner: usize) {
        self.current_owner = owner;
    }

    fn c_set_current_evidence(&mut self, ev: Option<OwnerEvidence>) {
        self.current_evidence = ev;
    }

    fn c_restore_evidence(&mut self) {
        self.restore_evidence();
    }

    fn c_frames_len(&self) -> usize {
        self.frames.len()
    }

    fn c_frames_count(frames: &CapturedFrames) -> usize {
        frames.frames.len()
    }

    fn c_restore_frames(&mut self, frames: CapturedFrames) {
        self.restore_frames(frames);
    }

    fn c_drain_captured_roots(&mut self, frames: CapturedFrames, roots: &mut Vec<FlatVal>) {
        self.drain_captured_roots(frames, roots);
    }

    fn c_drain_end_roots(&mut self, end: End, roots: &mut Vec<FlatVal>) {
        self.drain_end_roots(end, roots);
    }

    fn c_set_last_defect_span(&mut self, span: Option<MemorySpan>) {
        self.last_defect_span = span;
    }

    fn c_handler_epoch(&self) -> u64 {
        self.handler_epoch
    }

    fn c_set_handler_epoch(&mut self, epoch: u64) {
        self.handler_epoch = epoch;
    }

    fn c_bump_handler_epoch(&mut self) {
        Self::bump_handler_epoch(self);
    }

    fn c_transfer_fuel(&mut self, frames: usize) -> Result<(), Error> {
        self.transfer_fuel(frames)
    }

    fn c_check_stack_depth(&self, extra_frames: usize) -> Result<(), Error> {
        self.check_stack_depth(extra_frames)
    }

    fn c_drop_val(&mut self, val: FlatVal) -> Result<(), Error> {
        self.drop_reg(val)
    }

    fn c_store_val(&mut self, dst: usize, val: FlatVal) -> Result<(), Error> {
        self.store_reg(dst, val)
    }

    fn c_take_pending(&mut self) -> Option<FlatVal> {
        self.pending.take()
    }

    fn c_set_pending(&mut self, val: Option<FlatVal>) {
        self.pending = val;
    }

    fn c_take_pending_handler(&mut self) -> Option<FlatVal> {
        self.pending_handler.take()
    }

    fn c_set_pending_handler(&mut self, val: Option<FlatVal>) {
        self.pending_handler = val;
    }

    fn c_take_failure(&mut self) -> Option<FlatCause> {
        self.attn.take_failure()
    }

    fn c_set_failure(&mut self, cause: FlatCause) {
        self.attn.set_failure(cause);
    }

    fn c_heap_and_fuel_mut(&mut self) -> (&mut FlatHeap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn c_set_inherited_from(&mut self, from: InheritedFrom) {
        self.inherited_from = from;
    }

    fn c_take_failure_clear_elected(&mut self) -> Option<FlatCause> {
        let cause = self.attn.take_failure();
        self.failure_elected = false;
        cause
    }

    fn c_activations_mut(&mut self) -> &mut flick_vm_core::IdMap<Activation> {
        &mut self.activations
    }

    fn c_segments_mut(&mut self) -> &mut flick_vm_core::IdMap<Segment> {
        &mut self.segments
    }

    fn c_continuations_mut(&mut self) -> &mut flick_vm_core::IdMap<CapturedSlot> {
        &mut self.continuations
    }

    fn c_invocations_mut(&mut self) -> &mut flick_vm_core::IdMap<Invocation> {
        &mut self.invocations
    }

    fn c_apply_invocation_step(
        &mut self,
        callee: FlatVal,
        arg: FlatVal,
        id: usize,
    ) -> Result<(), Error> {
        self.apply_reg(callee, arg, End::Invocation(id), false)
    }

    fn c_apply_discontinue(
        &mut self,
        callee: FlatVal,
        arg: FlatVal,
        cont_id: usize,
        dst: usize,
    ) -> Result<(), Error> {
        self.apply_reg(callee, arg, End::Discontinue { cont_id, dst }, false)
    }

    fn c_apply_handler_return(
        &mut self,
        ret: FlatVal,
        value: FlatVal,
        dst: usize,
    ) -> Result<(), Error> {
        self.apply_reg(ret, value, End::Store(dst), false)
    }

    fn c_record_tail_unit_memo(&mut self, slot: Option<(usize, usize)>, value: &FlatVal) {
        self.record_tail_unit_memo(slot, *value);
    }

    fn c_should_skip_interrupted_handler(&mut self) -> Result<bool, Error> {
        self.skip_interrupted_handler()
    }

    fn c_begin_recovery(&mut self, dst: usize) -> Result<(), Error> {
        self.begin_recovery(dst)
    }

    fn c_end_is_store(end: &End) -> Option<usize> {
        let End::Store(dst) = end else {
            return None;
        };
        Some(*dst)
    }

    fn c_pop_tail_resume_binding(&mut self, cont_id: usize, _caller_dst: usize) -> Option<usize> {
        let top = self.frames.last()?;
        if !top.has_tail_blockers()
            && self.registers[top.base..].iter().all(|v| v.is_uninit())
            && (matches!(top.end, End::Store(_))
                || matches!(top.end, End::Discontinue { cont_id: c, .. } if c == cont_id))
        {
            let popped = self.frames.pop().expect("tail-resume frame");
            self.registers.truncate(popped.base);
            match popped.end {
                End::Store(outer) | End::Discontinue { dst: outer, .. } => Some(outer),
                _ => unreachable!("matched tail-resume end"),
            }
        } else {
            None
        }
    }

    fn c_retarget_handle_binding(captured: &mut CapturedContinuation, target_dst: usize) {
        if let Some(bottom) = captured.frames.frames.first_mut()
            && let End::Handle {
                dst: handle_dst, ..
            } = &mut bottom.end
        {
            *handle_dst = target_dst;
        }
    }

    fn c_set_discontinue_discard(&mut self, frames: CapturedFrames, dst: usize, value: FlatVal) {
        self.attn.set_discard(Discard {
            frames,
            owner: Some(self.current_owner),
            next: TransferNext::DeliverValue {
                binding: dst,
                value,
            },
            aborted: true,
        });
    }

    fn c_set_resume_failure_discard(&mut self, frames: CapturedFrames, cause: Option<FlatCause>) {
        self.attn.set_discard(Discard {
            frames,
            owner: Some(self.current_owner),
            next: TransferNext::ResumeRunning {
                saved_failure: cause,
                propagate_exit: true,
            },
            aborted: true,
        });
    }

    fn c_take_discard_roots(&mut self, roots: &mut Vec<FlatVal>) {
        if let Some(discard) = self.attn.take_discard() {
            self.drain_discard_roots(discard, roots);
        }
    }
}

impl Machine<'_, '_> {
    pub(super) fn invoke_step(&mut self, id: usize) -> Result<(), Error> {
        kernel_continuations::invoke_step(self, id)
    }

    pub(super) fn apply_continuation(
        &mut self,
        callee: FlatVal,
        argument: FlatVal,
        execution: usize,
        id: usize,
        end: End,
        tail: bool,
    ) -> Result<(), Error> {
        kernel_continuations::apply_continuation(
            self,
            ApplyContinuationSpec {
                callee,
                argument,
                execution,
                id,
                end,
                tail,
            },
        )
    }

    pub(super) fn handler_returned(&mut self, id: usize, dst: usize) -> Result<(), Error> {
        kernel_continuations::handler_returned(self, id, dst)
    }

    pub(super) fn handler_failed(&mut self, id: usize, dst: usize) -> Result<(), Error> {
        kernel_continuations::handler_failed(self, id, dst)
    }

    pub(super) fn discontinue_returned(&mut self, cont_id: usize, dst: usize) -> Result<(), Error> {
        kernel_continuations::discontinue_returned(self, cont_id, dst)
    }

    pub(super) fn unwind_discontinue(&mut self, cont_id: usize) {
        kernel_continuations::unwind_discontinue(self, cont_id);
    }

    pub(super) fn invocation_failed(&mut self, id: usize) -> Result<(), Error> {
        kernel_continuations::invocation_failed(self, id)
    }

    #[inline]
    pub(super) fn drain_dropped_continuations(&mut self) {
        if self.heap.has_dropped_continuations() {
            self.drain_dropped_continuations_cold();
        }
    }

    #[cold]
    #[inline(never)]
    fn drain_dropped_continuations_cold(&mut self) {
        kernel_continuations::drain_dropped_continuations(
            self.heap,
            self.execution,
            &mut self.continuations,
        );
    }

    pub(super) fn cleanup_handlers(&mut self, roots: &mut Vec<FlatVal>) {
        kernel_continuations::cleanup_handlers(self, roots);
    }
}
