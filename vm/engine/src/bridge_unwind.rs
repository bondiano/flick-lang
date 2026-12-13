//! Engine adapters for `flick-vm-kernel` delimited discard transfers, frame
//! splicing, defect escalation, and teardown root draining.

use flick_vm_core::{CauseToken, Error, Heap, Value};
use flick_vm_kernel::unwind::{self as kernel_unwind, ClosingScopeForDiscard, UnwindHost};

use super::machine::{
    BracketOutcome, CapturedFrames, ClosingScopeState, Discard, End, Frame, Invocation, LoopState,
    Machine, RegVal, TransferNext,
};

impl UnwindHost for Machine<'_, '_> {
    type Val = RegVal;
    type Binding = usize;
    type Frames = CapturedFrames;
    type Frame = Frame;
    type End = End;
    type Loop = LoopState;

    fn u_heap(&self) -> &Heap {
        self.heap
    }

    fn u_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn u_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn u_current_owner_mut(&mut self) -> &mut usize {
        &mut self.current_owner
    }

    fn u_restore_evidence(&mut self) {
        self.restore_evidence();
    }

    fn u_bump_handler_epoch(&mut self) {
        Self::bump_handler_epoch(self);
    }

    fn u_restore_frames(&mut self, frames: CapturedFrames) {
        self.restore_frames(frames);
    }

    fn u_drain_captured_roots(&mut self, frames: CapturedFrames, roots: &mut Vec<Value>) {
        self.drain_captured_roots(frames, roots);
    }

    fn u_drain_loop_roots(state: LoopState, roots: &mut Vec<Value>) {
        for arg in state.args {
            Self::reg_into_roots(arg, roots);
        }
    }

    fn u_invocations_remove(&mut self, id: usize) -> Option<Invocation> {
        self.invocations.remove(&id)
    }

    fn u_take_discard(&mut self) -> Option<Discard> {
        self.attn.take_discard()
    }

    fn u_set_discard(&mut self, discard: Discard) {
        self.attn.set_discard(discard);
    }

    fn u_pop_discard_frame(&mut self) -> Option<Frame> {
        self.attn
            .discard_mut()
            .expect("active transfer")
            .frames
            .frames
            .pop()
    }

    fn u_extend_discard_frames(&mut self, frames: CapturedFrames) {
        if !frames.frames.is_empty() {
            let discard = self.attn.discard_mut().expect("active transfer");
            Self::extend_captured(&mut discard.frames, frames);
        }
    }

    fn u_discard_frame_locals_and_resources(
        &mut self,
        frame: &mut Frame,
        roots: &mut Vec<Value>,
    ) -> Result<CapturedFrames, Error> {
        let discard = self.attn.discard_mut().expect("active transfer");
        for reg in discard.frames.registers.drain(frame.base..) {
            Self::reg_into_roots(reg, roots);
        }
        self.release_frame_resources(frame)
    }

    fn u_take_frame_end(frame: Frame) -> End {
        frame.end
    }

    fn u_discard_frame_end(&mut self, end: End, roots: Vec<Value>) -> Result<(), Error> {
        self.discard_frame_end_with_roots(end, roots)
    }

    fn u_take_failure(&mut self) -> Option<CauseToken> {
        self.attn.take_failure()
    }

    fn u_replace_failure(&mut self, cause: CauseToken) -> Option<CauseToken> {
        self.attn.replace_failure(cause)
    }

    fn u_set_failure(&mut self, cause: CauseToken, elected: bool) {
        self.attn.set_failure(cause);
        self.failure_elected = elected;
    }

    fn u_set_ready(&mut self, id: usize) {
        self.attn.set_ready(id);
    }

    fn u_restart_loop(&mut self, state: LoopState) -> Result<(), Error> {
        self.restart_loop(state)
    }

    fn u_store_val(&mut self, dst: usize, value: RegVal) -> Result<(), Error> {
        self.store_reg(dst, value)
    }

    fn u_store_value(&mut self, dst: usize, val: Value) -> Result<(), Error> {
        self.store_value(dst, val)
    }

    fn u_complete_cutoff_frame(&mut self) -> Result<(), Error> {
        let mut frame = self.frames.pop().expect("cutoff cleanup frame");
        let mut roots = Vec::new();
        for reg in self.registers.drain(frame.base..) {
            Self::reg_into_roots(reg, &mut roots);
        }
        self.heap.drop_values(roots)?;
        let gen_frames = self.release_frame_resources(&mut frame)?;
        self.restore_evidence();
        self.complete_cutoff_end(frame.end)?;
        self.queue_discard_frames(gen_frames);
        Ok(())
    }
}

impl Machine<'_, '_> {
    pub(super) fn split_frames(&mut self, at: usize) -> CapturedFrames {
        let mut frames = self.frames.split_off(at);
        if frames.is_empty() {
            return CapturedFrames::default();
        }
        let reg_base = frames[0].base;
        let registers = self.registers.split_off(reg_base);
        for frame in &mut frames {
            frame.base -= reg_base;
        }
        CapturedFrames { frames, registers }
    }

    pub(super) fn restore_frames(&mut self, mut captured: CapturedFrames) {
        let base_shift = self.registers.len();
        self.registers.append(&mut captured.registers);
        for frame in &mut captured.frames {
            frame.base += base_shift;
        }
        self.frames.extend(captured.frames);
    }

    pub(super) fn extend_captured(dst: &mut CapturedFrames, mut src: CapturedFrames) {
        let base_shift = dst.registers.len();
        dst.registers.append(&mut src.registers);
        for frame in &mut src.frames {
            frame.base += base_shift;
        }
        dst.frames.extend(src.frames);
    }

    pub(super) fn discard_step(&mut self) -> Result<(), Error> {
        let frame = {
            let discard = self.attn.discard_mut().expect("active transfer");
            discard.frames.frames.pop().map(|frame| {
                let roots: Vec<Value> = {
                    let mut r = Vec::new();
                    for reg in discard.frames.registers.drain(frame.base..) {
                        Self::reg_into_roots(reg, &mut r);
                    }
                    r
                };
                (frame, roots)
            })
        };
        let Some((mut frame, roots)) = frame else {
            return kernel_unwind::discard_step(self);
        };
        let gen_frames = self.release_frame_resources(&mut frame)?;
        if !gen_frames.frames.is_empty() {
            let discard = self.attn.discard_mut().expect("active transfer");
            Self::extend_captured(&mut discard.frames, gen_frames);
        }
        self.discard_frame_end_with_roots(frame.end, roots)
    }

    pub(super) fn take_defect_outcome(
        &self,
        outcome: BracketOutcome,
        roots: &mut Vec<Value>,
    ) -> Result<Option<CauseToken>, Error> {
        kernel_unwind::take_defect_outcome(self.heap, outcome, roots)
    }

    pub(super) fn escalate_discard_defect(
        &mut self,
        cause: CauseToken,
        roots: Vec<Value>,
    ) -> Result<(), Error> {
        kernel_unwind::escalate_discard_defect(self, cause, roots)
    }

    pub(super) fn escalate_paused_discard(
        &mut self,
        discard: Discard,
        fin_cause: CauseToken,
        elect_on_fail: bool,
    ) -> Result<(), Error> {
        kernel_unwind::escalate_paused_discard(self, discard, fin_cause, elect_on_fail)
    }

    pub(super) fn peek_discard_exit_cause(next: &TransferNext) -> Option<&CauseToken> {
        kernel_unwind::peek_discard_exit_cause(next)
    }

    pub(super) fn drain_discard_roots(&mut self, discard: Discard, roots: &mut Vec<Value>) {
        kernel_unwind::drain_discard_roots(self, discard, roots);
    }

    pub(super) fn drain_closing_scope_roots(
        &mut self,
        state: ClosingScopeState,
        roots: &mut Vec<Value>,
    ) {
        let state: ClosingScopeForDiscard<CapturedFrames, RegVal, usize, LoopState> = state;
        kernel_unwind::drain_closing_scope_roots(self, state, roots);
    }

    pub(super) fn discard_invocation(&mut self, id: usize, roots: &mut Vec<Value>) {
        let inv = self.invocations.remove(&id).expect("departed invocation");
        if let Some(callee) = inv.callee {
            Self::reg_into_roots(callee, roots);
        }
        for arg in inv.arguments {
            Self::reg_into_roots(arg, roots);
        }
        match inv.end {
            super::machine::InvocationEnd::Tail(seg_id) => {
                let segment = self
                    .segments
                    .remove(&seg_id)
                    .expect("departed tail segment");
                let discard = self.attn.discard_mut().expect("active transfer");
                Self::extend_captured(&mut discard.frames, segment.frames);
            }
            super::machine::InvocationEnd::Control { cont_id, .. } => {
                if let Some(captured) = self
                    .continuations
                    .get_mut(&cont_id)
                    .and_then(|slot| slot.continuation.take())
                {
                    let discard = self.attn.discard_mut().expect("active transfer");
                    Self::extend_captured(&mut discard.frames, captured.frames);
                }
            }
            super::machine::InvocationEnd::Caller(_) | super::machine::InvocationEnd::Abort(_) => {}
        }
    }
}
