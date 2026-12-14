//! Engine register helpers, operand staging, frame resource teardown, and
//! `flick-vm-kernel` cleanup adapters.

use std::mem;

use flick_core::ir::Pat;
use flick_vm_core::{
    CauseToken, Data, DefectSpec, Error, Heap, LanguageExit, ProgramOutcome, Value, patterns,
};
use flick_vm_kernel::cleanup::{self as kernel_cleanup, CleanupGeneratorMap, CleanupHost};

use super::machine::{CapturedFrames, Discard, Frame, GlobalState, Machine, MemoRestore, RegVal};

impl CleanupHost for Machine<'_, '_> {
    type Val = RegVal;
    type Binding = usize;
    type Frames = CapturedFrames;
    type Loop = super::machine::LoopState;
    type Code = usize;

    fn k_execution(&self) -> usize {
        self.execution
    }

    fn k_current_owner(&self) -> usize {
        self.current_owner
    }

    fn k_heap(&self) -> &Heap {
        self.heap
    }

    fn k_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn k_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn k_scratch_mut(&mut self) -> &mut Vec<Value> {
        &mut self.scratch
    }

    fn k_push_scratch(&mut self, val: Value) {
        self.scratch.push(val);
    }

    fn k_pop_scratch(&mut self) -> Option<Value> {
        self.scratch.pop()
    }

    fn k_take_pending(&mut self) -> Option<RegVal> {
        self.pending.take()
    }

    fn k_set_pending_val(&mut self, val: RegVal) {
        self.pending = Some(val);
    }

    fn k_materialize_val(&mut self, val: RegVal) -> Value {
        self.materialize_reg(val)
    }

    fn k_failure_ref(&self) -> Option<&CauseToken> {
        self.attn.failure()
    }

    fn k_take_failure(&mut self) -> Option<CauseToken> {
        self.attn.take_failure()
    }

    fn k_set_failure_unelected(&mut self, cause: CauseToken) {
        self.attn.set_failure(cause);
        self.failure_elected = false;
    }

    fn k_clear_failure_elected(&mut self) {
        self.failure_elected = false;
    }

    fn k_take_discard(&mut self) -> Option<Discard> {
        self.attn.take_discard()
    }

    fn k_set_discard(&mut self, discard: Discard) {
        self.attn.set_discard(discard);
    }

    fn k_generators_mut(&mut self) -> &mut CleanupGeneratorMap<CapturedFrames, usize, usize> {
        &mut self.generators
    }

    fn k_extend_captured(target: &mut CapturedFrames, more: CapturedFrames) {
        Self::extend_captured(target, more);
    }

    fn k_drain_captured_roots(&mut self, frames: CapturedFrames, roots: &mut Vec<Value>) {
        self.drain_captured_roots(frames, roots);
    }

    fn k_frames_is_empty(frames: &CapturedFrames) -> bool {
        frames.frames.is_empty()
    }

    fn k_release_operands(&mut self) -> Result<(), Error> {
        self.release_operands()
    }

    fn k_restore_heap_limit(&mut self) {
        self.restore_heap_limit();
    }

    fn k_cleanup_machine(&mut self) -> Result<(), Error> {
        self.cleanup()
    }
}

impl Machine<'_, '_> {
    pub(super) fn finish(&mut self, result: Result<LanguageExit, Error>) -> ProgramOutcome {
        kernel_cleanup::finish(self, result)
    }

    pub(super) fn report_exit(&mut self, exit: LanguageExit) -> Result<ProgramOutcome, Error> {
        kernel_cleanup::report_exit(self, exit)
    }

    #[inline]
    pub(super) fn materialize_reg(&mut self, reg: RegVal) -> Value {
        match reg {
            RegVal::StaticClosure(code) => self.materialize_static_closure(code),
            other => other.into_non_closure_value(),
        }
    }

    #[cold]
    #[inline(never)]
    fn materialize_static_closure(&mut self, code: usize) -> Value {
        self.heap.allocate(Data::Closure {
            execution: self.execution,
            code: self.image.ir_codes[code],
            captures: Vec::new(),
        })
    }

    #[inline]
    pub(super) fn dup_reg(&mut self, reg: &RegVal) -> Result<RegVal, Error> {
        match reg {
            RegVal::Object(tok) => Ok(RegVal::Object(self.heap.dup_object(tok.id())?)),
            RegVal::ReuseNull | RegVal::Other(_) if reg.needs_admit() => self.dup_reg_slow(reg),
            _ => Ok(reg.clone_rep()),
        }
    }

    #[cold]
    #[inline(never)]
    fn dup_reg_slow(&mut self, reg: &RegVal) -> Result<RegVal, Error> {
        let rep = reg.value_rep()?;
        Ok(RegVal::from_value(self.heap.dup(&rep)?))
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    #[cfg_attr(
        not(target_arch = "wasm32"),
        expect(
            clippy::inline_always,
            reason = "hot Dup instruction fast path inlined into batched Engine dispatch"
        )
    )]
    pub(super) fn dup_slot_at(&mut self, base: usize, src: usize) -> Result<RegVal, Error> {
        let reg = &self.registers[base + src];
        match reg {
            RegVal::Empty => Err(Error::NoToken(u32::try_from(src).unwrap_or(u32::MAX))),
            RegVal::Object(tok) => {
                let id = tok.id();
                Ok(RegVal::Object(self.heap.dup_object(id)?))
            }
            RegVal::ReuseNull | RegVal::Other(_) if reg.needs_admit() => {
                let rep = reg.value_rep()?;
                Ok(RegVal::from_value(self.heap.dup(&rep)?))
            }
            _ => Ok(reg.clone_rep()),
        }
    }

    #[inline]
    pub(super) fn drop_reg(&mut self, reg: RegVal) -> Result<(), Error> {
        match reg {
            RegVal::Object(tok) => self.heap.drop_object(tok),
            RegVal::Other(boxed) if matches!(boxed.as_ref(), Value::Aggregate { .. }) => {
                self.heap.drop_value(*boxed)
            }
            _ => Ok(()),
        }
    }

    pub(super) fn reg_into_roots(reg: RegVal, roots: &mut Vec<Value>) {
        if reg.needs_heap_drop() {
            roots.push(reg.into_non_closure_value());
        }
    }

    pub(super) fn raise_ordinary(&mut self) -> Result<(), Error> {
        kernel_cleanup::raise_ordinary(self)
    }

    pub(super) fn raise_defect(&mut self, spec: DefectSpec) -> Result<(), Error> {
        kernel_cleanup::raise_defect(self, spec)
    }

    pub(super) fn charge_fuel(&mut self, amount: usize) -> Result<(), Error> {
        let cost = u64::try_from(amount).unwrap_or(u64::MAX);
        self.fuel = self.fuel.checked_sub(cost).ok_or(Error::OutOfFuel)?;
        Ok(())
    }

    pub(super) fn detach_frame_vars(&mut self, vars: Vec<Value>, roots: &mut Vec<Value>) {
        kernel_cleanup::detach_frame_vars(self.heap, vars, roots);
    }

    pub(super) fn drain_captured_roots(
        &mut self,
        captured: CapturedFrames,
        roots: &mut Vec<Value>,
    ) {
        for reg in captured.registers {
            Self::reg_into_roots(reg, roots);
        }
        for frame in captured.frames {
            if let Some(extras) = frame.extras {
                self.detach_frame_vars(extras.vars, roots);
                self.drain_frame_iterators(extras.iterators, roots);
            }
            self.drain_end_roots(frame.end, roots);
        }
    }

    pub(super) fn cleanup(&mut self) -> Result<(), Error> {
        let mut roots = mem::take(&mut self.scratch);
        if let Some(reg) = self.pending.take() {
            Self::reg_into_roots(reg, &mut roots);
        }
        if let Some(cause) = self.attn.take_failure() {
            roots.push(cause.into_value());
        }
        if let Some(reg) = self.pending_handler.take() {
            Self::reg_into_roots(reg, &mut roots);
        }
        if let Some(reg) = self.attn.take_top() {
            Self::reg_into_roots(reg, &mut roots);
        }
        roots.extend(self.arguments.drain(..));
        for reg in mem::take(&mut self.registers) {
            Self::reg_into_roots(reg, &mut roots);
        }
        for frame in mem::take(&mut self.frames) {
            if let Some(extras) = frame.extras {
                self.detach_frame_vars(extras.vars, &mut roots);
                self.drain_frame_iterators(extras.iterators, &mut roots);
            }
            self.drain_end_roots(frame.end, &mut roots);
        }
        self.cleanup_handlers(&mut roots);
        for provider in mem::take(&mut self.providers).into_values() {
            roots.push(provider.layer);
            if let MemoRestore::Restore(Some(m)) = provider.restore_memo {
                roots.push(m);
            }
        }
        let mut gens = mem::take(&mut self.generators);
        kernel_cleanup::drain_generators(&mut gens, &mut roots, |frames, out| {
            self.drain_captured_roots(frames, out);
        });
        self.cleanup_async_roots(&mut roots);
        for state in mem::take(&mut self.recoveries).into_values() {
            roots.push(state.original.into_value());
        }
        for global in mem::take(&mut self.globals) {
            if let GlobalState::Ready(reg) = global {
                Self::reg_into_roots(reg, &mut roots);
            }
        }
        for reg in mem::take(&mut self.pool_cache) {
            Self::reg_into_roots(reg, &mut roots);
        }
        let mut owner_err = None;
        for owner in (0..self.owners.len()).rev() {
            if let Err(err) = self.close_owner(owner) {
                owner_err.get_or_insert(err);
            }
        }
        self.detach_root_cells_and_lazies(&mut roots, &mut owner_err);
        self.host_services.take_http_handlers(&mut roots);
        let released = self.heap.drop_values(roots);
        let _ = self.heap.take_dropped_continuations(self.execution);
        owner_err.map_or(released, Err)
    }

    pub(super) fn eval_match_flag(&mut self, object: usize, pattern: &Pat) -> Result<bool, Error> {
        let receiver = self.peek_value_rep(object)?;
        patterns::test_only(self.heap, &receiver, pattern, &mut self.fuel)
    }

    pub(super) fn release_frame_resources(
        &mut self,
        frame: &mut Frame,
    ) -> Result<CapturedFrames, Error> {
        let Some(extras) = frame.extras.as_deref_mut() else {
            return Ok(CapturedFrames::default());
        };
        let vars = mem::take(&mut extras.vars);
        let iterators = mem::take(&mut extras.iterators);
        kernel_cleanup::release_frame_resources(self, vars, iterators, CapturedFrames::default())
    }

    pub(super) fn drain_frame_iterators(&mut self, iterators: Vec<Value>, roots: &mut Vec<Value>) {
        kernel_cleanup::drain_frame_iterators(self, iterators, roots);
    }

    pub(super) fn queue_discard_frames(&mut self, frames: CapturedFrames) {
        kernel_cleanup::queue_discard_frames(self, frames);
    }
}
