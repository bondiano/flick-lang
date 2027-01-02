//! Engine register helpers, operand staging, frame resource teardown, and
//! `flick-vm-kernel` cleanup adapters.

use std::mem;

use flick_core::ir::Pat;
use flick_vm_core::flat::{
    FlatCause, FlatHeap, FlatId, FlatVal, ShapeId, TagId, patterns as flat_patterns,
};
use flick_vm_core::{DefectSpec, Error};
use flick_vm_kernel::SavedHeapLimit;
use flick_vm_kernel::cleanup::{self as kernel_cleanup, CleanupGeneratorMap, CleanupHost};
use flick_vm_kernel::value::{KernelLanguageExit, KernelOutcome, KernelValue};

use super::machine::{
    CapturedFrames, ColdEnd, Discard, End, Frame, GlobalState, GuardMode, Machine, MemoRestore,
};

impl CleanupHost for Machine<'_, '_> {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;
    type Heap = FlatHeap;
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

    fn k_heap(&self) -> &FlatHeap {
        self.heap
    }

    fn k_heap_mut(&mut self) -> &mut FlatHeap {
        self.heap
    }

    fn k_heap_and_fuel_mut(&mut self) -> (&mut FlatHeap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn k_scratch_mut(&mut self) -> &mut Vec<FlatVal> {
        &mut self.scratch
    }

    fn k_push_scratch(&mut self, val: FlatVal) {
        self.scratch.push(val);
    }

    fn k_pop_scratch(&mut self) -> Option<FlatVal> {
        self.scratch.pop()
    }

    fn k_take_pending(&mut self) -> Option<FlatVal> {
        self.pending.take()
    }

    fn k_set_pending_val(&mut self, val: FlatVal) {
        self.pending = Some(val);
    }

    fn k_materialize_val(&mut self, val: FlatVal) -> FlatVal {
        val
    }

    fn k_failure_ref(&self) -> Option<&FlatCause> {
        self.attn.failure()
    }

    fn k_take_failure(&mut self) -> Option<FlatCause> {
        self.attn.take_failure()
    }

    fn k_set_failure_unelected(&mut self, cause: FlatCause) {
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

    fn k_generators_mut(
        &mut self,
    ) -> &mut CleanupGeneratorMap<CapturedFrames, usize, usize, FlatVal> {
        &mut self.generators
    }

    fn k_extend_captured(target: &mut CapturedFrames, more: CapturedFrames) {
        Self::extend_captured(target, more);
    }

    fn k_drain_captured_roots(&mut self, frames: CapturedFrames, roots: &mut Vec<FlatVal>) {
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
    pub(super) fn finish(
        &mut self,
        result: Result<KernelLanguageExit<FlatVal, FlatCause>, Error>,
    ) -> KernelOutcome<FlatVal, FlatCause> {
        // the end of the run takes the buffers away, and its finalizers fill new ones
        self.note_storage(self.parked_fibers.len());
        let outcome = kernel_cleanup::finish(self, result);
        self.note_storage(self.parked_fibers.len());
        outcome
    }

    pub(super) fn report_exit(
        &mut self,
        exit: KernelLanguageExit<FlatVal, FlatCause>,
    ) -> Result<KernelOutcome<FlatVal, FlatCause>, Error> {
        kernel_cleanup::report_exit(self, exit)
    }

    #[inline]
    pub(super) fn dup_reg(&mut self, reg: FlatVal) -> Result<FlatVal, Error> {
        if reg.is_ptr() {
            self.heap.dup(reg)
        } else {
            Ok(reg)
        }
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    #[cfg_attr(
        not(target_arch = "wasm32"),
        expect(
            clippy::inline_always,
            reason = "hot Dup instruction fast path inlined into batched Engine dispatch"
        )
    )]
    pub(super) fn dup_slot_at(&mut self, base: usize, src: usize) -> Result<FlatVal, Error> {
        let reg = self.registers[base + src];
        if reg.is_uninit() {
            return Err(Error::NoToken(u32::try_from(src).unwrap_or(u32::MAX)));
        }
        if reg.is_ptr() {
            self.heap.dup(reg)
        } else {
            Ok(reg)
        }
    }

    #[inline]
    pub(super) fn drop_reg(&mut self, reg: FlatVal) -> Result<(), Error> {
        if reg.is_ptr() {
            self.heap.drop_val(reg)
        } else {
            Ok(())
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

    pub(super) fn detach_frame_vars(&mut self, vars: Vec<FlatVal>, roots: &mut Vec<FlatVal>) {
        kernel_cleanup::detach_frame_vars(self.heap, vars, roots);
    }

    pub(super) fn drain_captured_roots(
        &mut self,
        captured: CapturedFrames,
        roots: &mut Vec<FlatVal>,
    ) {
        for reg in captured.registers {
            KernelValue::push_roots(reg, roots);
        }
        self.leave_scratch(roots);
        for frame in captured.frames {
            if let Some(mut extras) = frame.extras {
                self.detach_frame_vars(mem::take(&mut extras.vars), roots);
                self.drain_frame_iterators(mem::take(&mut extras.iterators), roots);
                if let Some(sid) = extras.scratch_scope.take() {
                    let _ = self.heap.pop_scratch_scope(sid);
                }
            }
            self.drain_end_roots(frame.end, roots);
        }
    }

    pub(super) fn cleanup(&mut self) -> Result<(), Error> {
        let mut roots = mem::take(&mut self.scratch);
        if let Some(reg) = self.pending.take() {
            KernelValue::push_roots(reg, &mut roots);
        }
        if let Some(cause) = self.attn.take_failure() {
            roots.push(cause.into_val());
        }
        if let Some(reg) = self.pending_handler.take() {
            KernelValue::push_roots(reg, &mut roots);
        }
        if let Some(reg) = self.attn.take_top() {
            KernelValue::push_roots(reg, &mut roots);
        }
        roots.extend(self.arguments.drain(..));
        for reg in mem::take(&mut self.registers) {
            KernelValue::push_roots(reg, &mut roots);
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
            roots.push(state.original.into_val());
        }
        for global in mem::take(&mut self.globals) {
            if let GlobalState::Ready(reg) = global {
                KernelValue::push_roots(reg, &mut roots);
            }
        }
        for reg in mem::take(&mut self.pool_cache) {
            KernelValue::push_roots(reg, &mut roots);
        }
        let mut owner_err = None;
        for owner in (0..self.owners.len()).rev() {
            if let Err(err) = self.close_owner(owner) {
                owner_err.get_or_insert(err);
            }
        }
        self.detach_root_cells_and_lazies(&mut roots, &mut owner_err);
        let mut cold_http = Vec::new();
        self.host_services.take_http_handlers(&mut cold_http);
        let released = self.heap.drop_values(roots);
        let scratch_closed = self.heap.pop_all_scratch_scopes();
        while self.heap.pop_dropped_continuation(self.execution).is_some() {}
        let cold_owned = mem::take(&mut self.host_cold_owned);
        self.host_cold_reverse.clear();
        if let Some(cold) = self.host_cold_heap.as_mut() {
            let _ = cold.drop_values(cold_http);
            let _ = cold.drop_values(cold_owned);
        }
        owner_err.map_or(released.and(scratch_closed), Err)
    }

    pub(super) fn eval_match_flag(
        &mut self,
        object: usize,
        pattern: &Pat,
        code: usize,
        pc: usize,
    ) -> Result<bool, Error> {
        let receiver = self.peek_value_rep(object)?;
        let aux = self.flat_tables().fn_aux[code][pc] as usize;
        if let Some(fallback) = &self.fallback_flat_tables {
            if let Some(pat) = fallback.patterns.get(aux) {
                return flat_patterns::test_compiled(self.heap, receiver, pat, &mut self.fuel);
            }
        } else if let Some(pat) = self.image.flat_tables.patterns.get(aux) {
            return flat_patterns::test_compiled(self.heap, receiver, pat, &mut self.fuel);
        }
        flat_patterns::test_only(self.heap, receiver, pattern, &mut self.fuel)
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
        let scratch = extras.scratch_scope.take();
        let res = kernel_cleanup::release_frame_resources(
            self,
            vars,
            iterators,
            CapturedFrames::default(),
        );
        if let Some(sid) = scratch {
            let pop_res = self.heap.pop_scratch_scope(sid);
            return res.and_then(|frames| pop_res.map(|()| frames));
        }
        res
    }

    /// Takes the values of scratch arenas out of `roots`, which are released
    /// only after the arenas of their frames are gone.
    pub(super) fn leave_scratch(&self, roots: &mut Vec<FlatVal>) {
        roots.retain(|&val| !self.heap.is_scratch(val));
    }

    pub(super) fn ensure_frame_scratch_scope(&mut self) -> u64 {
        if let Some(sid) = self.frame().scratch_scope() {
            return sid;
        }
        let sid = self.heap.push_scratch_scope();
        self.frame_mut().set_scratch_scope(Some(sid));
        sid
    }

    pub(super) fn reset_or_pop_frame_scratch(&mut self, next_code: usize) -> Result<(), Error> {
        let Some(sid) = self.frame().scratch_scope() else {
            return Ok(());
        };
        if next_code == self.frame().code {
            self.heap.reset_scratch_scope(sid)
        } else {
            self.frame_mut().set_scratch_scope(None);
            self.heap.pop_scratch_scope(sid)
        }
    }

    /// Completes `return_reg` teardown, recycling a `while`-loop frame's
    /// scratch arena scope (resetting + freeing spike slabs) across `ColdEnd::Loop`
    /// restarts without re-allocating slabs or `Box<FrameExtras>`.
    pub(super) fn finish_return_with_scratch(&mut self, mut frame: Frame) -> Result<(), Error> {
        let is_loop_end = matches!(
            &frame.end,
            End::Cold(cold) if matches!(cold.as_ref(), ColdEnd::Loop(_))
        );
        let recycled_scope = if is_loop_end {
            frame
                .extras
                .as_deref_mut()
                .and_then(|extras| extras.scratch_scope.take())
        } else {
            None
        };
        let prev_code = frame.code;
        let gen_frames = match self.release_frame_resources(&mut frame) {
            Ok(frames) => frames,
            Err(err) => {
                if let Some(sid) = recycled_scope {
                    let _ = self.heap.pop_scratch_scope(sid);
                }
                return Err(err);
            }
        };
        if let Some(sid) = recycled_scope
            && let Err(err) = self.heap.reset_scratch_scope(sid)
        {
            let _ = self.heap.pop_scratch_scope(sid);
            return Err(err);
        }
        self.restore_evidence();
        let delivered = self.deliver_end(frame.end);
        if let Some(sid) = recycled_scope {
            if delivered.is_ok()
                && let Some(top) = self.frames.last_mut()
                && top.code == prev_code
                && top.scratch_scope().is_none()
            {
                if let Some(mut extras) = frame.extras.take()
                    && top.extras.is_none()
                {
                    extras.scratch_scope = Some(sid);
                    top.extras = Some(extras);
                } else {
                    top.set_scratch_scope(Some(sid));
                }
            } else {
                let pop_res = self.heap.pop_scratch_scope(sid);
                if delivered.is_ok() {
                    pop_res?;
                }
            }
        }
        self.queue_discard_frames(gen_frames);
        delivered
    }

    fn can_use_scratch_plan(&self, guard_globals: &[(usize, usize)]) -> bool {
        self.guard_mode == GuardMode::Normal
            && !self.attn.has_debug()
            && self.sandbox.max_stack_depth.is_none()
            && self.heap.byte_limit().is_none()
            && !matches!(self.sandbox.saved_heap_limit, SavedHeapLimit::Restore(_))
            && self.frame().recovery_id().is_none()
            && self.direct_guards_hold(guard_globals)
    }

    pub(super) fn try_alloc_scratch_construct(
        &mut self,
        code: usize,
        pc: usize,
        tag_id: TagId,
        ordinary_fields: usize,
    ) -> Option<FlatVal> {
        let plan = self.image.arena_plans.get(&code)?;
        if !plan.sites.contains(&pc) || !self.can_use_scratch_plan(&plan.guard_globals) {
            return None;
        }
        let sid = self.ensure_frame_scratch_scope();
        let val = self
            .heap
            .alloc_scratch_tagged(sid, tag_id, ordinary_fields, &self.scratch);
        self.scratch.clear();
        Some(val)
    }

    pub(super) fn alloc_record_or_scratch(
        &mut self,
        code: usize,
        pc: usize,
        shape: ShapeId,
        fields: &[FlatVal],
    ) -> FlatVal {
        if let Some(plan) = self.image.arena_plans.get(&code)
            && plan.sites.contains(&pc)
            && self.can_use_scratch_plan(&plan.guard_globals)
        {
            let sid = self.ensure_frame_scratch_scope();
            return self.heap.alloc_scratch_record(sid, shape, fields);
        }
        self.heap.alloc_record_shaped(shape, fields)
    }

    pub(super) fn drain_frame_iterators(
        &mut self,
        iterators: Vec<FlatVal>,
        roots: &mut Vec<FlatVal>,
    ) {
        kernel_cleanup::drain_frame_iterators(self, iterators, roots);
    }

    pub(super) fn queue_discard_frames(&mut self, frames: CapturedFrames) {
        kernel_cleanup::queue_discard_frames(self, frames);
    }
}
