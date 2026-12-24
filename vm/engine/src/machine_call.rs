//! Calls, tail-call frame reuse, loops, branches, and task awaiting for the Engine.

#[cfg(feature = "wasm-region-emit")]
use std::mem;

use flick_core::ir::memory;

use flick_vm_core::flat::cold::ColdObject;
use flick_vm_core::flat::{FlatVal, OBJ_COLD, word0_kind, word1_aux_id};
use flick_vm_core::{Data, Error};
use flick_vm_kernel::value::KernelValue;

use super::machine::{ColdEnd, End, Frame, GlobalState, Machine};
use super::opcode::{MAX_TAIL_ARGS, StackNeed};

impl Machine<'_, '_> {
    pub(super) fn push_call(
        &mut self,
        code: usize,
        args: impl IntoIterator<Item = FlatVal, IntoIter: ExactSizeIterator>,
        end: End,
    ) -> Result<(), Error> {
        let args = args.into_iter();
        let actual = args.len();
        let function = &self.image.functions[code];
        if actual != function.params.len() {
            let mut roots = Vec::new();
            for arg in args {
                KernelValue::push_roots(arg, &mut roots);
            }
            self.drain_end_roots(end, &mut roots);
            self.heap.drop_values(roots)?;
            return Err(Error::ArgumentCount {
                expected: function.params.len(),
                actual,
            });
        }
        if let Err(err) = self.check_stack_depth(1) {
            let mut roots = Vec::new();
            for arg in args {
                KernelValue::push_roots(arg, &mut roots);
            }
            self.drain_end_roots(end, &mut roots);
            self.heap.drop_values(roots)?;
            return Err(err);
        }
        #[cfg(feature = "wasm-region-emit")]
        if self.pending_handler.is_none()
            && self.sandbox.abort.is_none()
            && matches!(end, End::Top | End::Store(_) | End::Global { .. })
            && self.has_native_region(code)
        {
            let args_vec: Vec<FlatVal> = args.collect();
            if let Some(res_reg) = self.try_run_native_region(code, &args_vec, 1) {
                let mut roots = Vec::new();
                for arg in args_vec {
                    KernelValue::push_roots(arg, &mut roots);
                }
                self.heap.drop_values(roots)?;
                self.pending = Some(res_reg);
                return self.deliver_end(end);
            }
            let base = self.registers.len();
            self.registers
                .resize_with(base + function.slots, || FlatVal::UNINIT);
            for (&slot, arg) in function.params.iter().zip(args_vec) {
                self.registers[base + slot] = arg;
            }
            self.frames
                .push(Frame::new(code, base, self.current_evidence, end));
            return Ok(());
        }
        let base = self.registers.len();
        // only the code of a selection asks its frame for the recovery
        let recovery_id = match &end {
            End::RecoverySelection { id } | End::RecoveryHelper { id, .. }
                if function.reserve.is_none() =>
            {
                Some(*id)
            }
            _ => None,
        };
        if let Some(mut need) = function.reserve {
            if !Self::is_tail_safe_end(&end) {
                // its first tail call leaves this frame in place
                need.frames += 1;
                need.registers += function.slots;
            }
            self.reserve_stack(need, self.frames.len(), base);
        }
        self.registers
            .resize_with(base + function.slots, || FlatVal::UNINIT);
        for (&slot, arg) in function.params.iter().zip(args) {
            self.registers[base + slot] = arg;
        }
        self.frames.push(Frame::with_recovery(
            code,
            base,
            recovery_id,
            self.current_evidence,
            end,
        ));
        Ok(())
    }

    /// Takes the stack that a function whose frame has the number `frame` and
    /// starts at `base` may use, so that nothing it calls asks for more.
    #[cold]
    pub(super) fn reserve_stack(&mut self, need: StackNeed, frame: usize, base: usize) {
        let frames = (frame + need.frames).saturating_sub(self.frames.len());
        self.frames.reserve(frames);
        let registers = (base + need.registers).saturating_sub(self.registers.len());
        self.registers.reserve(registers);
        self.scratch.reserve(MAX_TAIL_ARGS);
    }

    pub(super) fn is_tail_safe_end(end: &End) -> bool {
        !matches!(
            end,
            End::RecoverySelection { .. } | End::RecoveryHelper { .. } | End::StoreMulti { .. }
        )
    }

    fn can_tail_call(&self) -> bool {
        let frame = self.frame();
        !frame.has_tail_blockers()
            && Self::is_tail_safe_end(&frame.end)
            && self.registers[frame.base..].iter().all(|v| v.is_uninit())
    }

    #[cfg_attr(
        not(feature = "wasm-region-emit"),
        expect(
            clippy::unnecessary_wraps,
            reason = "returns Result when wasm-region-emit is enabled"
        )
    )]
    pub(super) fn reuse_frame(
        &mut self,
        code: usize,
        values: impl IntoIterator<Item = FlatVal>,
    ) -> Result<(), Error> {
        #[cfg(feature = "wasm-region-emit")]
        {
            let param_len = self.image.functions[code].params.len();
            if self.pending_handler.is_none()
                && self.sandbox.abort.is_none()
                && self.has_native_region(code)
            {
                let mut vals: Vec<FlatVal> = values.into_iter().collect();
                if vals.len() >= param_len && vals[..param_len].iter().all(|v| v.is_occupied()) {
                    let mut args_vec = Vec::with_capacity(param_len);
                    for slot in vals.iter_mut().take(param_len) {
                        args_vec.push(mem::replace(slot, FlatVal::UNINIT));
                    }
                    if let Some(res_reg) = self.try_run_native_region(code, &args_vec, 0) {
                        let mut roots = Vec::new();
                        for arg in args_vec {
                            KernelValue::push_roots(arg, &mut roots);
                        }
                        for arg in vals {
                            KernelValue::push_roots(arg, &mut roots);
                        }
                        self.heap.drop_values(roots)?;
                        return self.return_reg(res_reg);
                    }
                    for (slot, arg) in vals.iter_mut().take(param_len).zip(args_vec) {
                        *slot = arg;
                    }
                }
                let base = self.frame().base;
                let evidence = self.current_evidence;
                let function = &self.image.functions[code];
                self.registers
                    .resize_with(base + function.slots, || FlatVal::UNINIT);
                for (&slot, value) in function.params.iter().zip(vals) {
                    self.registers[base + slot] = value;
                }
                let frame = self.frame_mut();
                frame.code = code;
                frame.pc = 0;
                frame.evidence = evidence;
                return Ok(());
            }
        }
        let base = self.frame().base;
        let evidence = self.current_evidence;
        let function = &self.image.functions[code];
        if let Some(need) = function.reserve {
            self.reserve_stack(need, self.frames.len() - 1, base);
        }
        self.registers
            .resize_with(base + function.slots, || FlatVal::UNINIT);
        for (&slot, value) in function.params.iter().zip(values) {
            self.registers[base + slot] = value;
        }
        let frame = self.frame_mut();
        frame.code = code;
        frame.pc = 0;
        frame.evidence = evidence;
        Ok(())
    }

    pub(super) fn call_registers(
        &mut self,
        code: usize,
        args: &[usize],
        dst: usize,
        tail: bool,
    ) -> Result<(), Error> {
        if tail && args.len() <= MAX_TAIL_ARGS && self.can_tail_call_after_args(args) {
            let mut values = [const { FlatVal::UNINIT }; MAX_TAIL_ARGS];
            for (&src, slot) in args.iter().zip(&mut values) {
                *slot = self.take_reg(src)?;
            }
            return self.reuse_frame(code, values);
        }
        let end = match self.frame().recovery_id() {
            Some(id) => End::RecoveryHelper { id, dst },
            None => End::Store(dst),
        };
        self.push_call_slots(code, args, end)
    }

    /// Calls `code` with the values of the slots `args`.
    pub(super) fn push_call_slots(
        &mut self,
        code: usize,
        args: &[usize],
        end: End,
    ) -> Result<(), Error> {
        if args.len() <= MAX_TAIL_ARGS {
            let mut values = [const { FlatVal::UNINIT }; MAX_TAIL_ARGS];
            for (&src, slot) in args.iter().zip(&mut values) {
                *slot = self.take_reg(src)?;
            }
            return self.push_call(code, values.into_iter().take(args.len()), end);
        }
        let mut values = Vec::with_capacity(args.len());
        for &slot in args {
            values.push(self.take_reg(slot)?);
        }
        self.push_call(code, values, end)
    }

    pub(super) fn can_tail_call_after_args(&self, args: &[usize]) -> bool {
        let frame = self.frame();
        if frame.has_tail_blockers() || !Self::is_tail_safe_end(&frame.end) {
            return false;
        }
        let occupied = self.registers[frame.base..]
            .iter()
            .filter(|slot| slot.is_occupied())
            .count();
        occupied == args.len()
    }

    pub(super) fn apply_reg(
        &mut self,
        callee: FlatVal,
        argument: FlatVal,
        end: End,
        tail: bool,
    ) -> Result<(), Error> {
        if callee.is_ptr()
            && let Ok(ptr) = self.heap.check_ptr(callee)
            && word0_kind(self.heap.word0(ptr)) == OBJ_COLD
            && let Some(ColdObject::Leaf(leaf)) =
                self.heap.cold_get(word1_aux_id(self.heap.word1(ptr)))
        {
            match &**leaf {
                Data::Continuation { execution, id } => {
                    return self.apply_continuation(callee, argument, *execution, *id, end, tail);
                }
                Data::MaskRestore {
                    execution,
                    outer_mask,
                } => {
                    let exec = *execution;
                    let mask = *outer_mask;
                    if exec != self.execution {
                        let mut roots = Vec::new();
                        KernelValue::push_roots(callee, &mut roots);
                        KernelValue::push_roots(argument, &mut roots);
                        self.drain_end_roots(end, &mut roots);
                        self.heap.drop_values(roots)?;
                        return Err(Error::ForeignClosure);
                    }
                    self.drop_reg(callee)?;
                    let masked = self.heap.alloc_masked_task(mask, argument);
                    self.pending = Some(masked);
                    return self.deliver_end(end);
                }
                _ => {}
            }
        }
        let code = match self.checked_closure(callee) {
            Ok(code) => code,
            Err(err) => {
                let mut roots = Vec::new();
                KernelValue::push_roots(callee, &mut roots);
                KernelValue::push_roots(argument, &mut roots);
                self.drain_end_roots(end, &mut roots);
                self.heap.drop_values(roots)?;
                return Err(err);
            }
        };
        if tail && matches!(end, End::Store(_)) && self.can_tail_call() {
            self.reuse_frame(code, [callee, argument])
        } else {
            self.push_call(code, [callee, argument], end)
        }
    }

    pub(super) fn checked_closure(&self, callee: FlatVal) -> Result<usize, Error> {
        let code = if let Some((code_idx, _)) = callee.as_static_closure() {
            code_idx as usize
        } else if callee.is_ptr() {
            let (execution, code) = self.heap.closure_meta(callee)?;
            if execution != self.execution {
                return Err(Error::ForeignClosure);
            }
            *self
                .image
                .code_indices
                .get(&code)
                .ok_or(Error::InvalidProgram(memory::Error::UnknownCode(code)))?
        } else {
            return Err(Error::ExpectedClosure);
        };
        let expected = self.image.functions[code].params.len();
        if expected != 2 {
            return Err(Error::ArgumentCount {
                expected,
                actual: 2,
            });
        }
        Ok(code)
    }

    pub(super) fn try_fast_global_at(
        &mut self,
        base: usize,
        dst: usize,
        id: usize,
    ) -> Option<Result<(), Error>> {
        let GlobalState::Ready(val) = self.globals[id] else {
            return None;
        };
        if !val.is_ptr() && !val.is_reuse_null() {
            return Some(self.store_reg_at(base, dst, val));
        }
        if let Err(err) = self.heap.admit_ordinary(val) {
            return Some(Err(err));
        }
        match self.heap.dup(val) {
            Ok(dup) => Some(self.store_reg_at(base, dst, dup)),
            Err(err) => Some(Err(err)),
        }
    }

    pub(super) fn load_global(&mut self, id: usize, dst: usize) -> Result<(), Error> {
        match &self.globals[id] {
            GlobalState::Ready(reg) => {
                let val = *reg;
                self.heap.admit_ordinary(val)?;
                let dup = self.heap.dup(val)?;
                self.store_reg(dst, dup)
            }
            GlobalState::Initializing => {
                Err(Error::GlobalCycle(self.image.global_names[id].clone()))
            }
            GlobalState::Empty => {
                self.globals[id] = GlobalState::Initializing;
                self.push_call(self.image.globals[id], [], End::Global { id, dst })
            }
        }
    }

    pub(super) fn return_reg(&mut self, reg: FlatVal) -> Result<(), Error> {
        let is_recovery = matches!(
            self.frame().end,
            End::RecoverySelection { .. } | End::RecoveryHelper { .. }
        );
        self.pending = Some(reg);
        if is_recovery {
            self.heap.admit_not_reuse_token(reg)?;
        } else {
            self.heap.admit_ordinary(reg)?;
        }
        let mut frame = self.frames.pop().expect("returning frame");
        let base = frame.base;
        let has_heap = self.registers[base..].iter().any(FlatVal::needs_heap_drop);
        if has_heap {
            self.release_registers(base)?;
        } else {
            self.registers.truncate(base);
        }
        let gen_frames = self.release_frame_resources(&mut frame)?;
        self.restore_evidence();
        self.deliver_end(frame.end)?;
        self.queue_discard_frames(gen_frames);
        Ok(())
    }

    pub(super) fn deliver_end(&mut self, end: End) -> Result<(), Error> {
        match end {
            End::Top => {
                self.attn.set_top_opt(self.pending.take());
            }
            End::Store(dst) | End::FunctionBoundary { dst } => {
                let reg = self.pending.take().expect("returned value");
                self.store_reg(dst, reg)?;
            }
            End::StoreMulti { .. } => {
                if let Some(reg) = self.pending.take() {
                    KernelValue::push_roots(reg, &mut self.scratch);
                }
                return Err(Error::UnsupportedOperation("multi-return arity mismatch"));
            }
            End::Global { id, dst } => {
                let reg = self.pending.take().expect("global value");
                if !matches!(self.globals[id], GlobalState::Ready(_)) {
                    let cached = self.dup_reg(reg)?;
                    self.globals[id] = GlobalState::Ready(cached);
                }
                if dst == usize::MAX {
                    self.attn.set_top(reg);
                } else {
                    self.store_reg(dst, reg)?;
                }
            }
            End::CliStep { state, dst } => self.complete_cli_step(*state, dst)?,
            End::ListSort { state, dst } => self.complete_list_sort_step(state, dst)?,
            End::ListCb { state, dst } => self.complete_list_cb_step(state, dst)?,
            End::GeneratorStep { gen_id, dst } => {
                let ignored = self.pending.take().expect("generator return");
                self.drop_reg(ignored)?;
                self.finish_lazy_generator_eof(gen_id, dst)?;
            }
            End::RecoverySelection { id } => self.complete_recovery(id)?,
            End::RecoveryHelper { id, dst } => {
                let reg = self.pending.take().expect("helper result");
                self.store_transport(dst, reg, id)?;
            }
            End::Handle { activation, dst } => self.handler_returned(activation, dst)?,
            End::Discontinue { cont_id, dst } => self.discontinue_returned(cont_id, dst)?,
            End::Invocation(id) => {
                self.invocations
                    .get_mut(&id)
                    .expect("running invocation")
                    .callee = self.pending.take();
                self.attn.set_ready(id);
            }
            End::Cold(cold) => self.deliver_cold_end(*cold)?,
            other => self.deliver_scope_end(other)?,
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn deliver_cold_end(&mut self, cold: ColdEnd) -> Result<(), Error> {
        match cold {
            ColdEnd::Modify {
                cell_id,
                cell_val,
                dst,
            } => self.complete_modify(cell_id, cell_val, dst)?,
            ColdEnd::Loop(state) => {
                let ignored = self.pending.take().expect("loop iteration value");
                self.drop_reg(ignored)?;
                self.restart_loop(state)?;
            }
            ColdEnd::GenerateStrict { items, dst, .. } => {
                let ignored = self.pending.take().expect("generator return");
                self.drop_reg(ignored)?;
                self.finish_generate_strict(dst, &items)?;
            }
            ColdEnd::LazyComplete { lazy_id, dst, .. } => self.complete_lazy_ok(lazy_id, dst)?,
            ColdEnd::Try { selector, dst } => {
                self.pending_handler = Some(selector);
                let sel = self.pending_handler.take().expect("unused selector");
                self.drop_reg(sel)?;
                let reg = self.pending.take().expect("try result");
                self.store_reg(dst, reg)?;
            }
            ColdEnd::RecoveryBody {
                dst,
                owner,
                evidence,
            } => {
                self.current_owner = owner;
                self.current_evidence = evidence;
                let reg = self.pending.take().expect("selected body result");
                self.store_reg(dst, reg)?;
            }
            #[cfg(not(target_arch = "wasm32"))]
            ColdEnd::NativeCallback {
                req_id,
                mut remaining_args,
            } => {
                let reg = self.pending.take().expect("native callback return");
                if let Some(next_arg) = remaining_args.pop_front() {
                    self.apply_reg(
                        reg,
                        next_arg,
                        End::cold(ColdEnd::NativeCallback {
                            req_id,
                            remaining_args,
                        }),
                        false,
                    )?;
                } else {
                    self.native_cb_result = Some((req_id, Ok(reg)));
                }
            }
            other => self.deliver_scope_end(End::cold(other))?,
        }
        Ok(())
    }
}
