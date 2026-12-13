//! Register/value helpers, operand evaluation, frame resource release, and
//! leak-free execution cleanup for the Engine.

use std::mem;

use flick_core::ir::Pat;

use flick_vm_core::{
    Data, DefectSpec, Error, IteratorState, LanguageExit, ProgramOutcome, Reason, Value, patterns,
};

use super::machine::{Frame, GlobalState, Machine, RegVal};
use super::machine_generators::GeneratorRun;
use super::machine_layers::MemoRestore;
use super::machine_unwind::{CapturedFrames, Discard, TransferNext};

impl Machine<'_, '_> {
    pub(super) fn finish(&mut self, result: Result<LanguageExit, Error>) -> ProgramOutcome {
        let outcome = match result.and_then(|exit| self.report_exit(exit)) {
            Ok(outcome) => outcome,
            Err(error) => ProgramOutcome::Fault(error),
        };
        if let Err(error) = self.cleanup() {
            let _ = outcome.release(self.heap);
            self.restore_heap_limit();
            return ProgramOutcome::Fault(error);
        }
        self.restore_heap_limit();
        outcome
    }

    pub(super) fn report_exit(&mut self, exit: LanguageExit) -> Result<ProgramOutcome, Error> {
        match exit {
            LanguageExit::Success(value) => {
                self.scratch.push(value);
                self.heap
                    .admit_ordinary(self.scratch.last().expect("success root"))?;
                Ok(ProgramOutcome::Returned(
                    self.scratch.pop().expect("ordinary success"),
                ))
            }
            LanguageExit::Failure(cause) => {
                self.attn.set_failure(cause);
                if self
                    .heap
                    .ordinary_failure(self.attn.failure().expect("failure root"))?
                    .is_some()
                {
                    Ok(ProgramOutcome::Raised(self.take_failure_payload()?))
                } else {
                    Ok(ProgramOutcome::Failed(
                        self.attn.take_failure().expect("failure root"),
                    ))
                }
            }
        }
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
        let payload = self.scratch.last().expect("staged typed payload");
        let cause = self.heap.cause(&[Reason::Fail(payload)], &mut self.fuel)?;
        self.attn.set_failure(cause);
        self.failure_elected = false;
        self.release_operands()
    }

    pub(super) fn raise_defect(&mut self, spec: DefectSpec) -> Result<(), Error> {
        self.charge_fuel(1)?;
        let defect = self.heap.allocate(Data::Defect(spec));
        self.scratch.push(defect);
        let payload = self.scratch.last().expect("staged defect");
        let cause = self.heap.cause(&[Reason::Die(payload)], &mut self.fuel)?;
        self.attn.set_failure(cause);
        self.failure_elected = false;
        self.release_operands()
    }

    pub(super) fn charge_fuel(&mut self, amount: usize) -> Result<(), Error> {
        let cost = u64::try_from(amount).unwrap_or(u64::MAX);
        self.fuel = self.fuel.checked_sub(cost).ok_or(Error::OutOfFuel)?;
        Ok(())
    }

    pub(super) fn prepare_failure(&mut self) -> Result<(), Error> {
        if self.failure_elected {
            return Ok(());
        }
        let cause = self.attn.failure().expect("failure root");
        if let Some(elected) = self.heap.elect_failure(cause, &mut self.fuel)? {
            let original = self
                .attn
                .replace_failure(elected)
                .expect("original failure");
            self.heap.drop_cause(original)?;
        }
        self.failure_elected = true;
        Ok(())
    }

    pub(super) fn take_failure_payload(&mut self) -> Result<Value, Error> {
        self.charge_fuel(1)?;
        let rep = self
            .heap
            .ordinary_failure(self.attn.failure().expect("failure root"))?
            .expect("singleton ordinary Fail")
            .representation();
        let dup = self.heap.dup(&rep)?;
        self.pending = Some(RegVal::from_value(dup));
        self.heap
            .drop_cause(self.attn.take_failure().expect("failure root"))?;
        let reg = self.pending.take().expect("staged payload value");
        Ok(reg.into_non_closure_value())
    }

    pub(super) fn detach_frame_vars(&mut self, vars: Vec<Value>, roots: &mut Vec<Value>) {
        for root in &vars {
            if let Value::Object(token) = root
                && let Ok(object) = self.heap.object_mut(token.id())
                && let Data::Var { contents, .. } = &mut object.data
            {
                roots.extend(contents.take());
            }
        }
        roots.extend(vars);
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
        for slot in mem::take(&mut self.generators).into_values() {
            match slot.run {
                GeneratorRun::Fresh { seq, .. } => roots.push(seq),
                GeneratorRun::Suspended { frames, .. } => {
                    self.drain_captured_roots(frames, &mut roots);
                }
                GeneratorRun::Running | GeneratorRun::Done => {}
            }
        }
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
        if extras.vars.is_empty() && extras.iterators.is_empty() {
            return Ok(CapturedFrames::default());
        }
        let mut roots = Vec::new();
        self.detach_frame_vars(mem::take(&mut extras.vars), &mut roots);
        let mut gen_frames = CapturedFrames::default();
        for root in &extras.iterators {
            if let Value::Object(token) = root
                && let Ok(object) = self.heap.object_mut(token.id())
                && let Data::Iterator { state, .. } = &mut object.data
            {
                let prev = mem::replace(state, IteratorState::Exhausted);
                match prev {
                    IteratorState::List { backing, .. } => roots.push(backing),
                    IteratorState::Generator { id } => {
                        if let Some(slot) = self.generators.remove(&id) {
                            match slot.run {
                                GeneratorRun::Fresh { seq, .. } => roots.push(seq),
                                GeneratorRun::Suspended { frames, .. } => {
                                    Self::extend_captured(&mut gen_frames, frames);
                                }
                                GeneratorRun::Running | GeneratorRun::Done => {}
                            }
                        }
                    }
                    IteratorState::Exhausted => {}
                }
            }
        }
        roots.extend(mem::take(&mut extras.iterators));
        self.heap.drop_values(roots)?;
        Ok(gen_frames)
    }

    pub(super) fn drain_frame_iterators(&mut self, iterators: Vec<Value>, roots: &mut Vec<Value>) {
        for root in &iterators {
            if let Value::Object(token) = root
                && let Ok(object) = self.heap.object_mut(token.id())
                && let Data::Iterator { state, .. } = &mut object.data
            {
                let prev = mem::replace(state, IteratorState::Exhausted);
                match prev {
                    IteratorState::List { backing, .. } => roots.push(backing),
                    IteratorState::Generator { id } => {
                        if let Some(slot) = self.generators.remove(&id) {
                            match slot.run {
                                GeneratorRun::Fresh { seq, .. } => roots.push(seq),
                                GeneratorRun::Suspended { frames, .. } => {
                                    self.drain_captured_roots(frames, roots);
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

    pub(super) fn queue_discard_frames(&mut self, frames: CapturedFrames) {
        if frames.frames.is_empty() {
            return;
        }
        let next = if let Some(prev) = self.attn.take_discard() {
            TransferNext::Chain(Box::new(prev))
        } else {
            let saved_failure = self.attn.take_failure();
            if saved_failure.is_some() {
                self.failure_elected = false;
            }
            TransferNext::ResumeRunning {
                saved_failure,
                propagate_exit: false,
            }
        };
        self.attn.set_discard(Discard {
            frames,
            owner: Some(self.current_owner),
            next,
            aborted: false,
        });
    }
}
