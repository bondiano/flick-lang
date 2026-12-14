//! Engine adapters for `flick-vm-kernel` typed-error recovery, failure
//! election, interrupted-handler skipping, control-flow loops, and unwinding.

use std::collections::BTreeMap;
use std::mem;

use flick_vm_core::{CauseToken, Error, Heap, Value};
use flick_vm_kernel::recovery::{self as kernel_recovery, RecoveryHost, RecoverySelectorInputs};
use flick_vm_kernel::unwind::classify_option_value;

use super::machine::{
    ColdEnd, Discard, End, GlobalState, LoopState, Machine, OwnerEvidence, RecoveryState, RegVal,
    ScopeOutcome, TransferNext,
};

impl RecoveryHost for Machine<'_, '_> {
    type Val = RegVal;
    type Binding = usize;

    fn r_execution(&self) -> usize {
        self.execution
    }

    fn r_heap(&self) -> &Heap {
        self.heap
    }

    fn r_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn r_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn r_scratch_mut(&mut self) -> &mut Vec<Value> {
        &mut self.scratch
    }

    fn r_current_owner_mut(&mut self) -> &mut usize {
        &mut self.current_owner
    }

    fn r_current_evidence_mut(&mut self) -> &mut Option<OwnerEvidence> {
        &mut self.current_evidence
    }

    fn r_recoveries(&self) -> &BTreeMap<usize, RecoveryState> {
        &self.recoveries
    }

    fn r_recoveries_mut(&mut self) -> &mut BTreeMap<usize, RecoveryState> {
        &mut self.recoveries
    }

    fn r_recovery_selector_inputs(&mut self) -> RecoverySelectorInputs<'_, RegVal, usize> {
        let (failure, failure_elected) =
            self.attn.failure_and_elected_mut(&mut self.failure_elected);
        RecoverySelectorInputs {
            heap: self.heap,
            fuel: &mut self.fuel,
            failure,
            failure_elected,
            recoveries: &mut self.recoveries,
            next_recovery: &mut self.next_recovery,
            pending_handler: &mut self.pending_handler,
            current_owner: self.current_owner,
            current_evidence: self.current_evidence,
        }
    }

    fn r_executing_recovery_id(&self) -> Option<usize> {
        self.frame().recovery_id()
    }

    fn r_checked_closure_rep(&self, rep: &Value) -> Result<(), Error> {
        self.checked_closure(&RegVal::from_value(rep.representation()))
            .map(|_| ())
    }

    fn r_drop_val(&mut self, val: RegVal) -> Result<(), Error> {
        self.drop_reg(val)
    }

    fn r_store_validated_val(&mut self, dst: usize, val: RegVal) -> Result<(), Error> {
        self.store_raw(dst, val);
        Ok(())
    }

    fn r_take_pending(&mut self) -> Option<RegVal> {
        self.pending.take()
    }

    fn r_pending_marker_rep(&self) -> Result<Value, Error> {
        let Some(pending) = self.pending.as_ref() else {
            return Err(Error::ExpectedRecoveryResult);
        };
        pending
            .value_rep()
            .map_err(|_| Error::ExpectedRecoveryResult)
    }

    fn r_take_opt_failure(&mut self) -> Option<CauseToken> {
        self.attn.take_failure()
    }

    fn r_replace_failure(&mut self, cause: CauseToken) -> Option<CauseToken> {
        self.attn.replace_failure(cause)
    }

    fn r_set_failure_elected(&mut self, cause: CauseToken) {
        self.attn.set_failure(cause);
        self.failure_elected = true;
    }

    fn r_is_failure_elected(&self) -> bool {
        self.failure_elected
    }

    fn r_failure_ref(&self) -> Option<&CauseToken> {
        self.attn.failure()
    }

    fn r_has_sandbox_abort(&self) -> bool {
        self.sandbox.abort.is_some()
    }

    fn r_interrupt_requested(&self) -> Option<u64> {
        self.attn.interrupt_requested()
    }

    fn r_mask_depth(&self) -> usize {
        self.mask_depth
    }

    fn r_apply_recovery_selection(
        &mut self,
        selector: RegVal,
        argument: Value,
        id: usize,
    ) -> Result<(), Error> {
        self.apply_reg(
            selector,
            RegVal::from_value(argument),
            End::RecoverySelection { id },
            false,
        )
    }

    fn r_apply_recovery_body(
        &mut self,
        body: Value,
        dst: usize,
        owner: usize,
        evidence: Option<OwnerEvidence>,
    ) -> Result<(), Error> {
        self.apply_reg(
            RegVal::from_value(body),
            RegVal::Unit,
            End::cold(ColdEnd::RecoveryBody {
                dst,
                owner,
                evidence,
            }),
            false,
        )
    }
}

impl Machine<'_, '_> {
    pub(super) fn enter_loop(
        &mut self,
        dst: usize,
        id: usize,
        code: usize,
        args: &[usize],
    ) -> Result<(), Error> {
        if self.try_run_native_loop(dst, id, code, args)? {
            return Ok(());
        }
        let mut call_args = Vec::with_capacity(args.len());
        for &slot in args {
            call_args.push(self.take_reg(slot)?);
        }
        let mut saved = Vec::with_capacity(call_args.len());
        for arg in &call_args {
            match self.dup_reg(arg) {
                Ok(dup) => saved.push(dup),
                Err(err) => {
                    let mut roots = Vec::new();
                    for r in call_args.into_iter().chain(saved) {
                        Self::reg_into_roots(r, &mut roots);
                    }
                    self.heap.drop_values(roots)?;
                    return Err(err);
                }
            }
        }
        self.push_call(
            code,
            call_args,
            End::cold(ColdEnd::Loop(LoopState {
                id,
                code,
                args: saved,
                dst,
            })),
        )
    }

    pub(super) fn restart_loop(&mut self, state: LoopState) -> Result<(), Error> {
        let mut next_args = Vec::with_capacity(state.args.len());
        for arg in &state.args {
            match self.dup_reg(arg) {
                Ok(dup) => next_args.push(dup),
                Err(err) => {
                    let mut roots = Vec::new();
                    for r in state.args.into_iter().chain(next_args) {
                        Self::reg_into_roots(r, &mut roots);
                    }
                    self.heap.drop_values(roots)?;
                    return Err(err);
                }
            }
        }
        self.push_call(state.code, next_args, End::cold(ColdEnd::Loop(state)))
    }

    pub(super) fn exit_loop(&mut self, id: usize, value: Option<usize>) -> Result<(), Error> {
        let break_val = value.map(|slot| self.take_reg(slot)).transpose()?;
        let target = self
            .frames
            .iter()
            .rposition(|frame| {
                matches!(&frame.end, End::Cold(cold) if matches!(cold.as_ref(), ColdEnd::Loop(state) if state.id == id))
            })
            .ok_or_else(|| Error::MissingLoopTarget(format!("loop#{id}")))?;
        if let Some(val) = break_val {
            let captured = self.split_frames(target);
            let End::Cold(cold) = &captured.frames[0].end else {
                unreachable!("validated loop target");
            };
            let ColdEnd::Loop(state) = cold.as_ref() else {
                unreachable!("validated loop target");
            };
            let dst = state.dst;
            self.bump_handler_epoch();
            self.attn.set_discard(Discard {
                frames: captured,
                owner: None,
                next: TransferNext::DeliverValue {
                    binding: dst,
                    value: val,
                },
                aborted: false,
            });
        } else {
            let mut captured = self.split_frames(target);
            let End::Cold(cold) = mem::replace(&mut captured.frames[0].end, End::DiscardFinalizer)
            else {
                unreachable!("validated loop target");
            };
            let ColdEnd::Loop(state) = *cold else {
                unreachable!("validated loop target");
            };
            self.bump_handler_epoch();
            self.attn.set_discard(Discard {
                frames: captured,
                owner: None,
                next: TransferNext::LoopContinue(state),
                aborted: false,
            });
        }
        Ok(())
    }

    pub(super) fn exec_unwrap_option(&mut self, dst: usize, option: usize) -> Result<(), Error> {
        self.stage_slots(&[option])?;
        if let Some(value) = classify_option_value(self.heap, &self.scratch[0])? {
            return self.finish_primitive(dst, value);
        }
        self.release_operands()?;
        let target = self
            .frames
            .iter()
            .rposition(|f| matches!(f.end, End::FunctionBoundary { .. }))
            .ok_or(Error::MissingFunctionBoundary)?;
        let captured = self.split_frames(target);
        let End::FunctionBoundary { dst: out_dst } = captured.frames[0].end else {
            unreachable!("validated boundary frame");
        };
        self.bump_handler_epoch();
        self.attn.set_discard(Discard {
            frames: captured,
            owner: None,
            next: TransferNext::ReturnNone { binding: out_dst },
            aborted: false,
        });
        Ok(())
    }

    pub(super) fn exec_from_result(&mut self, dst: usize, src: usize) -> Result<(), Error> {
        self.stage_slots(&[src])?;
        match kernel_recovery::unpack_result_value(self.heap, &self.scratch[0])? {
            Ok(value) => self.finish_primitive(dst, value),
            Err(value) => {
                self.scratch.push(value);
                self.raise_ordinary()
            }
        }
    }

    pub(super) fn unwind_frame(&mut self) -> Result<(), Error> {
        let mut frame = self.frames.pop().expect("unwound frame");
        let mut roots = Vec::new();
        for reg in self.registers.drain(frame.base..) {
            Self::reg_into_roots(reg, &mut roots);
        }
        self.heap.drop_values(roots)?;
        let gen_frames = self.release_frame_resources(&mut frame)?;
        self.restore_evidence();
        self.fail_end(frame.end)?;
        self.queue_discard_frames(gen_frames);
        Ok(())
    }

    pub(super) fn fail_end(&mut self, end: End) -> Result<(), Error> {
        match end {
            End::Handle { activation, dst } => {
                if self.sandbox.abort.is_some() {
                    self.handler_abort_unwind(activation)
                } else {
                    self.handler_failed(activation, dst)
                }
            }
            End::Discontinue { cont_id, .. } => {
                self.unwind_discontinue(cont_id);
                Ok(())
            }
            End::Invocation(id) => self.invocation_failed(id),
            End::RecoverySelection { id } => self.abandon_recovery(id),
            End::Global { id, .. } => {
                self.globals[id] = GlobalState::Empty;
                Ok(())
            }
            End::CliStep { state, .. } => {
                let mut roots = Vec::new();
                state.drain_roots(&mut roots);
                self.heap.drop_values(roots)
            }
            End::ListSort { state, .. } => {
                let mut roots = Vec::new();
                state.drain_roots(&mut roots);
                self.heap.drop_values(roots)
            }
            End::ListCb { state, .. } => {
                let mut roots = Vec::new();
                state.drain_roots(&mut roots);
                self.heap.drop_values(roots)
            }
            End::LayerRun { provider, .. } => {
                let cause = self.attn.take_failure().expect("provider failure cause");
                self.leave_provider_outcome(provider, ScopeOutcome::Failure(cause))
            }
            End::GeneratorStep { gen_id, .. } => {
                self.unwind_lazy_generator(gen_id);
                Ok(())
            }
            End::Cold(cold) => self.fail_cold_end(*cold),
            End::Top
            | End::Store(_)
            | End::StoreMulti { .. }
            | End::FunctionBoundary { .. }
            | End::RecoveryHelper { .. }
            | End::DiscardFinalizer => Ok(()),
            other => self.unwind_scope_end(other),
        }
    }

    fn fail_cold_end(&mut self, cold: ColdEnd) -> Result<(), Error> {
        match cold {
            ColdEnd::Try { selector, dst } => {
                if self.skip_interrupted_handler()? {
                    return self.drop_reg(selector);
                }
                self.pending_handler = Some(selector);
                self.begin_recovery(dst)
            }
            ColdEnd::RecoveryBody {
                owner, evidence, ..
            } => {
                self.current_owner = owner;
                self.current_evidence = evidence;
                Ok(())
            }
            ColdEnd::Modify { .. } => Ok(()),
            ColdEnd::Loop(state) => {
                let mut arg_roots = Vec::new();
                for arg in state.args {
                    Self::reg_into_roots(arg, &mut arg_roots);
                }
                self.heap.drop_values(arg_roots)
            }
            ColdEnd::GenerateStrict { items, .. } => self.heap.drop_values(items),
            ColdEnd::LazyComplete { lazy, .. } => self.unwind_lazy(&lazy),
            #[cfg(not(target_arch = "wasm32"))]
            ColdEnd::NativeCallback {
                req_id,
                remaining_args,
            } => {
                self.heap
                    .drop_values(remaining_args.into_iter().collect())?;
                let cause = self.attn.take_failure().expect("native callback failure");
                self.failure_elected = false;
                self.native_cb_result = Some((req_id, Err(cause)));
                Ok(())
            }
            other => self.unwind_scope_end(End::cold(other)),
        }
    }

    pub(super) fn begin_recovery(&mut self, dst: usize) -> Result<(), Error> {
        let res = kernel_recovery::begin_recovery(self, dst);
        self.attn.sync_failure_bit();
        res
    }

    pub(super) fn abandon_recovery(&mut self, id: usize) -> Result<(), Error> {
        kernel_recovery::abandon_recovery_host(self, id)
    }

    pub(super) fn exec_recovery(
        &mut self,
        dst: usize,
        selected: Option<usize>,
    ) -> Result<(), Error> {
        let selected_val = selected.map(|slot| self.take_value(slot)).transpose()?;
        kernel_recovery::exec_recovery(self, dst, selected_val)
    }

    pub(super) fn store_transport(
        &mut self,
        dst: usize,
        reg: RegVal,
        id: usize,
    ) -> Result<(), Error> {
        kernel_recovery::store_transport(self, dst, reg, id)
    }

    pub(super) fn complete_recovery(&mut self, id: usize) -> Result<(), Error> {
        kernel_recovery::complete_recovery(self, id)
    }

    pub(super) fn prepare_failure(&mut self) -> Result<(), Error> {
        kernel_recovery::prepare_failure(self)
    }

    pub(super) fn skip_interrupted_handler(&mut self) -> Result<bool, Error> {
        kernel_recovery::skip_interrupted_handler(self)
    }
}
