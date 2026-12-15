//! Bounded cooperative fuel-slice dispatch loop for [`super::session_step`].

use flick_core::ir::memory::Name;
use flick_vm_core::flat::{FlatCause, FlatVal, MarshalInState, import_value};
use flick_vm_core::sandbox::LimitKind;
use flick_vm_core::{Error, Heap, Value};
use flick_vm_kernel::value::{KernelLanguageExit, KernelOutcome};
use flick_vm_stdlib::session_types::SessionPersistentState;

use super::flat_persist_sync::{PersistSync, drop_flat_outcome, drop_flat_persistent_roots};
use super::machine::{
    End, FiberOutcome, Frame, GlobalState, LayerBuildTarget, Machine, MainStage, MemoRestore,
    PendingProvideResult, Provider, SliceBudget,
};
use super::machine_attention::{ATTN_MASK_RUN_LOOP, ATTN_SANDBOX_LIMITS};
use super::machine_fast_loop::FastExit;
use super::session_step::SliceExit;
use flick_vm_kernel::SandboxAbort;

impl Machine<'_, '_> {
    #[allow(clippy::too_many_lines)]
    pub(super) fn run_slice(&mut self, slice_fuel: u64) -> Result<SliceExit, Error> {
        let image = self.image;
        self.heap.set_execution(self.execution);
        self.slice_budget = SliceBudget::Active {
            remaining: slice_fuel,
            yielded: false,
        };
        loop {
            if (self.attn.mask() & ATTN_MASK_RUN_LOOP) == 0
                && !self.frames.is_empty()
                && self.fuel > 0
                && self.quantum > 0
                && matches!(
                    self.slice_budget,
                    SliceBudget::Active {
                        remaining,
                        yielded: false,
                    } if remaining > 0
                )
            {
                let (_, exit) = self.run_fast_batch(u64::MAX, ATTN_MASK_RUN_LOOP, true);
                if let FastExit::StepError { code, pc, error } = exit {
                    let step_res = self.classify_step_error(code, pc, error);
                    self.handle_sandbox_step_result(step_res)?;
                }
                continue;
            }
            self.debug_assert_attention();

            if self.attn.has_pending_async_work() {
                if let Some(owner) = self.attn.take_pending_resume_close() {
                    self.resume_owner_close(owner)?;
                    continue;
                }
                if let Some(res) = self.attn.take_pending_provide_result() {
                    match res {
                        PendingProvideResult::Ready(pid, ctx) => {
                            self.complete_dynamic_provide_ok(pid, ctx)?;
                        }
                        PendingProvideResult::Failed(pid, cause) => {
                            self.complete_dynamic_provide_err(pid, cause)?;
                        }
                    }
                    continue;
                }
                if let Some((layer, memo_id, sub_owner)) = self.attn.take_pending_layer_build() {
                    self.begin_build_layer(
                        layer,
                        memo_id,
                        sub_owner,
                        false,
                        LayerBuildTarget::Top,
                    )?;
                    continue;
                }
            }
            if self.attn.has_failure() && !self.failure_elected {
                self.prepare_failure()?;
            }
            self.drain_dropped_continuations();
            if self.frames.is_empty() && !self.attn.has_discard() && !self.attn.has_ready() {
                if self.attn.has_failure() {
                    let cause = self.attn.take_failure().expect("failure root");
                    if self.active_fiber != 1 {
                        self.complete_child_fiber(FiberOutcome::Failure(cause))?;
                        continue;
                    }
                    if let Some(abort) = self.take_sandbox_abort() {
                        if matches!(abort, SandboxAbort::Abandoned) {
                            let final_cause = self
                                .combine_root_defects(Some(cause))?
                                .expect("abandoned interrupt cause");
                            return Ok(SliceExit::Completed(KernelLanguageExit::Failure(
                                final_cause,
                            )));
                        }
                        self.heap.drop_cause(cause)?;
                        return Err(abort.into_error());
                    }
                    let final_cause = self
                        .combine_root_defects(Some(cause))?
                        .expect("root failure");
                    return Ok(SliceExit::Completed(KernelLanguageExit::Failure(
                        final_cause,
                    )));
                }
                if self.arguments.is_empty() && self.attn.has_top() {
                    if self.active_fiber != 1 {
                        let val = self.attn.take_top().expect("child fiber return");
                        self.complete_child_fiber(FiberOutcome::Success(val))?;
                        continue;
                    }
                    if self.main_stage != MainStage::Done {
                        let res = self.advance_main();
                        self.handle_sandbox_step_result(res)?;
                        continue;
                    }
                    let value = self.attn.take_top().expect("completed top value");
                    if !self.root_defects.is_empty() {
                        self.heap.drop_val(value)?;
                        let cause = self.combine_root_defects(None)?.expect("root defects");
                        return Ok(SliceExit::Completed(KernelLanguageExit::Failure(cause)));
                    }
                    return Ok(SliceExit::Completed(KernelLanguageExit::Success(value)));
                }
                if !self.attn.has_top() {
                    return Err(Error::UnsupportedOperation(
                        "deadlock: no runnable fibers remain",
                    ));
                }
            }
            if (self.attn.mask() & ATTN_SANDBOX_LIMITS) != 0 && self.check_sandbox_pre_step()? {
                continue;
            }
            if self.fuel == 0 {
                if let Some(abort) = self.take_sandbox_abort() {
                    return Err(abort.into_error());
                }
                if self.sandbox.fuel_limited {
                    self.begin_sandbox_unwind(SandboxAbort::Limit(LimitKind::Fuel))?;
                    continue;
                }
                return Err(Error::OutOfFuel);
            }
            if matches!(
                self.slice_budget,
                SliceBudget::Active { yielded: true, .. }
                    | SliceBudget::Active { remaining: 0, .. }
            ) {
                return Ok(SliceExit::Yielded);
            }
            self.fuel -= 1;
            if let SliceBudget::Active { remaining, .. } = &mut self.slice_budget {
                *remaining = remaining.saturating_sub(1);
            }
            if let Err(err) = self.maybe_quantum_preempt() {
                self.handle_sandbox_step_result(Err(err))?;
                continue;
            }
            if self.attn.has_pending_async_work() {
                continue;
            }
            if self.attn.has_discard() {
                let res = self.discard_step();
                self.handle_sandbox_step_result(res)?;
            } else if let Some(id) = self.attn.take_ready() {
                let res = self.invoke_step(id);
                self.handle_sandbox_step_result(res)?;
            } else if self.attn.has_failure() {
                let res = self.unwind_frame();
                self.handle_sandbox_step_result(res)?;
            } else if let Some(callee) = self.attn.take_top() {
                let arg = self
                    .arguments
                    .pop_front()
                    .expect("top application has an argument");
                let res = self.apply_reg(callee, arg, End::Top, false);
                self.handle_sandbox_step_result(res)?;
            } else if !self.frames.is_empty() {
                let (code, pc) = {
                    let frame: &mut Frame = self.frames.last_mut().expect("running frame");
                    let at = frame.pc;
                    frame.pc += 1;
                    (frame.code, at)
                };
                let instr = &image.functions[code].instructions[pc];
                if let Some(t2) = self.native.as_mut() {
                    t2.counters.instructions_dispatched += 1;
                }
                let step_res = match self.step_at(code, pc, instr) {
                    Ok(()) => Ok(()),
                    Err(error) => self.classify_step_error(code, pc, error),
                };
                self.handle_sandbox_step_result(step_res)?;
            }
        }
    }
}

pub(super) fn finish_session_machine(
    machine: &mut Machine<'_, '_>,
    cold: &mut Heap,
    persist_sync: &mut PersistSync,
    result: Result<KernelLanguageExit<FlatVal, FlatCause>, Error>,
    persistent: &mut SessionPersistentState,
) -> KernelOutcome<FlatVal, FlatCause> {
    let outcome = match result.and_then(|exit| machine.report_exit(exit)) {
        Ok(outcome) => outcome,
        Err(error) => KernelOutcome::Fault(error),
    };
    let sync_res = persist_sync.sync_out_machine(cold, machine, persistent);
    let norm_res = machine.normalize_session_closures();
    drop_flat_persistent_roots(machine);
    let outcome = if let Err(error) = sync_res.and(norm_res).and_then(|()| machine.cleanup()) {
        drop_flat_outcome(machine.heap, outcome);
        KernelOutcome::Fault(error)
    } else {
        outcome
    };
    machine.restore_heap_limit();
    outcome
}

pub(super) fn take_initializing_globals(machine: &Machine<'_, '_>) -> Vec<Name> {
    machine
        .globals
        .iter()
        .enumerate()
        .filter(|(_, state)| matches!(state, GlobalState::Initializing))
        .map(|(idx, _)| machine.image.global_names[idx].clone())
        .collect()
}

pub(super) fn restore_initializing_globals(machine: &mut Machine<'_, '_>, names: Vec<Name>) {
    for name in names {
        if let Some(idx) = machine.image.global_names.iter().position(|n| n == &name)
            && matches!(machine.globals[idx], GlobalState::Empty)
        {
            machine.globals[idx] = GlobalState::Initializing;
        }
    }
}

impl Machine<'_, '_> {
    pub(super) fn install_session_context(
        &mut self,
        cold: &Heap,
        root_layer: Option<&Value>,
        provided_layers: &[Value],
    ) -> Result<(), Error> {
        let mut in_st = MarshalInState::default();
        if let Some(root) = root_layer {
            let dup = import_value(cold, self.heap, root, &mut in_st)?;
            let id = self.handler_identity()?;
            let owner = self.current_owner;
            self.providers.insert(
                id,
                Provider {
                    layer: dup,
                    owner,
                    previous: owner,
                    restore_memo: MemoRestore::Unchanged,
                },
            );
            self.root = Some(id);
            self.bump_handler_epoch();
        }
        for layer in provided_layers.iter().rev() {
            let dup = import_value(cold, self.heap, layer, &mut in_st)?;
            self.inherited_services.push(dup);
        }
        Ok(())
    }
}
