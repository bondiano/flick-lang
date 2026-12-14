//! Engine adapters for `flick-vm-kernel` discarded frame `End` cleanup and
//! `End`/`ColdEnd` root draining.

use std::mem;

use flick_vm_core::Error;
use flick_vm_core::flat::FlatVal;
use flick_vm_kernel::async_ends::{
    discard_close_scope, discard_on_exit_decide, has_interrupt_reason, is_closing_scope_cutoff,
};
use flick_vm_kernel::layers::LayerBuildFinishArgs;
use flick_vm_kernel::value::KernelValue;

use super::machine::{BracketOutcome, ColdEnd, End, GeneratorRun, GlobalState, Machine};

impl Machine<'_, '_> {
    pub(super) fn discard_frame_end_with_roots(
        &mut self,
        end: End,
        mut roots: Vec<FlatVal>,
    ) -> Result<(), Error> {
        match end {
            End::RecoverySelection { id } => self.abandon_recovery(id)?,
            End::LayerRun { provider, .. } => {
                let paused = self.attn.take_discard().expect("active transfer");
                self.heap.drop_values(roots)?;
                return self.leave_provider_outcome(
                    provider,
                    super::machine::ScopeOutcome::Discard(Box::new(paused)),
                );
            }
            End::Handle { activation, .. } => {
                let activation = self
                    .activations
                    .remove(&activation)
                    .expect("departed handler");
                self.bump_handler_epoch();
                self.current_owner = activation.owner;
                Self::activation_roots(activation, &mut roots);
            }
            End::Discontinue { cont_id, .. } => {
                if let Some(captured) = self
                    .continuations
                    .get_mut(&cont_id)
                    .and_then(|slot| slot.continuation.take())
                {
                    let discard = self.attn.discard_mut().expect("active transfer");
                    Self::extend_captured(&mut discard.frames, captured.frames);
                }
            }
            End::Invocation(id) => self.discard_invocation(id, &mut roots),
            End::Global { id, .. } => {
                self.globals[id] = GlobalState::Empty;
            }
            End::CliStep { state, .. } => self.drain_cli_state_roots(*state),
            End::ListSort { state, .. } => state.drain_roots(&mut roots),
            End::ListCb { state, .. } => state.drain_roots(&mut roots),
            End::GeneratorStep { gen_id, .. } => {
                if let Some(slot) = self.generators.get_mut(&gen_id) {
                    slot.run = GeneratorRun::Done;
                }
            }
            End::RestoreOwner { previous, .. } => self.current_owner = previous,
            End::ClosingScope { state } => {
                let owner = state.owner;
                let previous = state.previous;
                if state.masked {
                    self.mask_depth = state.saved_mask;
                }
                self.drain_closing_scope_roots(*state, &mut roots);
                self.close_owner(owner)?;
                self.current_owner = previous;
            }
            End::CachedComplete { next, .. } => {
                return self.discard_frame_end_with_roots(*next, roots);
            }
            End::Cold(cold) => return self.discard_cold_end(*cold, roots),
            End::Top
            | End::Store(_)
            | End::StoreMulti { .. }
            | End::FunctionBoundary { .. }
            | End::RecoveryHelper { .. }
            | End::CaptureExit { .. }
            | End::OrDie { .. }
            | End::TimedFinish { .. }
            | End::DiscardFinalizer => {}
        }
        self.heap.drop_values(roots)
    }

    #[allow(clippy::too_many_lines)]
    fn discard_cold_end(&mut self, cold: ColdEnd, mut roots: Vec<FlatVal>) -> Result<(), Error> {
        match cold {
            ColdEnd::RecoveryBody {
                owner, evidence, ..
            } => {
                self.current_owner = owner;
                self.current_evidence = evidence;
            }
            ColdEnd::Try { selector, .. }
            | ColdEnd::CatchDefect {
                handler: selector, ..
            }
            | ColdEnd::CatchCause {
                handler: selector, ..
            } => KernelValue::push_roots(selector, &mut roots),
            ColdEnd::Loop(state) => {
                for arg in state.args {
                    KernelValue::push_roots(arg, &mut roots);
                }
            }
            ColdEnd::GenerateStrict { items, .. } => roots.extend(items),
            ColdEnd::LazyComplete {
                lazy_id, lazy_exec, ..
            } => self.reset_lazy_or_handoff(lazy_id, lazy_exec)?,
            ColdEnd::CloseScope {
                owner, previous, ..
            } => {
                self.heap.drop_values(roots)?;
                return discard_close_scope(self, owner, previous);
            }
            ColdEnd::AcquireRegister { release, .. } => {
                KernelValue::push_roots(release, &mut roots);
            }
            ColdEnd::BracketUse {
                use_fn, release_fn, ..
            } => {
                KernelValue::push_roots(use_fn, &mut roots);
                KernelValue::push_roots(release_fn, &mut roots);
            }
            ColdEnd::BracketRelease {
                resource,
                release_fn,
                ..
            } => {
                let paused = self.attn.take_discard().expect("active transfer");
                self.heap.drop_values(roots)?;
                let saved_mask = self.mask_depth;
                self.mask_depth += 1;
                return self.apply_reg(
                    release_fn,
                    resource,
                    End::cold(ColdEnd::DiscardCleanupDone {
                        saved_mask,
                        masked: true,
                        paused: Box::new(paused),
                    }),
                    false,
                );
            }
            ColdEnd::BracketFinish {
                outcome,
                saved_mask,
                ..
            }
            | ColdEnd::EnsuringDone {
                outcome,
                saved_mask,
                ..
            }
            | ColdEnd::OnExitRunFin {
                outcome,
                saved_mask,
                ..
            }
            | ColdEnd::OnExitFinish {
                outcome,
                saved_mask,
                ..
            } => {
                self.mask_depth = saved_mask;
                if let Some(cause) = self.take_defect_outcome(outcome, &mut roots)? {
                    return self.escalate_discard_defect(cause, roots);
                }
            }
            ColdEnd::DiscardCleanupDone {
                saved_mask,
                masked,
                paused,
            }
            | ColdEnd::OnExitDiscardRunFin {
                saved_mask,
                masked,
                paused,
            } => {
                if masked {
                    self.mask_depth = saved_mask;
                }
                self.drain_discard_roots(*paused, &mut roots);
            }
            ColdEnd::RestoreMask {
                saved_mask, next, ..
            } => {
                self.mask_depth = saved_mask;
                return self.discard_frame_end_with_roots(*next, roots);
            }
            ColdEnd::EnsuringFinish { finalizer, .. } => {
                let paused = self.attn.take_discard().expect("active transfer");
                self.heap.drop_values(roots)?;
                let saved_mask = self.mask_depth;
                self.mask_depth += 1;
                return self.await_task_reg(
                    finalizer,
                    End::cold(ColdEnd::DiscardCleanupDone {
                        saved_mask,
                        masked: true,
                        paused: Box::new(paused),
                    }),
                );
            }
            ColdEnd::OnExitDecide {
                interruptible,
                decide,
                ..
            } => return discard_on_exit_decide(self, interruptible, decide, roots),
            ColdEnd::ProvideContext { context, .. } => {
                self.bump_handler_epoch();
                roots.push(context);
            }
            ColdEnd::WithServices { services, next } => {
                self.bump_handler_epoch();
                roots.extend(services);
                return self.discard_frame_end_with_roots(*next, roots);
            }
            ColdEnd::RestoreFiberRef { key, previous, .. } => {
                let old = match previous {
                    Some(v) => self.fiber_refs.insert(key, v),
                    None => self.fiber_refs.remove(&key),
                };
                roots.extend(old);
            }
            ColdEnd::RestoreOwnerEvidence {
                previous, evidence, ..
            } => {
                self.current_owner = previous;
                self.current_evidence = evidence;
            }
            ColdEnd::RestoreEnvRefs { previous, .. } => {
                let old = mem::replace(&mut self.fiber_refs, previous);
                roots.extend(old.into_values());
            }
            ColdEnd::RestoreRandom {
                previous, rng_id, ..
            } => {
                self.seeded_random = previous;
                self.isaac_rngs.remove(&rng_id);
            }
            #[cfg(not(target_arch = "wasm32"))]
            ColdEnd::NativeCallback { remaining_args, .. } => {
                roots.extend(remaining_args);
            }
            ColdEnd::LayerBuildFinish {
                inner_owner,
                parent_scope,
                prev_owner,
                prev_ev,
                prev_memo,
                memo_entry,
                or_die,
                target,
            } => {
                return self.discard_layer_build_finish(
                    LayerBuildFinishArgs {
                        inner_owner,
                        parent_scope,
                        prev_owner,
                        prev_ev,
                        prev_memo,
                        memo_entry,
                        or_die,
                        target,
                    },
                    roots,
                );
            }
            ColdEnd::Modify { cell_val, .. } => roots.push(cell_val),
        }
        self.heap.drop_values(roots)
    }

    pub(super) fn drain_end_roots(&mut self, end: End, roots: &mut Vec<FlatVal>) {
        match end {
            End::CliStep { state, .. } => self.drain_cli_state_roots(*state),
            End::ListSort { state, .. } => state.drain_roots(roots),
            End::ListCb { state, .. } => state.drain_roots(roots),
            End::ClosingScope { state } => self.drain_closing_scope_roots(*state, roots),
            End::CachedComplete { next, .. } => self.drain_end_roots(*next, roots),
            End::Cold(cold) => self.drain_cold_end_roots(*cold, roots),
            End::Top
            | End::Store(_)
            | End::StoreMulti { .. }
            | End::Global { .. }
            | End::FunctionBoundary { .. }
            | End::GeneratorStep { .. }
            | End::CaptureExit { .. }
            | End::RecoverySelection { .. }
            | End::RecoveryHelper { .. }
            | End::Handle { .. }
            | End::Discontinue { .. }
            | End::Invocation(_)
            | End::LayerRun { .. }
            | End::RestoreOwner { .. }
            | End::OrDie { .. }
            | End::TimedFinish { .. }
            | End::DiscardFinalizer => {}
        }
    }

    fn drain_cold_end_roots(&mut self, cold: ColdEnd, roots: &mut Vec<FlatVal>) {
        match cold {
            ColdEnd::Loop(state) => {
                for arg in state.args {
                    KernelValue::push_roots(arg, roots);
                }
            }
            ColdEnd::GenerateStrict { items, .. } => roots.extend(items),
            ColdEnd::Try { selector, .. }
            | ColdEnd::CatchDefect {
                handler: selector, ..
            }
            | ColdEnd::CatchCause {
                handler: selector, ..
            } => KernelValue::push_roots(selector, roots),
            ColdEnd::AcquireRegister { release, .. } => KernelValue::push_roots(release, roots),
            ColdEnd::BracketUse {
                use_fn, release_fn, ..
            } => {
                KernelValue::push_roots(use_fn, roots);
                KernelValue::push_roots(release_fn, roots);
            }
            ColdEnd::BracketRelease {
                resource,
                release_fn,
                ..
            } => {
                roots.push(resource);
                KernelValue::push_roots(release_fn, roots);
            }
            ColdEnd::BracketFinish { outcome, .. }
            | ColdEnd::EnsuringDone { outcome, .. }
            | ColdEnd::OnExitRunFin { outcome, .. }
            | ColdEnd::OnExitFinish { outcome, .. } => match outcome {
                BracketOutcome::Success(v) => KernelValue::push_roots(v, roots),
                BracketOutcome::Failure(cause) => roots.push(cause.into_val()),
            },
            ColdEnd::RestoreMask { next, .. } => self.drain_end_roots(*next, roots),
            ColdEnd::DiscardCleanupDone { paused, .. }
            | ColdEnd::OnExitDiscardRunFin { paused, .. } => {
                self.drain_discard_roots(*paused, roots);
            }
            ColdEnd::EnsuringFinish { finalizer, .. } => {
                KernelValue::push_roots(finalizer, roots);
            }
            ColdEnd::OnExitDecide { decide, .. } => KernelValue::push_roots(decide, roots),
            ColdEnd::ProvideContext { context, .. } => roots.push(context),
            ColdEnd::WithServices { services, next } => {
                roots.extend(services);
                self.drain_end_roots(*next, roots);
            }
            ColdEnd::RestoreFiberRef { previous, .. } => roots.extend(previous),
            ColdEnd::RestoreEnvRefs { previous, .. } => roots.extend(previous.into_values()),
            ColdEnd::LayerBuildFinish { prev_memo, .. } => roots.extend(prev_memo),
            #[cfg(not(target_arch = "wasm32"))]
            ColdEnd::NativeCallback { remaining_args, .. } => roots.extend(remaining_args),
            ColdEnd::Modify { cell_val, .. } => roots.push(cell_val),
            ColdEnd::LazyComplete { .. }
            | ColdEnd::RecoveryBody { .. }
            | ColdEnd::CloseScope { .. }
            | ColdEnd::RestoreOwnerEvidence { .. }
            | ColdEnd::RestoreRandom { .. } => {}
        }
    }

    pub(super) fn is_cutoff_cleanup_end(&self, end: &End) -> Result<bool, Error> {
        match end {
            End::ClosingScope { state } => is_closing_scope_cutoff(self.heap, state),
            End::Cold(cold) => match cold.as_ref() {
                ColdEnd::DiscardCleanupDone { .. } | ColdEnd::OnExitDiscardRunFin { .. } => {
                    Ok(true)
                }
                ColdEnd::EnsuringDone {
                    outcome: BracketOutcome::Failure(c),
                    ..
                }
                | ColdEnd::OnExitRunFin {
                    outcome: BracketOutcome::Failure(c),
                    ..
                }
                | ColdEnd::OnExitFinish {
                    outcome: BracketOutcome::Failure(c),
                    ..
                }
                | ColdEnd::BracketFinish {
                    outcome: BracketOutcome::Failure(c),
                    ..
                } => has_interrupt_reason(self.heap, c),
                _ => Ok(false),
            },
            _ => Ok(false),
        }
    }

    pub(super) fn complete_cutoff_end(&mut self, end: End) -> Result<(), Error> {
        match end {
            End::ClosingScope { state } => self.step_close_scope(state),
            End::Cold(cold) => match *cold {
                ColdEnd::DiscardCleanupDone {
                    saved_mask,
                    masked,
                    paused,
                }
                | ColdEnd::OnExitDiscardRunFin {
                    saved_mask,
                    masked,
                    paused,
                } => {
                    if masked {
                        self.mask_depth = saved_mask;
                    }
                    self.attn.set_discard(*paused);
                    Ok(())
                }
                ColdEnd::EnsuringDone {
                    outcome,
                    saved_mask,
                    dst,
                }
                | ColdEnd::OnExitRunFin {
                    outcome,
                    saved_mask,
                    dst,
                }
                | ColdEnd::OnExitFinish {
                    outcome,
                    saved_mask,
                    dst,
                }
                | ColdEnd::BracketFinish {
                    outcome,
                    saved_mask,
                    dst,
                } => self.finish_masked_cleanup_ok(outcome, saved_mask, dst),
                other => {
                    self.pending = Some(FlatVal::UNIT);
                    self.deliver_end(End::cold(other))
                }
            },
            other => {
                self.pending = Some(FlatVal::UNIT);
                self.deliver_end(other)
            }
        }
    }
}
