//! Per-`End` discard unwinding and root-draining helpers for the Engine.

use std::mem;

use crate::reference::{Data, Error, ExitData, Reason, Value};

use super::machine::{ColdEnd, End, GlobalState, Machine, RegVal};
use super::machine_generators::GeneratorRun;
use super::machine_handlers::InvocationEnd;
use super::machine_scopes::{BracketOutcome, ScopeOutcome};

impl Machine<'_, '_> {
    pub(super) fn discard_frame_end(&mut self, end: End) -> Result<(), Error> {
        let mut roots = Vec::new();
        match end {
            End::RecoverySelection { id } => self.abandon_recovery(id)?,
            End::LayerRun { provider, .. } => {
                let paused = self.attn.take_discard().expect("active transfer");
                self.heap.drop_values(roots)?;
                return self
                    .leave_provider_outcome(provider, ScopeOutcome::Discard(Box::new(paused)));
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
            End::CliStep { state, .. } => state.drain_roots(&mut roots),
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
                self.heap.drop_values(roots)?;
                return self.discard_frame_end(*next);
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
    fn discard_cold_end(&mut self, cold: ColdEnd, mut roots: Vec<Value>) -> Result<(), Error> {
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
            } => Self::reg_into_roots(selector, &mut roots),
            ColdEnd::Loop(state) => {
                for arg in state.args {
                    Self::reg_into_roots(arg, &mut roots);
                }
            }
            ColdEnd::GenerateStrict { items, .. } => roots.extend(items),
            ColdEnd::LazyComplete { lazy, .. } => self.reset_lazy_or_handoff(&lazy)?,
            ColdEnd::CloseScope {
                owner, previous, ..
            } => {
                if self.owner_needs_async_close(owner) {
                    let aborted = self.attn.discard().expect("active transfer").aborted;
                    let exit_override = if aborted {
                        Some(
                            self.heap
                                .cause(&[Reason::Fail(&Value::Unit)], &mut self.fuel)?,
                        )
                    } else {
                        None
                    };
                    let paused = self.attn.take_discard().expect("active transfer");
                    return self.begin_close_scope(
                        owner,
                        previous,
                        ScopeOutcome::Discard(Box::new(paused)),
                        exit_override,
                    );
                }
                self.close_owner(owner)?;
                self.current_owner = previous;
            }
            ColdEnd::AcquireRegister { release, .. } => Self::reg_into_roots(release, &mut roots),
            ColdEnd::BracketUse {
                use_fn, release_fn, ..
            } => {
                Self::reg_into_roots(use_fn, &mut roots);
                Self::reg_into_roots(release_fn, &mut roots);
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
                    RegVal::from_value(resource),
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
                self.heap.drop_values(roots)?;
                return self.discard_frame_end(*next);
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
            } => {
                let paused = self.attn.take_discard().expect("active transfer");
                self.heap.drop_values(roots)?;
                let exit_val = if let Some(cause) = Self::peek_discard_exit_cause(&paused.next) {
                    let dup = match self.heap.dup_cause(cause) {
                        Ok(dup) => dup,
                        Err(err) => {
                            self.attn.set_discard(paused);
                            self.drop_reg(decide)?;
                            return Err(err);
                        }
                    };
                    self.heap
                        .allocate(Data::Exit(ExitData::Failure(dup.into_value())))
                } else {
                    self.heap
                        .allocate(Data::Exit(ExitData::Success(Value::Unit)))
                };
                let saved_mask = self.mask_depth;
                if !interruptible {
                    self.mask_depth += 1;
                }
                return self.apply_reg(
                    decide,
                    RegVal::from_value(exit_val),
                    End::cold(ColdEnd::OnExitDiscardRunFin {
                        saved_mask,
                        masked: !interruptible,
                        paused: Box::new(paused),
                    }),
                    false,
                );
            }
            ColdEnd::ProvideContext { context, .. } => {
                self.bump_handler_epoch();
                roots.push(context);
            }
            ColdEnd::WithServices { services, next } => {
                self.bump_handler_epoch();
                roots.extend(services);
                self.heap.drop_values(roots)?;
                return self.discard_frame_end(*next);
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
                prev_owner,
                prev_ev,
                prev_memo,
                memo_entry,
                target,
                ..
            } => {
                self.heap.drop_values(roots)?;
                return self.discard_layer_build_finish(
                    inner_owner,
                    prev_owner,
                    prev_ev,
                    prev_memo,
                    memo_entry,
                    target,
                );
            }
            ColdEnd::Modify { .. } => {}
        }
        self.heap.drop_values(roots)
    }

    fn discard_invocation(&mut self, id: usize, roots: &mut Vec<Value>) {
        let inv = self.invocations.remove(&id).expect("departed invocation");
        if let Some(callee) = inv.callee {
            Self::reg_into_roots(callee, roots);
        }
        for arg in inv.arguments {
            Self::reg_into_roots(arg, roots);
        }
        match inv.end {
            InvocationEnd::Tail(seg_id) => {
                let segment = self
                    .segments
                    .remove(&seg_id)
                    .expect("departed tail segment");
                let discard = self.attn.discard_mut().expect("active transfer");
                Self::extend_captured(&mut discard.frames, segment.frames);
            }
            InvocationEnd::Control { cont_id, .. } => {
                if let Some(captured) = self
                    .continuations
                    .get_mut(&cont_id)
                    .and_then(|slot| slot.continuation.take())
                {
                    let discard = self.attn.discard_mut().expect("active transfer");
                    Self::extend_captured(&mut discard.frames, captured.frames);
                }
            }
            InvocationEnd::Caller(_) | InvocationEnd::Abort(_) => {}
        }
    }

    pub(super) fn drain_end_roots(&mut self, end: End, roots: &mut Vec<Value>) {
        match end {
            End::CliStep { state, .. } => state.drain_roots(roots),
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

    fn drain_cold_end_roots(&mut self, cold: ColdEnd, roots: &mut Vec<Value>) {
        match cold {
            ColdEnd::Loop(state) => {
                for arg in state.args {
                    Self::reg_into_roots(arg, roots);
                }
            }
            ColdEnd::GenerateStrict { items, .. } => roots.extend(items),
            ColdEnd::Try { selector, .. }
            | ColdEnd::CatchDefect {
                handler: selector, ..
            }
            | ColdEnd::CatchCause {
                handler: selector, ..
            } => Self::reg_into_roots(selector, roots),
            ColdEnd::AcquireRegister { release, .. } => Self::reg_into_roots(release, roots),
            ColdEnd::BracketUse {
                use_fn, release_fn, ..
            } => {
                Self::reg_into_roots(use_fn, roots);
                Self::reg_into_roots(release_fn, roots);
            }
            ColdEnd::BracketRelease {
                resource,
                release_fn,
                ..
            } => {
                roots.push(resource);
                Self::reg_into_roots(release_fn, roots);
            }
            ColdEnd::BracketFinish { outcome, .. }
            | ColdEnd::EnsuringDone { outcome, .. }
            | ColdEnd::OnExitRunFin { outcome, .. }
            | ColdEnd::OnExitFinish { outcome, .. } => match outcome {
                BracketOutcome::Success(v) => Self::reg_into_roots(v, roots),
                BracketOutcome::Failure(cause) => roots.push(cause.into_value()),
            },
            ColdEnd::RestoreMask { next, .. } => self.drain_end_roots(*next, roots),
            ColdEnd::DiscardCleanupDone { paused, .. }
            | ColdEnd::OnExitDiscardRunFin { paused, .. } => {
                self.drain_discard_roots(*paused, roots);
            }
            ColdEnd::EnsuringFinish { finalizer, .. } => Self::reg_into_roots(finalizer, roots),
            ColdEnd::OnExitDecide { decide, .. } => Self::reg_into_roots(decide, roots),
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
            ColdEnd::Modify { .. }
            | ColdEnd::LazyComplete { .. }
            | ColdEnd::RecoveryBody { .. }
            | ColdEnd::CloseScope { .. }
            | ColdEnd::RestoreOwnerEvidence { .. }
            | ColdEnd::RestoreRandom { .. } => {}
        }
    }
}
