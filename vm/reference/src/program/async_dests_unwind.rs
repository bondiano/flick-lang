// Stage 4A destination unwind and cutoff-cleanup handlers.

impl Machine<'_, '_> {
    fn unwind_async_destination(&mut self, destination: Destination) -> Result<(), Error> {
        match destination {
            Destination::RestoreMask {
                saved_mask, next, ..
            } => {
                self.mask_depth = saved_mask;
                self.fail_destination(*next)
            }
            Destination::DiscardCleanupDone {
                saved_mask,
                masked,
                paused,
            }
            | Destination::OnExitDiscardRunFin {
                saved_mask,
                masked,
                paused,
            } => {
                if masked {
                    self.mask_depth = saved_mask;
                }
                let fin_cause = self.failure.take().expect("discard cleanup failure");
                self.escalate_paused_discard(*paused, fin_cause, false)
            }
            Destination::EnsuringFinish { finalizer, binding } => {
                let cause = self.failure.take().expect("ensuring failure");
                let saved_mask = self.mask_depth;
                self.mask_depth += 1;
                self.scratch.extend([finalizer, Value::Unit]);
                self.await_task_fresh(Destination::EnsuringDone {
                    outcome: BracketOutcome::Failure(cause),
                    saved_mask,
                    binding,
                })
            }
            Destination::EnsuringDone {
                outcome,
                saved_mask,
                ..
            }
            | Destination::OnExitRunFin {
                outcome,
                saved_mask,
                ..
            }
            | Destination::OnExitFinish {
                outcome,
                saved_mask,
                ..
            } => self.finish_masked_cleanup_err(outcome, saved_mask),
            Destination::OnExitDecide {
                interruptible,
                decide,
                binding,
            } => kernel_async_ends::unwind_on_exit_decide(self, interruptible, decide, binding),
            other => self.unwind_context_destination(other),
        }
    }

    fn unwind_context_destination(&mut self, destination: Destination) -> Result<(), Error> {
        match destination {
            Destination::CatchCause { handler, binding } => {
                kernel_async_ends::unwind_catch_cause(self, handler, binding)
            }
            Destination::OrDie { .. } => kernel_async_ends::unwind_or_die(self),
            Destination::TimedFinish { .. } => Ok(()),
            Destination::CachedComplete { next, .. } => self.fail_destination(*next),
            Destination::ProvideContext { context, .. } => self.heap.drop_value(context),
            Destination::WithServices { services, next } => {
                self.heap.drop_values(services)?;
                self.fail_destination(*next)
            }
            Destination::RestoreFiberRef { key, previous, .. } => {
                kernel_async_ends::unwind_restore_fiber_ref(self, key, previous)
            }
            Destination::RestoreOwnerEvidence {
                previous, evidence, ..
            } => {
                self.current_owner = previous;
                self.current_evidence = evidence;
                Ok(())
            }
            Destination::RestoreEnvRefs { previous, .. } => {
                let old = mem::replace(&mut self.fiber_refs, previous);
                self.heap.drop_values(old.into_values().collect())
            }
            Destination::RestoreRandom {
                previous, rng_id, ..
            } => {
                self.seeded_random = previous;
                self.isaac_rngs.remove(&rng_id);
                Ok(())
            }
            Destination::LayerBuildFinish {
                inner_owner,
                parent_scope,
                prev_owner,
                prev_ev,
                prev_memo,
                memo_entry,
                or_die,
                target,
            } => self.complete_layer_build_err(LayerBuildFinishArgs {
                inner_owner,
                parent_scope,
                prev_owner,
                prev_ev,
                prev_memo,
                memo_entry,
                or_die,
                target,
            }),
            _ => unreachable!("non-async destination"),
        }
    }

    pub(super) fn is_cutoff_cleanup_destination(
        &self,
        dest: &Destination,
    ) -> Result<bool, Error> {
        match dest {
            Destination::DiscardCleanupDone { .. } | Destination::OnExitDiscardRunFin { .. } => {
                Ok(true)
            }
            Destination::ClosingScope { state } => {
                kernel_async_ends::is_closing_scope_cutoff(self.heap, state)
            }
            Destination::EnsuringDone {
                outcome: BracketOutcome::Failure(c),
                ..
            }
            | Destination::OnExitRunFin {
                outcome: BracketOutcome::Failure(c),
                ..
            }
            | Destination::OnExitFinish {
                outcome: BracketOutcome::Failure(c),
                ..
            }
            | Destination::BracketFinish {
                outcome: BracketOutcome::Failure(c),
                ..
            } => kernel_async_ends::has_interrupt_reason(self.heap, c),
            _ => Ok(false),
        }
    }

    pub(super) fn complete_cutoff_destination(
        &mut self,
        dest: Destination,
    ) -> Result<(), Error> {
        match dest {
            Destination::DiscardCleanupDone {
                saved_mask,
                masked,
                paused,
            }
            | Destination::OnExitDiscardRunFin {
                saved_mask,
                masked,
                paused,
            } => {
                if masked {
                    self.mask_depth = saved_mask;
                }
                self.discard = Some(*paused);
                Ok(())
            }
            Destination::ClosingScope { state } => self.step_close_scope(state),
            Destination::EnsuringDone {
                outcome,
                saved_mask,
                binding,
            }
            | Destination::OnExitRunFin {
                outcome,
                saved_mask,
                binding,
            }
            | Destination::OnExitFinish {
                outcome,
                saved_mask,
                binding,
            }
            | Destination::BracketFinish {
                outcome,
                saved_mask,
                binding,
            } => self.finish_masked_cleanup_ok(outcome, saved_mask, binding),
            other => {
                self.pending = Some(Value::Unit);
                self.returned_frame(other)
            }
        }
    }
}
