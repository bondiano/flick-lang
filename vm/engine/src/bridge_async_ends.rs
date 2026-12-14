//! Engine adapters for `flick-vm-kernel` async, mask, `bracket`/`ensuring`/`on_exit`,
//! cached cell, and cutoff completion/unwinding `End` variants.

use std::collections::BTreeMap;
use std::mem;

use flick_vm_core::Error;
use flick_vm_core::flat::{FlatCause, FlatHeap, FlatId, FlatVal};
use flick_vm_kernel::async_ends::{
    AsyncEndHost, complete_cached_cell, deliver_discard_cleanup_done, deliver_ensuring_finish,
    deliver_on_exit_decide, deliver_on_exit_discard_run_fin, deliver_on_exit_run_fin,
    deliver_restore_env_refs, deliver_restore_fiber_ref, deliver_restore_mask,
    deliver_timed_finish, finish_masked_cleanup_err as kernel_finish_masked_cleanup_err,
    finish_masked_cleanup_ok as kernel_finish_masked_cleanup_ok, unwind_catch_cause,
    unwind_on_exit_decide, unwind_or_die, unwind_restore_fiber_ref,
};
use flick_vm_kernel::layers::LayerBuildFinishArgs;

use super::machine::{
    BracketOutcome, CachedCellState, CapturedFrames, ColdEnd, Discard, End, LoopState, Machine,
    ScopeOutcome,
};

impl AsyncEndHost for Machine<'_, '_> {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;
    type Heap = FlatHeap;
    type Binding = usize;
    type Frames = CapturedFrames;
    type Loop = LoopState;
    type End = End;

    fn a_heap_mut(&mut self) -> &mut FlatHeap {
        self.heap
    }

    fn a_heap_and_fuel_mut(&mut self) -> (&mut FlatHeap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn a_virtual_now_ns(&self) -> u64 {
        self.virtual_now_ns
    }

    fn a_mask_depth(&self) -> usize {
        self.mask_depth
    }

    fn a_set_mask_depth(&mut self, depth: usize) {
        self.mask_depth = depth;
    }

    fn a_current_owner_mut(&mut self) -> &mut usize {
        &mut self.current_owner
    }

    fn a_fiber_refs_mut(&mut self) -> &mut BTreeMap<String, FlatVal> {
        &mut self.fiber_refs
    }

    fn a_cached_cells_mut(&mut self) -> &mut BTreeMap<usize, CachedCellState> {
        &mut self.cached_cells
    }

    fn a_take_pending(&mut self) -> FlatVal {
        self.pending.take().expect("pending async end value")
    }

    fn a_take_opt_pending(&mut self) -> Option<FlatVal> {
        self.pending.take()
    }

    fn a_set_pending_value(&mut self, val: FlatVal) {
        self.pending = Some(val);
    }

    fn a_drop_val(&mut self, val: FlatVal) -> Result<(), Error> {
        self.drop_reg(val)
    }

    fn a_take_failure(&mut self) -> FlatCause {
        self.attn.take_failure().expect("async unwind failure")
    }

    fn a_take_opt_failure(&mut self) -> Option<FlatCause> {
        self.attn.take_failure()
    }

    fn a_set_failure_elected(&mut self, cause: FlatCause) {
        self.attn.set_failure(cause);
        self.failure_elected = true;
    }

    fn a_clear_failure_elected(&mut self) {
        self.failure_elected = false;
    }

    fn a_set_failure_unelected(&mut self, cause: FlatCause) {
        self.attn.set_failure(cause);
        self.failure_elected = false;
    }

    fn a_store_val(&mut self, dst: usize, val: FlatVal) -> Result<(), Error> {
        self.store_reg(dst, val)
    }

    fn a_check_active_interrupt(&mut self) -> Result<bool, Error> {
        self.check_active_interrupt()
    }

    fn a_skip_interrupted_handler(&mut self) -> Result<bool, Error> {
        self.skip_interrupted_handler()
    }

    fn a_deliver_end(&mut self, next: End) -> Result<(), Error> {
        self.deliver_end(next)
    }

    fn a_fail_end(&mut self, next: End) -> Result<(), Error> {
        self.fail_end(next)
    }

    fn a_take_discard(&mut self) -> Discard {
        self.attn.take_discard().expect("active transfer")
    }

    fn a_set_discard(&mut self, discard: Discard) {
        self.attn.set_discard(discard);
    }

    fn a_discard_aborted(&self) -> bool {
        self.attn.discard().expect("active transfer").aborted
    }

    fn a_owner_needs_async_close(&self, owner: usize) -> bool {
        self.owner_needs_async_close(owner)
    }

    fn a_close_extra_owner(&mut self, _owner: usize) -> Result<(), Error> {
        Ok(())
    }

    fn a_close_owner_sync(&mut self, owner: usize) -> Result<(), Error> {
        self.close_owner(owner)
    }

    fn a_begin_close_scope_discard(
        &mut self,
        owner: usize,
        previous: usize,
        paused: Discard,
        exit_override: Option<FlatCause>,
    ) -> Result<(), Error> {
        self.begin_close_scope(
            owner,
            previous,
            ScopeOutcome::Discard(Box::new(paused)),
            exit_override,
        )
    }

    fn a_await_discard_cleanup_done(
        &mut self,
        task: FlatVal,
        saved_mask: usize,
        masked: bool,
        paused: Discard,
    ) -> Result<(), Error> {
        self.await_task_reg(
            task,
            End::cold(ColdEnd::DiscardCleanupDone {
                saved_mask,
                masked,
                paused: Box::new(paused),
            }),
        )
    }

    fn a_apply_on_exit_discard_run_fin(
        &mut self,
        decide: FlatVal,
        exit_val: FlatVal,
        saved_mask: usize,
        masked: bool,
        paused: Discard,
    ) -> Result<(), Error> {
        self.apply_reg(
            decide,
            exit_val,
            End::cold(ColdEnd::OnExitDiscardRunFin {
                saved_mask,
                masked,
                paused: Box::new(paused),
            }),
            false,
        )
    }

    fn a_await_ensuring_done(
        &mut self,
        finalizer: FlatVal,
        outcome: BracketOutcome,
        saved_mask: usize,
        dst: usize,
    ) -> Result<(), Error> {
        self.await_task_reg(
            finalizer,
            End::cold(ColdEnd::EnsuringDone {
                outcome,
                saved_mask,
                dst,
            }),
        )
    }

    fn a_apply_on_exit_run_fin(
        &mut self,
        decide: FlatVal,
        exit_val: FlatVal,
        outcome: BracketOutcome,
        saved_mask: usize,
        dst: usize,
    ) -> Result<(), Error> {
        self.apply_reg(
            decide,
            exit_val,
            End::cold(ColdEnd::OnExitRunFin {
                outcome,
                saved_mask,
                dst,
            }),
            false,
        )
    }

    fn a_await_on_exit_finish(
        &mut self,
        task: FlatVal,
        outcome: BracketOutcome,
        saved_mask: usize,
        dst: usize,
    ) -> Result<(), Error> {
        self.await_task_reg(
            task,
            End::cold(ColdEnd::OnExitFinish {
                outcome,
                saved_mask,
                dst,
            }),
        )
    }

    fn a_apply_catch_cause(
        &mut self,
        handler: FlatVal,
        cause: FlatCause,
        dst: usize,
    ) -> Result<(), Error> {
        self.apply_reg(handler, cause.into_val(), End::Store(dst), false)
    }
}

impl Machine<'_, '_> {
    pub(super) fn deliver_async_end(&mut self, end: End) -> Result<(), Error> {
        match end {
            End::OrDie { dst } => {
                let val = self.pending.take().expect("or_die ok");
                self.store_reg(dst, val)
            }
            End::TimedFinish { start_ns, dst } => deliver_timed_finish(self, start_ns, dst),
            End::CachedComplete { cell_id, next } => complete_cached_cell(self, cell_id, *next),
            End::Cold(cold) => self.deliver_async_cold(*cold),
            _ => unreachable!("non-async end in deliver_async_end"),
        }
    }

    fn deliver_async_cold(&mut self, cold: ColdEnd) -> Result<(), Error> {
        match cold {
            ColdEnd::RestoreMask {
                saved_mask,
                check_on_exit,
                next,
            } => deliver_restore_mask(self, saved_mask, check_on_exit, *next),
            ColdEnd::DiscardCleanupDone {
                saved_mask,
                masked,
                paused,
            } => deliver_discard_cleanup_done(self, saved_mask, masked, *paused),
            ColdEnd::OnExitDiscardRunFin {
                saved_mask,
                masked,
                paused,
            } => deliver_on_exit_discard_run_fin(self, saved_mask, masked, *paused),
            ColdEnd::EnsuringFinish { finalizer, dst } => {
                deliver_ensuring_finish(self, finalizer, dst)
            }
            ColdEnd::EnsuringDone {
                outcome,
                saved_mask,
                dst,
            }
            | ColdEnd::OnExitFinish {
                outcome,
                saved_mask,
                dst,
            } => {
                let ignored = self.pending.take().expect("cleanup return");
                self.drop_reg(ignored)?;
                self.finish_masked_cleanup_ok(outcome, saved_mask, dst)
            }
            ColdEnd::OnExitDecide {
                interruptible,
                decide,
                dst,
            } => deliver_on_exit_decide(self, interruptible, decide, dst),
            ColdEnd::OnExitRunFin {
                outcome,
                saved_mask,
                dst,
            } => deliver_on_exit_run_fin(self, outcome, saved_mask, dst),
            ColdEnd::CatchCause { handler, dst } => {
                self.drop_reg(handler)?;
                let val = self.pending.take().expect("catch_cause ok");
                self.store_reg(dst, val)
            }
            ColdEnd::ProvideContext { context, dst } => {
                self.bump_handler_epoch();
                self.heap.drop_val(context)?;
                let val = self.pending.take().expect("provide context ok");
                self.store_reg(dst, val)
            }
            ColdEnd::WithServices { services, next } => {
                self.bump_handler_epoch();
                self.heap.drop_values(services)?;
                self.deliver_end(*next)
            }
            ColdEnd::RestoreFiberRef { .. }
            | ColdEnd::RestoreOwnerEvidence { .. }
            | ColdEnd::RestoreEnvRefs { .. }
            | ColdEnd::RestoreRandom { .. }
            | ColdEnd::LayerBuildFinish { .. } => self.deliver_async_context_cold(cold),
            _ => unreachable!("non-async cold end in deliver_async_cold"),
        }
    }

    fn deliver_async_context_cold(&mut self, cold: ColdEnd) -> Result<(), Error> {
        match cold {
            ColdEnd::RestoreFiberRef { key, previous, dst } => {
                deliver_restore_fiber_ref(self, key, previous, dst)
            }
            ColdEnd::RestoreOwnerEvidence {
                previous,
                evidence,
                dst,
            } => {
                self.current_owner = previous;
                self.current_evidence = evidence;
                let val = self.pending.take().expect("owner_run ok");
                self.store_reg(dst, val)
            }
            ColdEnd::RestoreEnvRefs { previous, dst } => {
                deliver_restore_env_refs(self, previous, dst)
            }
            ColdEnd::RestoreRandom {
                previous,
                rng_id,
                dst,
            } => {
                self.seeded_random = previous;
                self.isaac_rngs.remove(&rng_id);
                let val = self.pending.take().expect("with_seed ok");
                self.store_reg(dst, val)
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
            } => self.complete_layer_build_ok(LayerBuildFinishArgs {
                inner_owner,
                parent_scope,
                prev_owner,
                prev_ev,
                prev_memo,
                memo_entry,
                or_die,
                target,
            }),
            _ => unreachable!("non-context cold end"),
        }
    }

    pub(super) fn unwind_async_end(&mut self, end: End) -> Result<(), Error> {
        match end {
            End::OrDie { .. } => unwind_or_die(self),
            End::TimedFinish { .. } => Ok(()),
            End::CachedComplete { next, .. } => self.fail_end(*next),
            End::Cold(cold) => self.unwind_async_cold(*cold),
            _ => unreachable!("non-async end in unwind_async_end"),
        }
    }

    fn unwind_async_cold(&mut self, cold: ColdEnd) -> Result<(), Error> {
        match cold {
            ColdEnd::RestoreMask {
                saved_mask, next, ..
            } => {
                self.mask_depth = saved_mask;
                self.fail_end(*next)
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
                let fin_cause = self.attn.take_failure().expect("discard cleanup failure");
                self.escalate_paused_discard(*paused, fin_cause, false)
            }
            ColdEnd::EnsuringFinish { finalizer, dst } => {
                let cause = self.attn.take_failure().expect("ensuring failure");
                let saved_mask = self.mask_depth;
                self.mask_depth += 1;
                self.await_task_reg(
                    finalizer,
                    End::cold(ColdEnd::EnsuringDone {
                        outcome: BracketOutcome::Failure(cause),
                        saved_mask,
                        dst,
                    }),
                )
            }
            ColdEnd::EnsuringDone {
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
            } => self.finish_masked_cleanup_err(outcome, saved_mask),
            ColdEnd::OnExitDecide {
                interruptible,
                decide,
                dst,
            } => unwind_on_exit_decide(self, interruptible, decide, dst),
            ColdEnd::CatchCause { handler, dst } => unwind_catch_cause(self, handler, dst),
            ColdEnd::ProvideContext { context, .. } => {
                self.bump_handler_epoch();
                self.heap.drop_val(context)
            }
            ColdEnd::WithServices { services, next } => {
                self.bump_handler_epoch();
                self.heap.drop_values(services)?;
                self.fail_end(*next)
            }
            ColdEnd::RestoreFiberRef { .. }
            | ColdEnd::RestoreOwnerEvidence { .. }
            | ColdEnd::RestoreEnvRefs { .. }
            | ColdEnd::RestoreRandom { .. }
            | ColdEnd::LayerBuildFinish { .. } => self.unwind_async_context_cold(cold),
            _ => unreachable!("non-async cold end in unwind_async_cold"),
        }
    }

    fn unwind_async_context_cold(&mut self, cold: ColdEnd) -> Result<(), Error> {
        match cold {
            ColdEnd::RestoreFiberRef { key, previous, .. } => {
                unwind_restore_fiber_ref(self, key, previous)
            }
            ColdEnd::RestoreOwnerEvidence {
                previous, evidence, ..
            } => {
                self.current_owner = previous;
                self.current_evidence = evidence;
                Ok(())
            }
            ColdEnd::RestoreEnvRefs { previous, .. } => {
                let old = mem::replace(&mut self.fiber_refs, previous);
                self.heap.drop_values(old.into_values().collect())
            }
            ColdEnd::RestoreRandom {
                previous, rng_id, ..
            } => {
                self.seeded_random = previous;
                self.isaac_rngs.remove(&rng_id);
                Ok(())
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
            _ => unreachable!("non-context cold end"),
        }
    }

    pub(super) fn finish_masked_cleanup_ok(
        &mut self,
        outcome: BracketOutcome,
        saved_mask: usize,
        dst: usize,
    ) -> Result<(), Error> {
        kernel_finish_masked_cleanup_ok(self, outcome, saved_mask, dst)
    }

    pub(super) fn finish_masked_cleanup_err(
        &mut self,
        outcome: BracketOutcome,
        saved_mask: usize,
    ) -> Result<(), Error> {
        kernel_finish_masked_cleanup_err(self, outcome, saved_mask)
    }
}
