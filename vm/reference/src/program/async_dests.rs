// Stage 4A destination normal-return and unwind handlers.

impl AsyncEndHost for Machine<'_, '_> {
    type Val = Value;
    type Binding = Local;
    type Frames = Vec<Frame>;
    type Loop = LoopContinueState;
    type End = Destination;

    fn a_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn a_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64) {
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

    fn a_fiber_refs_mut(&mut self) -> &mut BTreeMap<String, Value> {
        &mut self.fiber_refs
    }

    fn a_cached_cells_mut(&mut self) -> &mut BTreeMap<usize, CachedCellState> {
        &mut self.cached_cells
    }

    fn a_take_pending(&mut self) -> Value {
        self.pending.take().expect("pending async result")
    }

    fn a_take_opt_pending(&mut self) -> Option<Value> {
        self.pending.take()
    }

    fn a_set_pending_value(&mut self, val: Value) {
        self.pending = Some(val);
    }

    fn a_materialize_val(&mut self, val: Value) -> Value {
        val
    }

    fn a_drop_val(&mut self, val: Value) -> Result<(), Error> {
        self.heap.drop_value(val)
    }

    fn a_take_failure(&mut self) -> CauseToken {
        self.failure.take().expect("failure root")
    }

    fn a_take_opt_failure(&mut self) -> Option<CauseToken> {
        self.failure.take()
    }

    fn a_set_failure_elected(&mut self, cause: CauseToken) {
        self.failure = Some(cause);
        self.failure_elected = true;
    }

    fn a_clear_failure_elected(&mut self) {
        self.failure_elected = false;
    }

    fn a_set_failure_unelected(&mut self, cause: CauseToken) {
        self.failure = Some(cause);
        self.failure_elected = false;
    }

    fn a_store_val(&mut self, binding: Local, val: Value) -> Result<(), Error> {
        self.store(binding, val)
    }

    fn a_store_value(&mut self, binding: Local, val: Value) -> Result<(), Error> {
        self.store(binding, val)
    }

    fn a_check_active_interrupt(&mut self) -> Result<bool, Error> {
        self.check_active_interrupt()
    }

    fn a_skip_interrupted_handler(&mut self) -> Result<bool, Error> {
        self.skip_interrupted_handler()
    }

    fn a_deliver_end(&mut self, next: Destination) -> Result<(), Error> {
        self.returned_frame(next)
    }

    fn a_fail_end(&mut self, next: Destination) -> Result<(), Error> {
        self.fail_destination(next)
    }

    fn a_take_discard(&mut self) -> Discard {
        self.discard.take().expect("active transfer")
    }

    fn a_set_discard(&mut self, discard: Discard) {
        self.discard = Some(discard);
    }

    fn a_discard_aborted(&self) -> bool {
        self.discard.as_ref().expect("active transfer").aborted
    }

    fn a_owner_needs_async_close(&self, owner: usize) -> bool {
        self.owner_needs_async_close(owner)
    }

    fn a_close_extra_owner(&mut self, owner: usize) -> Result<(), Error> {
        self.close_mirrored_owner(owner)
    }

    fn a_close_owner_sync(&mut self, owner: usize) -> Result<(), Error> {
        self.close_owner(owner)
    }

    fn a_begin_close_scope_discard(
        &mut self,
        owner: usize,
        previous: usize,
        paused: Discard,
        exit_override: Option<CauseToken>,
    ) -> Result<(), Error> {
        self.begin_close_scope_with_override(
            owner,
            previous,
            ScopeOutcome::Discard(Box::new(paused)),
            exit_override,
            false,
        )
    }

    fn a_await_discard_cleanup_done(
        &mut self,
        task: Value,
        saved_mask: usize,
        masked: bool,
        paused: Discard,
    ) -> Result<(), Error> {
        self.scratch.extend([task, Value::Unit]);
        self.await_task_fresh(Destination::DiscardCleanupDone {
            saved_mask,
            masked,
            paused: Box::new(paused),
        })
    }

    fn a_apply_on_exit_discard_run_fin(
        &mut self,
        decide: Value,
        exit_val: Value,
        saved_mask: usize,
        masked: bool,
        paused: Discard,
    ) -> Result<(), Error> {
        self.scratch.extend([decide, exit_val]);
        self.apply_fresh(Destination::OnExitDiscardRunFin {
            saved_mask,
            masked,
            paused: Box::new(paused),
        })
    }

    fn a_await_ensuring_done(
        &mut self,
        finalizer: Value,
        outcome: BracketOutcome,
        saved_mask: usize,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([finalizer, Value::Unit]);
        self.await_task_fresh(Destination::EnsuringDone {
            outcome,
            saved_mask,
            binding,
        })
    }

    fn a_apply_on_exit_run_fin(
        &mut self,
        decide: Value,
        exit_val: Value,
        outcome: BracketOutcome,
        saved_mask: usize,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([decide, exit_val]);
        self.apply_fresh(Destination::OnExitRunFin {
            outcome,
            saved_mask,
            binding,
        })
    }

    fn a_await_on_exit_finish(
        &mut self,
        task: Value,
        outcome: BracketOutcome,
        saved_mask: usize,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([task, Value::Unit]);
        self.await_task_fresh(Destination::OnExitFinish {
            outcome,
            saved_mask,
            binding,
        })
    }

    fn a_apply_catch_cause(
        &mut self,
        handler: Value,
        cause: CauseToken,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([handler, cause.into_value()]);
        self.apply_fresh(Destination::Bind(binding))
    }
}

impl Machine<'_, '_> {
    fn finish_masked_cleanup_ok(
        &mut self,
        outcome: BracketOutcome,
        saved_mask: usize,
        binding: Local,
    ) -> Result<(), Error> {
        kernel_async_ends::finish_masked_cleanup_ok(self, outcome, saved_mask, binding)
    }

    fn finish_masked_cleanup_err(
        &mut self,
        outcome: BracketOutcome,
        saved_mask: usize,
    ) -> Result<(), Error> {
        kernel_async_ends::finish_masked_cleanup_err(self, outcome, saved_mask)
    }

    fn returned_async_destination(&mut self, destination: Destination) -> Result<(), Error> {
        match destination {
            Destination::RestoreMask {
                saved_mask,
                check_on_exit,
                next,
            } => kernel_async_ends::deliver_restore_mask(self, saved_mask, check_on_exit, *next),
            Destination::DiscardCleanupDone {
                saved_mask,
                masked,
                paused,
            } => kernel_async_ends::deliver_discard_cleanup_done(self, saved_mask, masked, *paused),
            Destination::OnExitDiscardRunFin {
                saved_mask,
                masked,
                paused,
            } => kernel_async_ends::deliver_on_exit_discard_run_fin(self, saved_mask, masked, *paused),
            Destination::EnsuringFinish { finalizer, binding } => {
                kernel_async_ends::deliver_ensuring_finish(self, finalizer, binding)
            }
            Destination::EnsuringDone {
                outcome,
                saved_mask,
                binding,
            }
            | Destination::OnExitFinish {
                outcome,
                saved_mask,
                binding,
            } => {
                let ignored = self.pending.take().expect("cleanup return");
                self.heap.drop_value(ignored)?;
                self.finish_masked_cleanup_ok(outcome, saved_mask, binding)
            }
            other => self.returned_effect_destination(other),
        }
    }

    fn returned_effect_destination(&mut self, destination: Destination) -> Result<(), Error> {
        match destination {
            Destination::OnExitDecide {
                interruptible,
                decide,
                binding,
            } => kernel_async_ends::deliver_on_exit_decide(self, interruptible, decide, binding),
            Destination::OnExitRunFin {
                outcome,
                saved_mask,
                binding,
            } => kernel_async_ends::deliver_on_exit_run_fin(self, outcome, saved_mask, binding),
            Destination::CatchCause { handler, binding } => {
                self.heap.drop_value(handler)?;
                let val = self.pending.take().expect("catch_cause ok");
                self.store(binding, val)
            }
            Destination::OrDie { binding } => {
                let val = self.pending.take().expect("or_die ok");
                self.store(binding, val)
            }
            Destination::TimedFinish { start_ns, binding } => {
                kernel_async_ends::deliver_timed_finish(self, start_ns, binding)
            }
            Destination::CachedComplete { cell_id, next } => {
                self.complete_cached_cell(cell_id, *next)
            }
            other => self.returned_context_destination(other),
        }
    }

    fn complete_cached_cell(&mut self, cell_id: usize, next: Destination) -> Result<(), Error> {
        kernel_async_ends::complete_cached_cell(self, cell_id, next)
    }

    fn returned_context_destination(&mut self, destination: Destination) -> Result<(), Error> {
        match destination {
            Destination::ProvideContext { context, binding } => {
                self.heap.drop_value(context)?;
                let val = self.pending.take().expect("provide context ok");
                self.store(binding, val)
            }
            Destination::WithServices { services, next } => {
                self.heap.drop_values(services)?;
                self.returned_frame(*next)
            }
            Destination::RestoreFiberRef {
                key,
                previous,
                binding,
            } => kernel_async_ends::deliver_restore_fiber_ref(self, key, previous, binding),
            Destination::RestoreOwnerEvidence {
                previous,
                evidence,
                binding,
            } => {
                self.current_owner = previous;
                self.current_evidence = evidence;
                let val = self.pending.take().expect("owner_run ok");
                self.store(binding, val)
            }
            Destination::RestoreEnvRefs { previous, binding } => {
                kernel_async_ends::deliver_restore_env_refs(self, previous, binding)
            }
            Destination::RestoreRandom {
                previous,
                rng_id,
                binding,
            } => {
                self.seeded_random = previous;
                self.isaac_rngs.remove(&rng_id);
                let val = self.pending.take().expect("with_seed ok");
                self.store(binding, val)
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
            _ => unreachable!("non-async destination"),
        }
    }
}
