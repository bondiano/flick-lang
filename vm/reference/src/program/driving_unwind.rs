// Frame unwinding, interrupted-handler skipping, and lazy unwind/handoff.

impl Machine<'_, '_> {
    /// Each suspended-frame crossing consumes one ordinary VM step.
    fn unwind(&mut self) -> Result<(), Error> {
        let snap = self.trace_snap();
        let mut frame = self.frames.pop().expect("raised frame");
        self.restore_evidence();
        let destination = mem::replace(&mut frame.destination, Destination::DiscardFinalizer);
        let unwind_kind = match &destination {
            Destination::Catch { .. } => LeanRule::UnwindCatch,
            Destination::CatchDefect { .. } => LeanRule::UnwindCatchDefect,
            Destination::CaptureExit { .. } => LeanRule::UnwindCaptureExit,
            Destination::Handle { .. } => LeanRule::UnwindHandlerError,
            Destination::CloseScope { .. } | Destination::LayerRun { .. } => LeanRule::UnwindScope,
            Destination::Discontinue { .. } => LeanRule::UnwindDiscontinue,
            _ => LeanRule::UnwindFrame,
        };
        self.heap
            .drop_values(mem::take(&mut frame.locals).into_values_vec())?;
        let gen_frames = self.release_frame_resources(&mut frame)?;
        let delivered = self.fail_destination(destination);
        self.queue_discard_frames(gen_frames);
        delivered?;
        let rule = if self.failure.is_some()
            && matches!(
                unwind_kind,
                LeanRule::UnwindCatch
                    | LeanRule::UnwindCatchDefect
                    | LeanRule::UnwindCaptureExit
                    | LeanRule::UnwindHandlerError
            ) {
            LeanRule::UnwindFrame
        } else {
            unwind_kind
        };
        self.trace_finish_step(rule, snap);
        Ok(())
    }

    fn skip_interrupted_handler(&mut self) -> Result<bool, Error> {
        kernel_recovery::skip_interrupted_handler(self)
    }

    fn fail_destination(&mut self, destination: Destination) -> Result<(), Error> {
        match destination {
            Destination::Handle {
                activation,
                binding,
            } => {
                if self.sandbox.abort.is_some() {
                    self.handler_abort_unwind(activation)
                } else {
                    self.handler_failed(activation, binding)
                }
            }
            Destination::Catch { handler, binding } => {
                if self.skip_interrupted_handler()? {
                    self.heap.drop_value(handler)?;
                    return Ok(());
                }
                self.pending_handler = Some(handler);
                self.begin_recovery(binding)
            }
            Destination::CaptureExit { binding } => {
                kernel_resources::unwind_capture_exit(self, binding)
            }
            Destination::CatchDefect { handler, binding } => {
                self.pending_handler = Some(handler);
                let handler = self.pending_handler.take().expect("defect handler");
                kernel_resources::unwind_catch_defect(self, handler, binding)
            }
            other => self.unwind_destination(other),
        }
    }

    fn unwind_destination(&mut self, destination: Destination) -> Result<(), Error> {
        match destination {
            Destination::RecoverySelection { id } => self.abandon_recovery(id)?,
            Destination::RecoveryBody {
                owner, evidence, ..
            } => {
                self.current_owner = owner;
                self.current_evidence = evidence;
            }
            Destination::LayerRun { provider, .. } => {
                let cause = self.failure.take().expect("provider failure cause");
                self.leave_provider_outcome(provider, ScopeOutcome::Failure(cause))?;
            }
            Destination::Discontinue { cont_id, .. } => self.unwind_discontinue(cont_id),
            Destination::Invocation(id) => self.invocation_failed(id)?,
            Destination::Initialize { name, .. } => {
                self.globals.remove(&name);
            }
            Destination::CloseScope {
                owner, previous, ..
            } => {
                let cause = self.failure.take().expect("scope failure cause");
                self.begin_close_scope(owner, previous, ScopeOutcome::Failure(cause))?;
            }
            Destination::ClosingScope { state } => self.finalizer_failed(state)?,
            Destination::RestoreOwner { previous, .. } => self.current_owner = previous,
            Destination::Loop { args, .. } => self.heap.drop_values(args)?,
            Destination::CliStep { state, .. } => {
                let mut roots = Vec::new();
                state.drain_roots(&mut roots);
                self.heap.drop_values(roots)?;
            }
            Destination::ListSort { state, .. } => {
                let mut roots = Vec::new();
                state.drain_roots(&mut roots);
                self.heap.drop_values(roots)?;
            }
            Destination::ListCb { state, .. } => self.unwind_list_cb(*state)?,
            Destination::GenerateStrict { items, .. } => self.heap.drop_values(items)?,
            Destination::GeneratorStep { gen_id, .. } => {
                if let Some(slot) = self.generators.get_mut(&gen_id) {
                    slot.run = GeneratorRun::Done;
                }
            }
            Destination::LazyComplete { lazy, .. } => self.unwind_lazy(&lazy)?,
            Destination::AcquireRegister { release, .. } => self.heap.drop_value(release)?,
            Destination::BracketUse {
                use_fn, release_fn, ..
            } => self.heap.drop_values(vec![use_fn, release_fn])?,
            Destination::BracketRelease {
                resource,
                release_fn,
                binding,
            } => self.unwind_bracket_release(resource, release_fn, binding)?,
            Destination::BracketFinish {
                outcome,
                saved_mask,
                ..
            } => self.finish_masked_cleanup_err(outcome, saved_mask)?,
            Destination::RestoreMask { .. }
            | Destination::DiscardCleanupDone { .. }
            | Destination::OnExitDiscardRunFin { .. }
            | Destination::EnsuringFinish { .. }
            | Destination::EnsuringDone { .. }
            | Destination::OnExitDecide { .. }
            | Destination::OnExitRunFin { .. }
            | Destination::OnExitFinish { .. }
            | Destination::CatchCause { .. }
            | Destination::OrDie { .. }
            | Destination::TimedFinish { .. }
            | Destination::CachedComplete { .. }
            | Destination::ProvideContext { .. }
            | Destination::WithServices { .. }
            | Destination::RestoreFiberRef { .. }
            | Destination::RestoreOwnerEvidence { .. }
            | Destination::RestoreEnvRefs { .. }
            | Destination::RestoreRandom { .. }
            | Destination::LayerBuildFinish { .. } => {
                self.unwind_async_destination(destination)?;
            }
            Destination::HostSyncCallback { .. }
            | Destination::HostApplyChain { .. }
            | Destination::ForeignLayerBuildFinish { .. } => {
                self.unwind_foreign_destination(destination)?;
            }
            Destination::RecoveryHelper { .. }
            | Destination::Top
            | Destination::Bind(_)
            | Destination::Modify { .. }
            | Destination::FunctionBoundary { .. }
            | Destination::RaiseFromCatch
            | Destination::DiscardFinalizer => {}
            Destination::Catch { .. }
            | Destination::CaptureExit { .. }
            | Destination::CatchDefect { .. }
            | Destination::Handle { .. } => unreachable!("handled in fail_destination"),
        }
        Ok(())
    }

    fn unwind_foreign_destination(&mut self, destination: Destination) -> Result<(), Error> {
        match destination {
            Destination::HostSyncCallback {
                req_id,
                remaining_args,
            } => {
                self.heap.drop_values(remaining_args.into_iter().collect())?;
                let cause = self.failure.take().expect("sync callback failure");
                self.failure_elected = false;
                self.foreign.sync_cb_result = Some((req_id, Err(cause)));
            }
            Destination::HostApplyChain { remaining_args } => {
                self.heap.drop_values(remaining_args.into_iter().collect())?;
            }
            Destination::ForeignLayerBuildFinish { or_die, target } => {
                let mut cause = self.failure.take().expect("host layer build failure");
                if or_die {
                    let conv = primitives::fails_to_dies_cause(self.heap, &cause, &mut FuelCounter(&mut self.fuel));
                    self.heap.drop_cause(cause)?;
                    cause = conv?;
                }
                self.deliver_layer_build_err(target, cause)?;
            }
            _ => unreachable!("non-foreign destination in unwind_foreign_destination"),
        }
        Ok(())
    }

    fn unwind_bracket_release(
        &mut self,
        resource: Value,
        release_fn: Value,
        binding: Local,
    ) -> Result<(), Error> {
        kernel_resources::unwind_bracket_release(self, resource, release_fn, binding)
    }

    fn unwind_lazy(&mut self, lazy: &LazyHandle) -> Result<(), Error> {
        kernel_lazy::unwind_lazy(self, lazy.id(), lazy.execution())
    }

    fn unwind_list_cb(&mut self, state: primitives::ListCbState) -> Result<(), Error> {
        let mut roots = Vec::new();
        state.drain_roots(&mut roots);
        self.heap.drop_values(roots)
    }

    pub(super) fn reset_lazy_or_handoff(&mut self, lazy: &LazyHandle) -> Result<(), Error> {
        kernel_lazy::reset_lazy_or_handoff(self, lazy.id(), lazy.execution())
    }
}
