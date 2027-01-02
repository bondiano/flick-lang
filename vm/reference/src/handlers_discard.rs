impl UnwindHost for Machine<'_, '_> {
    type Id = super::ObjectId;
    type Val = Value;
    type Cause = CauseToken;
    type Heap = Heap;
    type Binding = Local;
    type Frames = Vec<Frame>;
    type Frame = Frame;
    type End = Destination;
    type Loop = LoopContinueState;

    fn u_heap(&self) -> &Heap {
        self.heap
    }

    fn u_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn u_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn u_current_owner_mut(&mut self) -> &mut usize {
        &mut self.current_owner
    }

    fn u_restore_evidence(&mut self) {
        self.restore_evidence();
    }

    fn u_bump_handler_epoch(&mut self) {}

    fn u_restore_frames(&mut self, frames: Vec<Frame>) {
        self.frames.extend(frames);
    }

    fn u_drain_captured_roots(&mut self, mut frames: Vec<Frame>, roots: &mut Vec<Value>) {
        for frame in frames.drain(..) {
            self.drain_frame_roots(frame, roots);
        }
    }

    fn u_drain_loop_roots(state: LoopContinueState, roots: &mut Vec<Value>) {
        roots.extend(state.args);
    }

    fn u_invocations_remove(&mut self, id: usize) -> Option<Invocation> {
        self.invocations.remove(&id)
    }

    fn u_take_discard(&mut self) -> Option<Discard> {
        self.discard.take()
    }

    fn u_set_discard(&mut self, discard: Discard) {
        self.discard = Some(discard);
    }

    fn u_pop_discard_frame(&mut self) -> Option<Frame> {
        self.discard.as_mut().expect("active transfer").frames.pop()
    }

    fn u_extend_discard_frames(&mut self, frames: Vec<Frame>) {
        if !frames.is_empty() {
            self.discard
                .as_mut()
                .expect("active transfer")
                .frames
                .extend(frames);
        }
    }

    fn u_discard_frame_locals_and_resources(
        &mut self,
        frame: &mut Frame,
        roots: &mut Vec<Value>,
    ) -> Result<Vec<Frame>, Error> {
        roots.extend(mem::take(&mut frame.locals).into_values_vec());
        self.release_frame_resources(frame)
    }

    fn u_take_frame_end(frame: Frame) -> Destination {
        frame.destination
    }

    fn u_discard_frame_end(
        &mut self,
        destination: Destination,
        roots: Vec<Value>,
    ) -> Result<(), Error> {
        self.discard_frame_destination_with_roots(destination, roots)
    }

    fn u_take_failure(&mut self) -> Option<CauseToken> {
        self.failure.take()
    }

    fn u_replace_failure(&mut self, cause: CauseToken) -> Option<CauseToken> {
        self.failure.replace(cause)
    }

    fn u_set_failure(&mut self, cause: CauseToken, elected: bool) {
        self.failure = Some(cause);
        self.failure_elected = elected;
    }

    fn u_set_ready(&mut self, id: usize) {
        self.ready = Some(id);
    }

    fn u_restart_loop(&mut self, state: LoopContinueState) -> Result<(), Error> {
        for arg in &state.args {
            match self.heap.dup(arg) {
                Ok(dup) => self.scratch.push(dup),
                Err(err) => {
                    self.heap.drop_values(state.args)?;
                    return Err(err);
                }
            }
        }
        self.call(
            state.code,
            Destination::Loop {
                id: state.id,
                code: state.code,
                args: state.args,
                binding: state.binding,
            },
        )
    }

    fn u_store_val(&mut self, binding: Local, val: Value) -> Result<(), Error> {
        self.store(binding, val)
    }

    fn u_store_value(&mut self, binding: Local, val: Value) -> Result<(), Error> {
        self.store(binding, val)
    }

    fn u_complete_cutoff_frame(&mut self) -> Result<(), Error> {
        let mut frame = self.frames.pop().expect("cutoff cleanup frame");
        self.heap
            .drop_values(mem::take(&mut frame.locals).into_values_vec())?;
        let gen_frames = self.release_frame_resources(&mut frame)?;
        self.restore_evidence();
        let delivered = self.complete_cutoff_destination(frame.destination);
        self.queue_discard_frames(gen_frames);
        delivered
    }
}

impl Machine<'_, '_> {
    pub(super) fn unwind_discontinue(&mut self, cont_id: usize) {
        kernel_continuations::unwind_discontinue(self, cont_id);
    }

    pub(super) fn cleanup_handlers(&mut self, roots: &mut Vec<Value>) {
        kernel_continuations::cleanup_handlers(self, roots);
    }

    /// Internal abort/discontinuation cannot be intercepted by ordinary Try.
    pub(super) fn discard_step(&mut self) -> Result<(), Error> {
        kernel_unwind::discard_step(self)
    }

    fn discard_frame_destination(&mut self, destination: Destination) -> Result<(), Error> {
        self.discard_frame_destination_with_roots(destination, Vec::new())
    }

    fn discard_frame_destination_with_roots(
        &mut self,
        destination: Destination,
        mut roots: Vec<Value>,
    ) -> Result<(), Error> {
        match destination {
            Destination::RecoverySelection { id } => self.abandon_recovery(id)?,
            Destination::RecoveryBody {
                owner, evidence, ..
            } => {
                self.current_owner = owner;
                self.current_evidence = evidence;
            }
            Destination::LayerRun { provider, .. } => {
                let paused = self.discard.take().expect("active transfer");
                self.heap.drop_values(roots)?;
                return self
                    .leave_provider_outcome(provider, ScopeOutcome::Discard(Box::new(paused)));
            }
            Destination::Handle { activation, .. } => {
                let activation = self
                    .activations
                    .remove(&activation)
                    .expect("departed handler");
                self.current_owner = activation.owner;
                Self::activation_roots(activation, &mut roots);
            }
            Destination::Discontinue { cont_id, .. } => {
                if let Some(captured) = self
                    .continuations
                    .get_mut(&cont_id)
                    .and_then(|slot| slot.continuation.take())
                {
                    self.discard
                        .as_mut()
                        .expect("active transfer")
                        .frames
                        .extend(captured.frames);
                }
            }
            Destination::Invocation(id) => self.discard_invocation(id, &mut roots),
            Destination::Catch { handler, .. } | Destination::CatchDefect { handler, .. } => {
                roots.push(handler);
            }
            Destination::Initialize { name, .. } => {
                self.globals.remove(&name);
            }
            Destination::CloseScope {
                owner, previous, ..
            } => {
                self.heap.drop_values(roots)?;
                return kernel_async_ends::discard_close_scope(self, owner, previous);
            }
            Destination::ClosingScope { state } => {
                let owner = state.owner;
                let previous = state.previous;
                if state.masked {
                    self.mask_depth = state.saved_mask;
                }
                self.drain_closing_scope_roots(*state, &mut roots);
                self.close_mirrored_owner(owner)?;
                self.close_owner(owner)?;
                self.current_owner = previous;
            }
            Destination::RestoreOwner { previous, .. } => self.current_owner = previous,
            Destination::Loop { args: items, .. } | Destination::GenerateStrict { items, .. } => {
                roots.extend(items);
            }
            Destination::CliStep { state, .. } => state.drain_roots(&mut roots),
            Destination::ListSort { state, .. } => state.drain_roots(&mut roots),
            Destination::ListCb { state, .. } => state.drain_roots(&mut roots),
            Destination::GeneratorStep { gen_id, .. } => {
                if let Some(slot) = self.generators.get_mut(&gen_id) {
                    slot.run = GeneratorRun::Done;
                }
            }
            Destination::LazyComplete { lazy, .. } => {
                self.reset_lazy_or_handoff(&lazy)?;
            }
            other => return self.discard_cleanup_destination(other, roots),
        }
        self.heap.drop_values(roots)
    }

    fn discard_cleanup_destination(
        &mut self,
        destination: Destination,
        mut roots: Vec<Value>,
    ) -> Result<(), Error> {
        match destination {
            Destination::AcquireRegister { release, .. } => roots.push(release),
            Destination::BracketUse {
                use_fn, release_fn, ..
            } => {
                roots.push(use_fn);
                roots.push(release_fn);
            }
            Destination::BracketRelease {
                resource,
                release_fn,
                ..
            } => return self.discard_bracket_release(resource, release_fn, roots),
            Destination::BracketFinish {
                outcome,
                saved_mask,
                ..
            }
            | Destination::EnsuringDone {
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
            } => {
                self.mask_depth = saved_mask;
                if let Some(cause) = self.take_defect_outcome(outcome, &mut roots)? {
                    return self.escalate_discard_defect(cause, roots);
                }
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
                self.drain_discard_roots(*paused, &mut roots);
            }
            Destination::RestoreMask {
                saved_mask, next, ..
            } => {
                self.mask_depth = saved_mask;
                self.heap.drop_values(roots)?;
                return self.discard_frame_destination(*next);
            }
            Destination::EnsuringFinish { finalizer, .. } => {
                return self.discard_ensuring_finish(finalizer, roots);
            }
            Destination::OnExitDecide {
                interruptible,
                decide,
                ..
            } => return kernel_async_ends::discard_on_exit_decide(self, interruptible, decide, roots),
            other => return self.discard_env_destination(other, roots),
        }
        self.heap.drop_values(roots)
    }

    fn discard_ensuring_finish(
        &mut self,
        finalizer: Value,
        roots: Vec<Value>,
    ) -> Result<(), Error> {
        let paused = self.discard.take().expect("active transfer");
        self.heap.drop_values(roots)?;
        let saved_mask = self.mask_depth;
        self.mask_depth += 1;
        self.scratch.extend([finalizer, Value::Unit]);
        self.await_task_fresh(Destination::DiscardCleanupDone {
            saved_mask,
            masked: true,
            paused: Box::new(paused),
        })
    }

    fn discard_env_destination(
        &mut self,
        destination: Destination,
        mut roots: Vec<Value>,
    ) -> Result<(), Error> {
        match destination {
            Destination::CatchCause { handler, .. }
            | Destination::ProvideContext {
                context: handler, ..
            } => roots.push(handler),
            Destination::WithServices { services, next } => {
                roots.extend(services);
                self.heap.drop_values(roots)?;
                return self.discard_frame_destination(*next);
            }
            Destination::CachedComplete { next, .. } => {
                self.heap.drop_values(roots)?;
                return self.discard_frame_destination(*next);
            }
            Destination::RestoreFiberRef { key, previous, .. } => {
                let old = match previous {
                    Some(v) => self.fiber_refs.insert(key, v),
                    None => self.fiber_refs.remove(&key),
                };
                roots.extend(old);
            }
            Destination::RestoreOwnerEvidence {
                previous, evidence, ..
            } => {
                self.current_owner = previous;
                self.current_evidence = evidence;
            }
            Destination::RestoreEnvRefs { previous, .. } => {
                let old = mem::replace(&mut self.fiber_refs, previous);
                roots.extend(old.into_values());
            }
            Destination::RestoreRandom {
                previous, rng_id, ..
            } => {
                self.seeded_random = previous;
                self.isaac_rngs.remove(&rng_id);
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
            Destination::ForeignLayerBuildFinish { target, .. } => {
                return self.discard_foreign_layer_build_finish(target, roots);
            }
            Destination::OrDie { .. }
            | Destination::TimedFinish { .. }
            | Destination::RecoveryHelper { .. }
            | Destination::CaptureExit { .. }
            | Destination::Top
            | Destination::Bind(_)
            | Destination::Modify { .. }
            | Destination::FunctionBoundary { .. }
            | Destination::DiscardFinalizer => {}
            _ => unreachable!("handled in discard_frame_destination"),
        }
        self.heap.drop_values(roots)
    }

    fn take_defect_outcome(
        &self,
        outcome: BracketOutcome,
        roots: &mut Vec<Value>,
    ) -> Result<Option<super::CauseToken>, Error> {
        kernel_unwind::take_defect_outcome(self.heap, outcome, roots)
    }

    fn escalate_discard_defect(
        &mut self,
        cause: super::CauseToken,
        roots: Vec<Value>,
    ) -> Result<(), Error> {
        kernel_unwind::escalate_discard_defect(self, cause, roots)
    }

    fn discard_bracket_release(
        &mut self,
        resource: Value,
        release_fn: Value,
        roots: Vec<Value>,
    ) -> Result<(), Error> {
        let paused = self.discard.take().expect("active transfer");
        self.heap.drop_values(roots)?;
        let saved_mask = self.mask_depth;
        self.mask_depth += 1;
        self.scratch.extend([release_fn, resource]);
        self.apply_fresh(Destination::DiscardCleanupDone {
            saved_mask,
            masked: true,
            paused: Box::new(paused),
        })
    }

    fn discard_invocation(&mut self, id: usize, roots: &mut Vec<Value>) {
        let invocation = self.invocations.remove(&id).expect("departed invocation");
        roots.extend(invocation.callee);
        roots.extend(invocation.arguments);
        match invocation.end {
            InvocationEnd::Tail(id) => {
                let segment = self.segments.remove(&id).expect("departed tail segment");
                self.discard
                    .as_mut()
                    .expect("active transfer")
                    .frames
                    .extend(segment.frames);
            }
            InvocationEnd::Control { cont_id, .. } => {
                if let Some(captured) = self
                    .continuations
                    .get_mut(&cont_id)
                    .and_then(|slot| slot.continuation.take())
                {
                    self.discard
                        .as_mut()
                        .expect("active transfer")
                        .frames
                        .extend(captured.frames);
                }
            }
            InvocationEnd::Caller(_) | InvocationEnd::Abort(_) => {}
        }
    }
}
