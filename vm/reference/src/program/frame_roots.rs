// Frame-resource release, root draining, and continuation tombstone cleanup.
impl Machine<'_, '_> {
    fn drain_discard_roots(&mut self, discard: Discard, roots: &mut Vec<Value>) {
        kernel_unwind::drain_discard_roots(self, discard, roots);
    }

    fn drain_closing_scope_roots(&mut self, state: ClosingScopeState, roots: &mut Vec<Value>) {
        kernel_unwind::drain_closing_scope_roots(self, state, roots);
    }

    fn drain_destination_roots(&mut self, destination: Destination, roots: &mut Vec<Value>) {
        match destination {
            Destination::Catch { handler, .. }
            | Destination::CatchDefect { handler, .. }
            | Destination::CatchCause { handler, .. } => {
                roots.push(handler);
            }
            Destination::Loop { args, .. } => roots.extend(args),
            Destination::CliStep { state, .. } => state.drain_roots(roots),
            Destination::ListSort { state, .. } => state.drain_roots(roots),
            Destination::ListCb { state, .. } => state.drain_roots(roots),
            Destination::GenerateStrict { items, .. } => roots.extend(items),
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
            } => {
                roots.push(resource);
                roots.push(release_fn);
            }
            Destination::BracketFinish { outcome, .. }
            | Destination::EnsuringDone { outcome, .. }
            | Destination::OnExitRunFin { outcome, .. }
            | Destination::OnExitFinish { outcome, .. } => match outcome {
                BracketOutcome::Success(v) => roots.push(v),
                BracketOutcome::Failure(cause) => roots.push(cause.into_value()),
            },
            Destination::ClosingScope { state } => self.drain_closing_scope_roots(*state, roots),
            Destination::DiscardCleanupDone { paused, .. }
            | Destination::OnExitDiscardRunFin { paused, .. } => {
                self.drain_discard_roots(*paused, roots);
            }
            Destination::RestoreMask { next, .. } | Destination::CachedComplete { next, .. } => {
                self.drain_destination_roots(*next, roots);
            }
            Destination::EnsuringFinish { finalizer, .. } => roots.push(finalizer),
            Destination::OnExitDecide { decide, .. } => roots.push(decide),
            Destination::ProvideContext { context, .. } => roots.push(context),
            Destination::WithServices { services, next } => {
                roots.extend(services);
                self.drain_destination_roots(*next, roots);
            }
            Destination::RestoreFiberRef { previous, .. } => roots.extend(previous),
            Destination::RestoreEnvRefs { previous, .. } => roots.extend(previous.into_values()),
            Destination::LayerBuildFinish { prev_memo, .. } => roots.extend(prev_memo),
            Destination::HostSyncCallback { remaining_args, .. }
            | Destination::HostApplyChain { remaining_args } => {
                roots.extend(remaining_args);
            }
            Destination::OrDie { .. }
            | Destination::RestoreOwnerEvidence { .. }
            | Destination::TimedFinish { .. }
            | Destination::RestoreRandom { .. }
            | Destination::RecoverySelection { .. }
            | Destination::RecoveryHelper { .. }
            | Destination::RecoveryBody { .. }
            | Destination::LayerRun { .. }
            | Destination::Handle { .. }
            | Destination::Discontinue { .. }
            | Destination::Invocation(_)
            | Destination::Top
            | Destination::Bind(_)
            | Destination::Initialize { .. }
            | Destination::Modify { .. }
            | Destination::CloseScope { .. }
            | Destination::RestoreOwner { .. }
            | Destination::FunctionBoundary { .. }
            | Destination::GeneratorStep { .. }
            | Destination::LazyComplete { .. }
            | Destination::CaptureExit { .. }
            | Destination::RaiseFromCatch
            | Destination::ForeignLayerBuildFinish { .. }
            | Destination::DiscardFinalizer => {}
        }
    }

    fn drain_frame_roots(&mut self, mut frame: Frame, roots: &mut Vec<Value>) {
        frame.locals.drain_values(roots);
        kernel_cleanup::detach_frame_vars(self.heap, mem::take(&mut frame.vars), roots);
        kernel_cleanup::drain_frame_iterators(self, mem::take(&mut frame.iterators), roots);
        self.drain_destination_roots(frame.destination, roots);
    }

    fn release_frame_resources(&mut self, frame: &mut Frame) -> Result<Vec<Frame>, Error> {
        let vars = mem::take(&mut frame.vars);
        let iterators = mem::take(&mut frame.iterators);
        kernel_cleanup::release_frame_resources(self, vars, iterators, Vec::new())
    }

    fn queue_discard_frames(&mut self, frames: Vec<Frame>) {
        kernel_cleanup::queue_discard_frames(self, frames);
    }

    /// Reclaims map tombstones for already-consumed or already-discontinued continuations.
    /// Live unresumed continuations are discontinued by `Destination::Discontinue` when
    /// their control arm exits, preserving the exact discontinuation timing.
    fn drain_dropped_continuations(&mut self) {
        drain_dropped_continuations(self.heap, self.execution, &mut self.continuations);
    }

    fn finalizer_roots(finalizer: Finalizer, roots: &mut Vec<Value>) {
        match finalizer {
            Finalizer::Task { task: v, services }
            | Finalizer::WithCause { func: v, services }
            | Finalizer::WithExit { func: v, services } => {
                roots.push(v);
                roots.extend(services);
            }
            Finalizer::Release {
                value,
                release_fn,
                services,
            } => {
                roots.push(value);
                roots.push(release_fn);
                roots.extend(services);
            }
            Finalizer::CloseChildOwner(_) | Finalizer::ReleaseMemo { .. } => {}
        }
    }
}
