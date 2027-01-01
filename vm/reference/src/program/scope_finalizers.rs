// Lazy cells, resource acquisition, finalizer registration, and scope-close entry points.
impl Machine<'_, '_> {
    fn control_intrinsic(&mut self, kind: Intrinsic, binding: Local) -> Result<bool, Error> {
        match kind {
            Intrinsic::LazyMake | Intrinsic::LazyMakeLocal => {
                let task = self.scratch.pop().expect("lazy task");
                kernel_lazy::make_lazy(
                    self,
                    binding,
                    task,
                    matches!(kind, Intrinsic::LazyMakeLocal),
                )?;
            }
            Intrinsic::LazyForce => self.lazy_force(binding)?,
            Intrinsic::ScopeAddFinalizer => {
                let task = self.scratch.pop().expect("finalizer task");
                let services = self.snapshot_active_services()?;
                self.register_scope_finalizer(binding, Finalizer::Task { task, services })?;
            }
            Intrinsic::ScopeAddFinalizerExit => {
                let func = self.scratch.pop().expect("exit finalizer");
                let services = self.snapshot_active_services()?;
                self.register_scope_finalizer(binding, Finalizer::WithCause { func, services })?;
            }
            Intrinsic::ScopeAddClose => {
                let func = self.scratch.pop().expect("close callback");
                let services = self.snapshot_active_services()?;
                self.register_scope_finalizer(binding, Finalizer::WithExit { func, services })?;
            }
            Intrinsic::AcquireRelease => {
                let release = self.scratch.pop().expect("release fn");
                let acquire = self.scratch.pop().expect("acquire task");
                kernel_resources::start_acquire_release(self, acquire, release, binding)?;
            }
            Intrinsic::Bracket => {
                let release_fn = self.scratch.pop().expect("bracket release");
                let use_fn = self.scratch.pop().expect("bracket use");
                let acquire = self.scratch.pop().expect("bracket acquire");
                kernel_resources::start_bracket(self, acquire, use_fn, release_fn, binding)?;
            }
            Intrinsic::Uninterruptible => {
                let task = self.scratch.pop().expect("masked task");
                kernel_resources::start_uninterruptible(self, task, binding)?;
            }
            Intrinsic::SeqOfList => {
                let list = self.scratch.pop().expect("list for Seq.of_list");
                let value = self.heap.allocate(Data::Seq(SeqData::FromList(list)));
                self.store(binding, value)?;
            }
            Intrinsic::SeqToList => self.seq_to_list(binding)?,
            _ => return Ok(false),
        }
        Ok(true)
    }

    /// Conservatively reports whether an enclosing frame can recover from an
    /// interrupt-bearing cause, trigger a discard, or execute user code after
    /// unwinding/discarding a `LazyComplete` frame. Keep this match exhaustive
    /// so every new `Destination` variant is classified explicitly.
    fn destination_can_reset_local(&self, dest: &Destination) -> bool {
        match dest {
            Destination::Handle { activation, .. } => self
                .activations
                .get(activation)
                .is_none_or(|act| act.errors.is_some() || !act.operations.is_empty()),
            // `CloseScope` returns `true` unconditionally because the lazy
            // initializer itself may register `defer`/finalizers or children on
            // the enclosing scope owner before unwinding.
            Destination::Catch { .. }
            | Destination::CaptureExit { .. }
            | Destination::CatchDefect { .. }
            | Destination::CatchCause { .. }
            | Destination::EnsuringFinish { .. }
            | Destination::OnExitDecide { .. }
            | Destination::BracketRelease { .. }
            | Destination::CloseScope { .. }
            | Destination::ClosingScope { .. }
            | Destination::LayerRun { .. }
            | Destination::LayerBuildFinish { .. }
            | Destination::ForeignLayerBuildFinish { .. }
            | Destination::HostSyncCallback { .. }
            | Destination::Discontinue { .. }
            | Destination::Invocation(_)
            | Destination::DiscardCleanupDone { .. }
            | Destination::OnExitDiscardRunFin { .. }
            | Destination::BracketFinish { .. }
            | Destination::EnsuringDone { .. }
            | Destination::OnExitRunFin { .. }
            | Destination::OnExitFinish { .. } => true,
            Destination::RestoreMask { next, .. }
            | Destination::WithServices { next, .. }
            | Destination::CachedComplete { next, .. } => self.destination_can_reset_local(next),
            Destination::Top
            | Destination::Bind(_)
            | Destination::Initialize { .. }
            | Destination::Modify { .. }
            | Destination::FunctionBoundary { .. }
            | Destination::Loop { .. }
            | Destination::GenerateStrict { .. }
            | Destination::GeneratorStep { .. }
            | Destination::LazyComplete { .. }
            | Destination::AcquireRegister { .. }
            | Destination::BracketUse { .. }
            | Destination::RestoreOwner { .. }
            | Destination::RestoreOwnerEvidence { .. }
            | Destination::RestoreFiberRef { .. }
            | Destination::RestoreEnvRefs { .. }
            | Destination::RestoreRandom { .. }
            | Destination::ProvideContext { .. }
            | Destination::OrDie { .. }
            | Destination::TimedFinish { .. }
            | Destination::RecoverySelection { .. }
            | Destination::RecoveryHelper { .. }
            | Destination::RecoveryBody { .. }
            | Destination::RaiseFromCatch
            | Destination::CliStep { .. }
            | Destination::ListSort { .. }
            | Destination::ListCb { .. }
            | Destination::HostApplyChain { .. }
            | Destination::DiscardFinalizer => false,
        }
    }

    fn has_local_reset_frame(&self) -> bool {
        self.frames
            .iter()
            .any(|frame| self.destination_can_reset_local(&frame.destination))
    }

    fn lazy_force(&mut self, binding: Local) -> Result<(), Error> {
        let handle_val = if self.scratch.is_empty() {
            Value::Unit
        } else {
            self.scratch.remove(0)
        };
        self.release_operands()?;
        let res = kernel_lazy::force_lazy(self, binding, &handle_val);
        let drop_res = self.heap.drop_value(handle_val);
        res?;
        drop_res
    }

    fn register_scope_finalizer(
        &mut self,
        binding: Local,
        finalizer: Finalizer,
    ) -> Result<(), Error> {
        scope_finalizers::register_scope_finalizer(self, binding, finalizer)
    }

    pub(super) fn owner_needs_async_close(&self, owner: usize) -> bool {
        scopes::owner_needs_async_close(
            &self.owners,
            owner,
            self.foreign.mirrored_owners.contains(&owner),
        )
    }

    pub(super) fn begin_close_scope(
        &mut self,
        owner: usize,
        previous: usize,
        outcome: ScopeOutcome,
    ) -> Result<(), Error> {
        self.begin_close_scope_elect(owner, previous, outcome, false)
    }

    pub(super) fn begin_close_scope_elect(
        &mut self,
        owner: usize,
        previous: usize,
        outcome: ScopeOutcome,
        elect_on_fail: bool,
    ) -> Result<(), Error> {
        self.begin_close_scope_with_override(owner, previous, outcome, None, elect_on_fail)
    }

    pub(super) fn begin_close_scope_with_override(
        &mut self,
        owner: usize,
        previous: usize,
        outcome: ScopeOutcome,
        exit_override: Option<CauseToken>,
        elect_on_fail: bool,
    ) -> Result<(), Error> {
        scope_close::begin_close_scope_with_override(
            self,
            owner,
            previous,
            outcome,
            exit_override,
            elect_on_fail,
        )
    }
}

impl LazyHost for Machine<'_, '_> {
    type Id = ObjectId;
    type Val = Value;
    type Cause = CauseToken;
    type Heap = Heap;
    type Binding = Local;

    fn z_execution(&self) -> usize {
        self.execution
    }

    fn z_active_fiber(&self) -> usize {
        self.active_fiber
    }

    fn z_heap(&self) -> &Heap {
        self.heap
    }

    fn z_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn z_lazies_mut(&mut self) -> &mut Vec<Value> {
        &mut self.lazies
    }

    fn z_lazy_waiters_mut(&mut self) -> &mut flick_vm_core::KeyedSlab<ObjectId, Vec<(usize, Local)>> {
        &mut self.lazy_waiters
    }

    fn z_fiber_table_mut(&mut self) -> &mut flick_vm_core::IdMap<FiberRecord> {
        &mut self.fiber_table
    }

    fn z_run_queue_push_back(&mut self, fib: usize) {
        self.run_queue.push_back(fib);
    }

    fn z_take_pending(&mut self) -> Value {
        self.pending.take().expect("lazy result")
    }

    fn z_materialize_val(&mut self, val: Value) -> Value {
        val
    }

    fn z_failure_ref(&self) -> Option<&CauseToken> {
        self.failure.as_ref()
    }

    fn z_replace_failure_elected(&mut self, cause: CauseToken) -> Option<CauseToken> {
        let prev = self.failure.replace(cause);
        self.failure_elected = true;
        prev
    }

    fn z_has_local_reset_frame(&self) -> bool {
        self.has_local_reset_frame()
    }

    fn z_park_lazy(&mut self, reason: ParkReason) -> Result<(), Error> {
        self.park_current(reason)
    }

    fn z_store_value(&mut self, binding: Local, val: Value) -> Result<(), Error> {
        self.store(binding, val)
    }

    fn z_await_lazy_start(
        &mut self,
        task: Value,
        lazy_id: ObjectId,
        lazy_exec: usize,
        binding: Local,
    ) -> Result<(), Error> {
        let lazy = LazyHandle::from_raw(lazy_id, lazy_exec);
        self.scratch.extend([task, Value::Unit]);
        self.await_task(Destination::LazyComplete { lazy, binding })
    }

    fn z_await_lazy_handoff(
        &mut self,
        wfib: usize,
        task: Value,
        lazy_id: ObjectId,
        lazy_exec: usize,
        binding: Local,
    ) -> Result<(), Error> {
        let lazy = LazyHandle::from_raw(lazy_id, lazy_exec);
        let caller = self.active_fiber;
        self.switch_to_fiber(wfib);
        self.scratch.extend([task, Value::Unit]);
        let res = self.await_task_fresh(Destination::LazyComplete { lazy, binding });
        self.switch_to_fiber(caller);
        res
    }

    fn z_wake_fiber_with_value(&mut self, fib: usize, binding: Local, val: Value) -> Result<(), Error> {
        self.wake_fiber_with_value(fib, binding, val)
    }

    fn z_wake_fiber_with_failure(&mut self, fib: usize, cause: CauseToken) -> Result<(), Error> {
        self.wake_fiber_with_failure(fib, cause)
    }

    fn z_record_detached_cell(heap: &mut Heap) {
        heap.record_cell_detached_on_teardown();
    }
}

impl ResourceHost for Machine<'_, '_> {
    type Id = ObjectId;
    type Val = Value;
    type Cause = CauseToken;
    type Heap = Heap;
    type Binding = Local;

    fn rs_heap(&self) -> &Heap {
        self.heap
    }

    fn rs_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn rs_current_owner(&self) -> usize {
        self.current_owner
    }

    fn rs_owner_is_finalizing_or_closed(&self, owner: usize) -> bool {
        self.owners[owner].is_finalizing_or_closed()
    }

    fn rs_push_owner_finalizer(&mut self, owner: usize, fin: Finalizer) {
        self.owners[owner].finalizers.push(fin);
    }

    fn rs_snapshot_active_services(&mut self) -> Result<Vec<Value>, Error> {
        self.snapshot_active_services()
    }

    fn rs_mask_depth(&self) -> usize {
        self.mask_depth
    }

    fn rs_set_mask_depth(&mut self, depth: usize) {
        self.mask_depth = depth;
    }

    fn rs_take_pending(&mut self) -> Value {
        self.pending.take().expect("resource pending value")
    }

    fn rs_materialize_val(&mut self, val: Value) -> Value {
        val
    }

    fn rs_drop_val(&mut self, val: Value) -> Result<(), Error> {
        self.heap.drop_value(val)
    }

    fn rs_store_value(&mut self, binding: Local, val: Value) -> Result<(), Error> {
        self.store(binding, val)
    }

    fn rs_failure_ref(&self) -> Option<&CauseToken> {
        self.failure.as_ref()
    }

    fn rs_take_opt_failure(&mut self) -> Option<CauseToken> {
        self.failure.take()
    }

    fn rs_clear_failure_elected(&mut self) {
        self.failure_elected = false;
    }

    fn rs_skip_interrupted_handler(&mut self) -> Result<bool, Error> {
        self.skip_interrupted_handler()
    }

    fn rs_check_active_interrupt(&mut self) -> Result<bool, Error> {
        self.check_active_interrupt()
    }

    fn rs_raise_defect(&mut self, spec: DefectSpec) -> Result<(), Error> {
        self.raise_defect(spec)
    }

    fn rs_await_acquire_register(
        &mut self,
        acquire: Value,
        saved_mask: usize,
        owner: usize,
        release: Value,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([acquire, Value::Unit]);
        self.await_task_fresh(Destination::RestoreMask {
            saved_mask,
            check_on_exit: false,
            next: Box::new(Destination::AcquireRegister {
                owner,
                release,
                binding,
            }),
        })
    }

    fn rs_await_bracket_use(
        &mut self,
        acquire: Value,
        saved_mask: usize,
        use_fn: Value,
        release_fn: Value,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([acquire, Value::Unit]);
        self.await_task_fresh(Destination::RestoreMask {
            saved_mask,
            check_on_exit: false,
            next: Box::new(Destination::BracketUse {
                use_fn,
                release_fn,
                binding,
            }),
        })
    }

    fn rs_await_uninterruptible(
        &mut self,
        task: Value,
        saved_mask: usize,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([task, Value::Unit]);
        self.await_task_fresh(Destination::RestoreMask {
            saved_mask,
            check_on_exit: true,
            next: Box::new(Destination::Bind(binding)),
        })
    }

    fn rs_apply_bracket_release(
        &mut self,
        use_fn: Value,
        resource: Value,
        saved_resource: Value,
        release_fn: Value,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([use_fn, resource]);
        self.apply(Destination::BracketRelease {
            resource: saved_resource,
            release_fn,
            binding,
        })
    }

    fn rs_apply_bracket_finish(
        &mut self,
        release_fn: Value,
        resource: Value,
        outcome: BracketOutcome,
        saved_mask: usize,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([release_fn, resource]);
        self.apply_fresh(Destination::BracketFinish {
            outcome,
            saved_mask,
            binding,
        })
    }

    fn rs_apply_catch_defect_handler(
        &mut self,
        handler: Value,
        msg: Value,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([handler, msg]);
        self.apply(Destination::Bind(binding))
    }
}
