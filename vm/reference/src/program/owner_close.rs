// Full C0-C6 owner close state machine via flick_vm_kernel::scope_close + Reference traces.

impl ScopeCloseHost for Machine<'_, '_> {
    type Id = ObjectId;
    type Val = Value;
    type Cause = CauseToken;
    type Heap = Heap;
    type Binding = Local;
    type Discard = Discard;

    fn has_extra_owner_work(&self, owner: usize) -> bool {
        self.foreign.mirrored_owners.contains(&owner)
    }

    fn close_extra_owner(&mut self, owner: usize) -> Result<(), Error> {
        self.close_mirrored_owner(owner)
    }

    fn trace_register_finalizer(&mut self, owner: usize) {
        self.trace_register_finalizer(owner, LeanRule::IntrinsicScopeAddFinalizer);
    }

    fn trace_snapshot_owner_fins(&mut self, owner: usize) {
        self.trace_snapshot_owner_fins(owner);
    }

    fn trace_pop_finalizer(&mut self, owner: usize) {
        self.trace_pop_finalizer(owner);
    }

    fn trace_retire_owner(&mut self, owner: usize, previous: usize, resuming_unwind: bool) {
        self.trace_retire_owner(owner, previous, resuming_unwind);
    }

    fn scope_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn owners_slice(&self) -> &[OwnerState] {
        &self.owners
    }

    fn owners_slice_mut(&mut self) -> &mut [OwnerState] {
        &mut self.owners
    }

    fn heap_and_owners_mut(&mut self) -> (&mut Heap, &mut [OwnerState]) {
        (self.heap, &mut self.owners)
    }

    fn closing_scopes_mut(&mut self) -> &mut flick_vm_core::IdMap<Box<ClosingScopeState>> {
        &mut self.closing_scopes
    }

    fn active_fiber_id(&self) -> usize {
        self.active_fiber
    }

    fn current_owner_mut(&mut self) -> &mut usize {
        &mut self.current_owner
    }

    fn mask_depth(&self) -> usize {
        self.mask_depth
    }

    fn mask_depth_mut(&mut self) -> &mut usize {
        &mut self.mask_depth
    }

    fn fuel_mut(&mut self) -> &mut u64 {
        &mut self.fuel
    }

    fn heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn peek_discard_exit_cause<'a>(&self, discard: &'a Discard) -> Option<&'a CauseToken> {
        Self::peek_discard_exit_cause(&discard.next)
    }

    fn drain_closing_scope_roots(&mut self, state: ClosingScopeState, roots: &mut Vec<Value>) {
        self.drain_closing_scope_roots(state, roots);
    }

    fn stop_fiber_group_for_close(
        &mut self,
        group_id: usize,
        owner: usize,
    ) -> Result<Option<usize>, Error> {
        self.stop_fiber_group_for_close(group_id, owner)
    }

    fn request_fiber_interrupt(&mut self, fiber: usize, by: u64) -> Result<(), Error> {
        self.request_interrupt(fiber, by)
    }

    fn park_for_scope(&mut self, reason: ParkReason) -> Result<(), Error> {
        self.park_current(reason)
    }

    fn release_memo_observer(
        &mut self,
        memo_id: usize,
        layer_id: ObjectId,
        entry_owner: usize,
    ) -> Option<usize> {
        self.release_memo_observer(memo_id, layer_id, entry_owner)
    }

    fn push_finalizer_roots_to_scratch(&mut self, fin: Finalizer) {
        Self::finalizer_roots(fin, &mut self.scratch);
    }

    fn raise_owner_closed_defect(&mut self, defect: DefectSpec) -> Result<(), Error> {
        self.raise_defect(defect)
    }

    fn start_finalizer_await(
        &mut self,
        task: Value,
        services: Vec<Value>,
        next_state: Option<Box<ClosingScopeState>>,
        binding: Option<Local>,
        saved_mask: Option<usize>,
    ) -> Result<(), Error> {
        let next = Self::finalizer_dest(services, next_state, binding, saved_mask);
        self.scratch.extend([task, Value::Unit]);
        self.await_task_fresh(next)
    }

    fn start_finalizer_apply(
        &mut self,
        func: Value,
        arg: Value,
        services: Vec<Value>,
        next_state: Option<Box<ClosingScopeState>>,
        binding: Option<Local>,
        saved_mask: Option<usize>,
    ) -> Result<(), Error> {
        let next = Self::finalizer_dest(services, next_state, binding, saved_mask);
        self.scratch.extend([func, arg]);
        self.apply_fresh(next)
    }

    fn take_failure_cause(&mut self) -> Option<CauseToken> {
        self.failure.take()
    }

    fn set_failure_cause(&mut self, cause: CauseToken, elected: bool) {
        self.failure = Some(cause);
        self.failure_elected = elected;
    }

    fn pending_interrupt_by(&self) -> Option<u64> {
        self.interrupt_requested
    }

    fn make_interrupt_cause(&mut self, by: u64) -> Result<CauseToken, Error> {
        self.interrupt_cause(by)
    }

    fn check_active_interrupt_for_scope(&mut self) -> Result<bool, Error> {
        self.check_active_interrupt()
    }

    fn drop_scope_val(&mut self, val: Value) -> Result<(), Error> {
        self.heap.drop_value(val)
    }

    fn deliver_scope_normal_val(
        &mut self,
        binding: Option<Local>,
        value: Value,
    ) -> Result<(), Error> {
        if let Some(binding) = binding {
            self.store(binding, value)
        } else {
            self.top = Some(value);
            Ok(())
        }
    }

    fn escalate_discard(
        &mut self,
        discard: Discard,
        fin_cause: CauseToken,
        elect_on_fail: bool,
    ) -> Result<(), Error> {
        self.escalate_paused_discard(discard, fin_cause, elect_on_fail)
    }

    fn set_active_discard(&mut self, discard: Discard) {
        self.discard = Some(discard);
    }
}

impl Machine<'_, '_> {
    fn finalizer_dest(
        services: Vec<Value>,
        next_state: Option<Box<ClosingScopeState>>,
        binding: Option<Local>,
        saved_mask: Option<usize>,
    ) -> Destination {
        let inner = if let Some(state) = next_state {
            Destination::ClosingScope { state }
        } else {
            Destination::RestoreMask {
                saved_mask: saved_mask.expect("registered finalizer saved mask"),
                check_on_exit: true,
                next: Box::new(Destination::Bind(binding.expect("registered finalizer binding"))),
            }
        };
        if services.is_empty() {
            inner
        } else {
            Destination::WithServices {
                services,
                next: Box::new(inner),
            }
        }
    }

    fn resume_owner_close(&mut self, owner: usize) -> Result<(), Error> {
        scope_close::resume_owner_close(self, owner)
    }

    fn step_close_scope(&mut self, state: Box<ClosingScopeState>) -> Result<(), Error> {
        scope_close::step_close_scope(self, state)
    }

    fn finalizer_failed(&mut self, state: Box<ClosingScopeState>) -> Result<(), Error> {
        scope_finalizers::finalizer_failed(self, state)
    }

    pub(super) fn complete_scope_outcome(
        &mut self,
        outcome: ScopeOutcome,
        finalizer_failure: Option<CauseToken>,
        elect_on_fail: bool,
    ) -> Result<(), Error> {
        scope_finalizers::complete_scope_outcome(
            self,
            outcome,
            finalizer_failure,
            elect_on_fail,
        )
    }

    pub(super) fn escalate_paused_discard(
        &mut self,
        discard: Discard,
        fin_cause: CauseToken,
        elect_on_fail: bool,
    ) -> Result<(), Error> {
        kernel_unwind::escalate_paused_discard(self, discard, fin_cause, elect_on_fail)
    }

    pub(super) fn peek_discard_exit_cause(next: &TransferNext) -> Option<&CauseToken> {
        kernel_unwind::peek_discard_exit_cause(next)
    }
}
