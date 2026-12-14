//! Engine adapters for `flick-vm-kernel` scopes, finalizers, and close state machines.

use std::collections::BTreeMap;

use flick_vm_core::flat::{FlatCause, FlatHeap, FlatId, FlatVal};
use flick_vm_core::{DefectSpec, Error};
use flick_vm_kernel::scope_close::{
    BoxedClosingScope, ScopeCloseHost, begin_close_scope_with_override, resume_owner_close,
    step_close_scope,
};
use flick_vm_kernel::scope_finalizers::{
    complete_scope_outcome, finalizer_failed, register_scope_finalizer,
};
use flick_vm_kernel::scopes::{
    close_owner_sync, finalizer_roots as kernel_finalizer_roots, owner_needs_async_close,
};

use super::machine::{
    ClosingScopeState, ColdEnd, Discard, End, Finalizer, Machine, OwnerEvidence, OwnerState,
    ParkReason, ScopeOutcome,
};

impl ScopeCloseHost for Machine<'_, '_> {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;
    type Heap = FlatHeap;
    type Binding = usize;
    type Discard = Discard;

    fn bump_handler_epoch(&mut self) {
        Self::bump_handler_epoch(self);
    }

    fn scope_heap_mut(&mut self) -> &mut FlatHeap {
        self.heap
    }

    fn owners_slice(&self) -> &[OwnerState] {
        &self.owners
    }

    fn owners_slice_mut(&mut self) -> &mut [OwnerState] {
        &mut self.owners
    }

    fn heap_and_owners_mut(&mut self) -> (&mut FlatHeap, &mut [OwnerState]) {
        (self.heap, &mut self.owners)
    }

    fn closing_scopes_mut(&mut self) -> &mut BTreeMap<usize, BoxedClosingScope<Self>> {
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

    fn heap_and_fuel_mut(&mut self) -> (&mut FlatHeap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn peek_discard_exit_cause<'a>(&self, discard: &'a Discard) -> Option<&'a FlatCause> {
        Self::peek_discard_exit_cause(&discard.next)
    }

    fn drain_closing_scope_roots(&mut self, state: ClosingScopeState, roots: &mut Vec<FlatVal>) {
        self.drain_closing_scope_roots(state, roots);
    }

    fn stop_fiber_group_for_close(
        &mut self,
        group_id: usize,
        owner: usize,
    ) -> Result<Option<usize>, Error> {
        Self::stop_fiber_group_for_close(self, group_id, owner)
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
        layer_id: FlatId,
        entry_owner: usize,
    ) -> Option<usize> {
        Self::release_memo_observer(self, memo_id, layer_id, entry_owner)
    }

    fn push_finalizer_roots_to_scratch(&mut self, fin: Finalizer) {
        Self::finalizer_roots(fin, &mut self.scratch);
    }

    fn raise_owner_closed_defect(&mut self, defect: DefectSpec) -> Result<(), Error> {
        self.raise_defect(defect)
    }

    fn start_finalizer_await(
        &mut self,
        task: FlatVal,
        services: Vec<FlatVal>,
        next_state: Option<Box<ClosingScopeState>>,
        dst: Option<usize>,
        saved_mask: Option<usize>,
    ) -> Result<(), Error> {
        let next = Self::finalizer_end(services, next_state, dst, saved_mask);
        self.await_task_reg(task, next)
    }

    fn start_finalizer_apply(
        &mut self,
        func: FlatVal,
        arg: FlatVal,
        services: Vec<FlatVal>,
        next_state: Option<Box<ClosingScopeState>>,
        dst: Option<usize>,
        saved_mask: Option<usize>,
    ) -> Result<(), Error> {
        let next = Self::finalizer_end(services, next_state, dst, saved_mask);
        self.apply_reg(func, arg, next, false)
    }

    fn take_failure_cause(&mut self) -> Option<FlatCause> {
        self.attn.take_failure()
    }

    fn set_failure_cause(&mut self, cause: FlatCause, elected: bool) {
        self.attn.set_failure(cause);
        self.failure_elected = elected;
    }

    fn pending_interrupt_by(&self) -> Option<u64> {
        self.attn.interrupt_requested()
    }

    fn make_interrupt_cause(&mut self, by: u64) -> Result<FlatCause, Error> {
        self.interrupt_cause(by)
    }

    fn check_active_interrupt_for_scope(&mut self) -> Result<bool, Error> {
        self.check_active_interrupt()
    }

    fn drop_scope_val(&mut self, val: FlatVal) -> Result<(), Error> {
        self.drop_reg(val)
    }

    fn deliver_scope_normal_val(
        &mut self,
        binding: Option<usize>,
        val: FlatVal,
    ) -> Result<(), Error> {
        if let Some(dst) = binding {
            self.store_reg(dst, val)
        } else {
            self.attn.set_top(val);
            Ok(())
        }
    }

    fn escalate_discard(
        &mut self,
        discard: Discard,
        fin_cause: FlatCause,
        elect_on_fail: bool,
    ) -> Result<(), Error> {
        self.escalate_paused_discard(discard, fin_cause, elect_on_fail)
    }

    fn set_active_discard(&mut self, discard: Discard) {
        self.attn.set_discard(discard);
    }
}

impl Machine<'_, '_> {
    fn finalizer_end(
        services: Vec<FlatVal>,
        next_state: Option<Box<ClosingScopeState>>,
        dst: Option<usize>,
        saved_mask: Option<usize>,
    ) -> End {
        let inner = if let Some(state) = next_state {
            End::ClosingScope { state }
        } else {
            End::cold(ColdEnd::RestoreMask {
                saved_mask: saved_mask.expect("registered finalizer saved mask"),
                check_on_exit: true,
                next: Box::new(End::Store(dst.expect("registered finalizer dst"))),
            })
        };
        if services.is_empty() {
            inner
        } else {
            End::cold(ColdEnd::WithServices {
                services,
                next: Box::new(inner),
            })
        }
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "FlatHeap identities fit target pointer width"
    )]
    pub(super) fn owner_evidence(&self, index: usize) -> OwnerEvidence {
        OwnerEvidence {
            heap: self.heap.identity() as usize,
            execution: self.execution,
            index,
        }
    }

    #[cfg_attr(
        target_pointer_width = "64",
        expect(
            clippy::trivially_copy_pass_by_ref,
            reason = "shared with FiberHost::f_owner_index(&Self::Val) signature"
        )
    )]
    pub(super) fn owner_index(&self, value: &FlatVal) -> Result<usize, Error> {
        let (execution, index) = self.heap.verify_owner(*value)?;
        if execution != self.execution || index >= self.owners.len() {
            return Err(Error::ForeignOwner);
        }
        Ok(index)
    }

    pub(super) fn finalizer_roots(finalizer: Finalizer, roots: &mut Vec<FlatVal>) {
        kernel_finalizer_roots(finalizer, roots);
    }

    pub(super) fn owner_needs_async_close(&self, owner: usize) -> bool {
        owner_needs_async_close(&self.owners, owner, self.has_extra_owner_work(owner))
    }

    pub(super) fn close_owner(&mut self, owner: usize) -> Result<(), Error> {
        close_owner_sync(self.heap, &mut self.owners, owner)
    }

    pub(super) fn begin_close_scope(
        &mut self,
        owner: usize,
        previous: usize,
        outcome: ScopeOutcome,
        exit_override: Option<FlatCause>,
    ) -> Result<(), Error> {
        self.begin_close_scope_with_override(owner, previous, outcome, exit_override, false)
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
        exit_override: Option<FlatCause>,
        elect_on_fail: bool,
    ) -> Result<(), Error> {
        begin_close_scope_with_override(
            self,
            owner,
            previous,
            outcome,
            exit_override,
            elect_on_fail,
        )
    }

    pub(super) fn resume_owner_close(&mut self, owner: usize) -> Result<(), Error> {
        resume_owner_close(self, owner)
    }

    pub(super) fn step_close_scope(&mut self, state: Box<ClosingScopeState>) -> Result<(), Error> {
        step_close_scope(self, state)
    }

    pub(super) fn finalizer_failed(&mut self, state: Box<ClosingScopeState>) -> Result<(), Error> {
        finalizer_failed(self, state)
    }

    pub(super) fn complete_scope_outcome(
        &mut self,
        outcome: ScopeOutcome,
        finalizer_failure: Option<FlatCause>,
        elect_on_fail: bool,
    ) -> Result<(), Error> {
        complete_scope_outcome(self, outcome, finalizer_failure, elect_on_fail)
    }

    pub(super) fn exec_scope_run(&mut self, dst: usize, body_slot: usize) -> Result<(), Error> {
        let body = self.take_reg(body_slot)?;
        let previous = self.current_owner;
        let owner = self.owners.len();
        self.owners.push(OwnerState::default());
        self.current_owner = owner;
        let ev = self.owner_evidence(owner);
        self.current_evidence = Some(ev);
        let handle = self.heap.pack_owner(self.execution, owner);
        self.apply_reg(
            body,
            handle,
            End::cold(ColdEnd::CloseScope {
                owner,
                previous,
                dst: Some(dst),
            }),
            false,
        )
    }

    pub(super) fn exec_scope_current(&mut self, dst: usize, unit_slot: usize) -> Result<(), Error> {
        let unit = self.take_reg(unit_slot)?;
        self.drop_reg(unit)?;
        let handle = self.heap.pack_owner(self.execution, self.current_owner);
        self.store_raw(dst, handle);
        Ok(())
    }

    pub(super) fn exec_scope_add_finalizer(
        &mut self,
        dst: usize,
        task_slot: usize,
    ) -> Result<(), Error> {
        let task = self.take_reg(task_slot)?;
        let services = self.snapshot_active_services()?;
        register_scope_finalizer(self, dst, Finalizer::Task { task, services })
    }

    pub(super) fn exec_scope_add_finalizer_exit(
        &mut self,
        dst: usize,
        func_slot: usize,
    ) -> Result<(), Error> {
        let func = self.take_reg(func_slot)?;
        let services = self.snapshot_active_services()?;
        register_scope_finalizer(self, dst, Finalizer::WithCause { func, services })
    }

    pub(super) fn exec_scope_add_close(
        &mut self,
        dst: usize,
        func_slot: usize,
    ) -> Result<(), Error> {
        let func = self.take_reg(func_slot)?;
        let services = self.snapshot_active_services()?;
        register_scope_finalizer(self, dst, Finalizer::WithExit { func, services })
    }
}
