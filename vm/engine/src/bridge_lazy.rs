//! Engine adapters for `flick-vm-kernel` lazy cells and root cell/lazy teardown.

use std::collections::BTreeMap;

use flick_vm_core::Error;
use flick_vm_core::flat::{FlatCause, FlatHeap, FlatId, FlatVal};
use flick_vm_kernel::lazy::{self as kernel_lazy, LazyHost};

use super::machine::{ColdEnd, End, FiberRecord, Machine, ParkReason};

impl LazyHost for Machine<'_, '_> {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;
    type Heap = FlatHeap;
    type Binding = usize;

    fn z_execution(&self) -> usize {
        self.execution
    }

    fn z_active_fiber(&self) -> usize {
        self.active_fiber
    }

    fn z_heap(&self) -> &FlatHeap {
        self.heap
    }

    fn z_heap_mut(&mut self) -> &mut FlatHeap {
        self.heap
    }

    fn z_lazies_mut(&mut self) -> &mut Vec<FlatVal> {
        &mut self.lazies
    }

    fn z_lazy_waiters_mut(&mut self) -> &mut BTreeMap<FlatId, Vec<(usize, usize)>> {
        &mut self.lazy_waiters
    }

    fn z_fiber_table_mut(&mut self) -> &mut BTreeMap<usize, FiberRecord> {
        &mut self.fiber_table
    }

    fn z_run_queue_push_back(&mut self, fib: usize) {
        self.run_queue.push_back(fib);
    }

    fn z_take_pending(&mut self) -> FlatVal {
        self.pending.take().expect("lazy result")
    }

    fn z_materialize_val(&mut self, val: FlatVal) -> FlatVal {
        val
    }

    fn z_failure_ref(&self) -> Option<&FlatCause> {
        self.attn.failure()
    }

    fn z_replace_failure_elected(&mut self, cause: FlatCause) -> Option<FlatCause> {
        let prev = self.attn.replace_failure(cause);
        self.failure_elected = true;
        prev
    }

    fn z_has_local_reset_frame(&self) -> bool {
        self.frames
            .iter()
            .any(|frame| self.end_can_reset_local(&frame.end))
    }

    fn z_park_lazy(&mut self, reason: ParkReason) -> Result<(), Error> {
        self.park_current(reason)
    }

    fn z_store_value(&mut self, dst: usize, val: FlatVal) -> Result<(), Error> {
        self.store_value(dst, val)
    }

    fn z_await_lazy_start(
        &mut self,
        task: FlatVal,
        lazy_id: FlatId,
        lazy_exec: usize,
        dst: usize,
    ) -> Result<(), Error> {
        self.await_task_reg(
            task,
            End::cold(ColdEnd::LazyComplete {
                lazy_id,
                lazy_exec,
                dst,
            }),
        )
    }

    fn z_await_lazy_handoff(
        &mut self,
        wfib: usize,
        task: FlatVal,
        lazy_id: FlatId,
        lazy_exec: usize,
        dst: usize,
    ) -> Result<(), Error> {
        let caller = self.active_fiber;
        self.switch_to_fiber(wfib);
        let res = self.await_task_reg(
            task,
            End::cold(ColdEnd::LazyComplete {
                lazy_id,
                lazy_exec,
                dst,
            }),
        );
        self.switch_to_fiber(caller);
        res
    }

    fn z_wake_fiber_with_value(
        &mut self,
        fib: usize,
        dst: usize,
        val: FlatVal,
    ) -> Result<(), Error> {
        self.wake_fiber_with_value(fib, dst, val)
    }

    fn z_wake_fiber_with_failure(&mut self, fib: usize, cause: FlatCause) -> Result<(), Error> {
        self.wake_fiber_with_failure(fib, cause)
    }

    fn z_record_detached_cell(heap: &mut FlatHeap) {
        heap.record_cell_detached_on_teardown();
    }
}

impl Machine<'_, '_> {
    pub(super) fn exec_lazy_make(
        &mut self,
        dst: usize,
        task_slot: usize,
        local: bool,
    ) -> Result<(), Error> {
        let task = self.take_value(task_slot)?;
        kernel_lazy::make_lazy(self, dst, task, local)
    }

    fn end_can_reset_local(&self, end: &End) -> bool {
        match end {
            End::Handle { activation, .. } => self
                .activations
                .get(activation)
                .is_none_or(|act| act.errors.is_some() || !act.operations.is_empty()),
            End::CaptureExit { .. }
            | End::ClosingScope { .. }
            | End::LayerRun { .. }
            | End::Discontinue { .. }
            | End::Invocation(_) => true,
            End::CachedComplete { next, .. } => self.end_can_reset_local(next),
            End::Cold(cold) => match cold.as_ref() {
                ColdEnd::Try { .. }
                | ColdEnd::CatchDefect { .. }
                | ColdEnd::CatchCause { .. }
                | ColdEnd::EnsuringFinish { .. }
                | ColdEnd::OnExitDecide { .. }
                | ColdEnd::BracketRelease { .. }
                | ColdEnd::CloseScope { .. }
                | ColdEnd::LayerBuildFinish { .. }
                | ColdEnd::DiscardCleanupDone { .. }
                | ColdEnd::OnExitDiscardRunFin { .. }
                | ColdEnd::BracketFinish { .. }
                | ColdEnd::EnsuringDone { .. }
                | ColdEnd::OnExitRunFin { .. }
                | ColdEnd::OnExitFinish { .. } => true,
                #[cfg(not(target_arch = "wasm32"))]
                ColdEnd::NativeCallback { .. } => true,
                ColdEnd::RestoreMask { next, .. } | ColdEnd::WithServices { next, .. } => {
                    self.end_can_reset_local(next)
                }
                ColdEnd::Modify { .. }
                | ColdEnd::Loop(_)
                | ColdEnd::GenerateStrict { .. }
                | ColdEnd::LazyComplete { .. }
                | ColdEnd::AcquireRegister { .. }
                | ColdEnd::BracketUse { .. }
                | ColdEnd::RestoreOwnerEvidence { .. }
                | ColdEnd::RestoreFiberRef { .. }
                | ColdEnd::RestoreEnvRefs { .. }
                | ColdEnd::RestoreRandom { .. }
                | ColdEnd::ProvideContext { .. }
                | ColdEnd::RecoveryBody { .. } => false,
            },
            End::Top
            | End::Store(_)
            | End::StoreMulti { .. }
            | End::Global { .. }
            | End::CliStep { .. }
            | End::ListSort { .. }
            | End::ListCb { .. }
            | End::FunctionBoundary { .. }
            | End::GeneratorStep { .. }
            | End::RestoreOwner { .. }
            | End::OrDie { .. }
            | End::TimedFinish { .. }
            | End::RecoverySelection { .. }
            | End::RecoveryHelper { .. }
            | End::DiscardFinalizer => false,
        }
    }

    pub(super) fn exec_lazy_force(&mut self, dst: usize, lazy_slot: usize) -> Result<(), Error> {
        self.stage_slots(&[lazy_slot])?;
        let lazy = self.scratch.pop().expect("lazy");
        let res = kernel_lazy::force_lazy(self, dst, &lazy);
        self.heap.drop_val(lazy)?;
        res
    }

    pub(super) fn complete_lazy_ok(&mut self, lazy_id: FlatId, dst: usize) -> Result<(), Error> {
        kernel_lazy::complete_lazy_ok(self, lazy_id, dst)
    }

    pub(super) fn unwind_lazy(&mut self, lazy_id: FlatId, lazy_exec: usize) -> Result<(), Error> {
        kernel_lazy::unwind_lazy(self, lazy_id, lazy_exec)
    }

    pub(super) fn reset_lazy_or_handoff(
        &mut self,
        lazy_id: FlatId,
        lazy_exec: usize,
    ) -> Result<(), Error> {
        kernel_lazy::reset_lazy_or_handoff(self, lazy_id, lazy_exec)
    }

    pub(super) fn detach_root_cells_and_lazies(
        &mut self,
        detached: &mut Vec<FlatVal>,
        failure: &mut Option<Error>,
    ) {
        kernel_lazy::detach_root_cells_and_lazies::<Self>(
            self.heap,
            &mut self.cells,
            &mut self.lazies,
            detached,
            failure,
        );
    }
}
