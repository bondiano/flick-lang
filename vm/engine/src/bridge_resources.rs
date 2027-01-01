//! Engine adapters for `flick-vm-kernel` resource brackets, interruptible/mask
//! wrappers, exit capture, defect catching, and scope/resource `End` delivery.

use flick_vm_core::flat::{FlatCause, FlatHeap, FlatId, FlatVal, TAG_LIST, TAG_NONE};
use flick_vm_core::{DefectSpec, Error};
use flick_vm_kernel::resources::{self as kernel_resources, ResourceHost};
use flick_vm_kernel::value::KernelValue;

use super::machine::{
    BracketOutcome, ColdEnd, End, Finalizer, GeneratorRun, Machine, ScopeOutcome,
};

impl ResourceHost for Machine<'_, '_> {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;
    type Heap = FlatHeap;
    type Binding = usize;

    fn rs_heap(&self) -> &FlatHeap {
        self.heap
    }

    fn rs_heap_mut(&mut self) -> &mut FlatHeap {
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

    fn rs_snapshot_active_services(&mut self) -> Result<Vec<FlatVal>, Error> {
        self.snapshot_active_services()
    }

    fn rs_mask_depth(&self) -> usize {
        self.mask_depth
    }

    fn rs_set_mask_depth(&mut self, depth: usize) {
        self.mask_depth = depth;
    }

    fn rs_take_pending(&mut self) -> FlatVal {
        self.pending.take().expect("resource pending value")
    }

    fn rs_materialize_val(&mut self, val: FlatVal) -> FlatVal {
        val
    }

    fn rs_drop_val(&mut self, val: FlatVal) -> Result<(), Error> {
        self.drop_reg(val)
    }

    fn rs_store_value(&mut self, dst: usize, val: FlatVal) -> Result<(), Error> {
        self.store_value(dst, val)
    }

    fn rs_failure_ref(&self) -> Option<&FlatCause> {
        self.attn.failure()
    }

    fn rs_take_opt_failure(&mut self) -> Option<FlatCause> {
        self.attn.take_failure()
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
        acquire: FlatVal,
        saved_mask: usize,
        owner: usize,
        release: FlatVal,
        dst: usize,
    ) -> Result<(), Error> {
        self.await_task_reg(
            acquire,
            End::cold(ColdEnd::RestoreMask {
                saved_mask,
                check_on_exit: false,
                next: Box::new(End::cold(ColdEnd::AcquireRegister {
                    owner,
                    release,
                    dst,
                })),
            }),
        )
    }

    fn rs_await_bracket_use(
        &mut self,
        acquire: FlatVal,
        saved_mask: usize,
        use_fn: FlatVal,
        release_fn: FlatVal,
        dst: usize,
    ) -> Result<(), Error> {
        self.await_task_reg(
            acquire,
            End::cold(ColdEnd::RestoreMask {
                saved_mask,
                check_on_exit: false,
                next: Box::new(End::cold(ColdEnd::BracketUse {
                    use_fn,
                    release_fn,
                    dst,
                })),
            }),
        )
    }

    fn rs_await_uninterruptible(
        &mut self,
        task: FlatVal,
        saved_mask: usize,
        dst: usize,
    ) -> Result<(), Error> {
        self.await_task_reg(
            task,
            End::cold(ColdEnd::RestoreMask {
                saved_mask,
                check_on_exit: true,
                next: Box::new(End::Store(dst)),
            }),
        )
    }

    fn rs_apply_bracket_release(
        &mut self,
        use_fn: FlatVal,
        resource: FlatVal,
        saved_resource: FlatVal,
        release_fn: FlatVal,
        dst: usize,
    ) -> Result<(), Error> {
        self.apply_reg(
            use_fn,
            resource,
            End::cold(ColdEnd::BracketRelease {
                resource: saved_resource,
                release_fn,
                dst,
            }),
            false,
        )
    }

    fn rs_apply_bracket_finish(
        &mut self,
        release_fn: FlatVal,
        resource: FlatVal,
        outcome: BracketOutcome,
        saved_mask: usize,
        dst: usize,
    ) -> Result<(), Error> {
        self.apply_reg(
            release_fn,
            resource,
            End::cold(ColdEnd::BracketFinish {
                outcome,
                saved_mask,
                dst,
            }),
            false,
        )
    }

    fn rs_apply_catch_defect_handler(
        &mut self,
        handler: FlatVal,
        msg: FlatVal,
        dst: usize,
    ) -> Result<(), Error> {
        self.apply_reg(handler, msg, End::Store(dst), false)
    }
}

impl Machine<'_, '_> {
    pub(super) fn exec_acquire_release(
        &mut self,
        dst: usize,
        acquire_slot: usize,
        release_slot: usize,
    ) -> Result<(), Error> {
        let acquire = self.take_reg(acquire_slot)?;
        let release = self.take_reg(release_slot)?;
        kernel_resources::start_acquire_release(self, acquire, release, dst)
    }

    pub(super) fn exec_bracket(
        &mut self,
        dst: usize,
        acquire_slot: usize,
        use_slot: usize,
        release_slot: usize,
    ) -> Result<(), Error> {
        let acquire = self.take_reg(acquire_slot)?;
        let use_fn = self.take_reg(use_slot)?;
        let release_fn = self.take_reg(release_slot)?;
        kernel_resources::start_bracket(self, acquire, use_fn, release_fn, dst)
    }

    pub(super) fn exec_uninterruptible(
        &mut self,
        dst: usize,
        task_slot: usize,
    ) -> Result<(), Error> {
        let task = self.take_reg(task_slot)?;
        kernel_resources::start_uninterruptible(self, task, dst)
    }

    pub(super) fn exec_effect_exit(&mut self, dst: usize, task_slot: usize) -> Result<(), Error> {
        let task = self.take_reg(task_slot)?;
        self.await_task_reg(task, End::CaptureExit { dst })
    }

    pub(super) fn exec_effect_catch_defect(
        &mut self,
        dst: usize,
        handler_slot: usize,
        task_slot: usize,
    ) -> Result<(), Error> {
        let handler = self.take_reg(handler_slot)?;
        let task = self.take_reg(task_slot)?;
        self.pending_handler = Some(handler);
        self.await_task_reg(task, End::Store(dst))?;
        if let Some(h) = self.pending_handler.take() {
            if let Some(frame) = self.frames.last_mut()
                && matches!(frame.end, End::Store(d) if d == dst)
            {
                frame.end = End::cold(ColdEnd::CatchDefect { handler: h, dst });
            } else {
                self.drop_reg(h)?;
            }
        }
        Ok(())
    }

    pub(super) fn deliver_scope_end(&mut self, end: End) -> Result<(), Error> {
        match end {
            End::ClosingScope { state } => {
                let unit = self.pending.take().expect("finalizer return");
                self.drop_reg(unit)?;
                self.step_close_scope(state)
            }
            End::RestoreOwner { previous, dst } => {
                self.current_owner = previous;
                let value = self.pending.take().expect("selected-owner result");
                self.store_reg(dst, value)
            }
            End::GeneratorStep { gen_id, dst } => {
                let ignored = self.pending.take().expect("lazy generator return");
                self.drop_reg(ignored)?;
                if let Some(slot) = self.generators.get_mut(&gen_id) {
                    slot.run = GeneratorRun::Done;
                }
                let none = self.heap.construct_tagged(TAG_NONE, 0, &[]);
                self.store_value(dst, none)
            }
            End::CaptureExit { dst } => kernel_resources::deliver_capture_exit(self, dst),
            End::LayerRun { provider, dst } => {
                let value = self.pending.take().expect("layer result");
                self.leave_provider_outcome(
                    provider,
                    ScopeOutcome::Normal {
                        binding: Some(dst),
                        value,
                    },
                )
            }
            End::DiscardFinalizer => {
                let ignored = self.pending.take().expect("discarded result");
                self.drop_reg(ignored)
            }
            End::Cold(cold) => self.deliver_scope_cold(*cold),
            other => self.deliver_async_end(other),
        }
    }

    fn deliver_scope_cold(&mut self, cold: ColdEnd) -> Result<(), Error> {
        match cold {
            ColdEnd::CloseScope {
                owner,
                previous,
                dst,
            } => {
                let value = self.pending.take().expect("scope result");
                self.begin_close_scope(
                    owner,
                    previous,
                    ScopeOutcome::Normal {
                        binding: dst,
                        value,
                    },
                    None,
                )
            }
            ColdEnd::Modify {
                cell_id,
                cell_val,
                dst,
            } => self.complete_modify(cell_id, cell_val, dst),
            ColdEnd::GenerateStrict { items, dst, .. } => {
                let ignored = self.pending.take().expect("strict generator return");
                self.drop_reg(ignored)?;
                let list = self.heap.construct_tagged(TAG_LIST, items.len(), &items);
                self.store_value(dst, list)
            }
            ColdEnd::LazyComplete { lazy_id, dst, .. } => self.complete_lazy_ok(lazy_id, dst),
            ColdEnd::CatchDefect { handler, dst } => {
                self.pending_handler = Some(handler);
                let h = self.pending_handler.take().expect("unused defect handler");
                self.drop_reg(h)?;
                let val = self.pending.take().expect("catch_defect ok");
                self.store_reg(dst, val)
            }
            ColdEnd::AcquireRegister {
                owner,
                release,
                dst,
            } => kernel_resources::deliver_acquire_register(self, owner, release, dst),
            ColdEnd::BracketUse {
                use_fn,
                release_fn,
                dst,
            } => kernel_resources::deliver_bracket_use(self, use_fn, release_fn, dst),
            ColdEnd::BracketRelease {
                resource,
                release_fn,
                dst,
            } => kernel_resources::deliver_bracket_release(self, resource, release_fn, dst),
            ColdEnd::BracketFinish {
                outcome,
                saved_mask,
                dst,
            } => {
                let ignored = self.pending.take().expect("bracket release result");
                self.drop_reg(ignored)?;
                self.finish_masked_cleanup_ok(outcome, saved_mask, dst)
            }
            other => self.deliver_async_end(End::cold(other)),
        }
    }

    pub(super) fn unwind_scope_end(&mut self, end: End) -> Result<(), Error> {
        match end {
            End::ClosingScope { state } => self.finalizer_failed(state),
            End::RestoreOwner { previous, .. } => {
                self.current_owner = previous;
                Ok(())
            }
            End::GeneratorStep { gen_id, .. } => {
                if let Some(slot) = self.generators.get_mut(&gen_id) {
                    slot.run = GeneratorRun::Done;
                }
                Ok(())
            }
            End::CaptureExit { dst } => kernel_resources::unwind_capture_exit(self, dst),
            End::LayerRun { provider, .. } => {
                let cause = self.attn.take_failure().expect("provider failure cause");
                self.leave_provider_outcome(provider, ScopeOutcome::Failure(cause))
            }
            End::Cold(cold) => self.unwind_scope_cold(*cold),
            other => self.unwind_async_end(other),
        }
    }

    fn unwind_scope_cold(&mut self, cold: ColdEnd) -> Result<(), Error> {
        match cold {
            ColdEnd::CloseScope {
                owner, previous, ..
            } => {
                let cause = self.attn.take_failure().expect("scope failure cause");
                self.begin_close_scope(owner, previous, ScopeOutcome::Failure(cause), None)
            }
            ColdEnd::Modify { cell_val, .. } => self.heap.drop_val(cell_val),
            ColdEnd::GenerateStrict { items, .. } => self.heap.drop_values(items),
            ColdEnd::LazyComplete {
                lazy_id, lazy_exec, ..
            } => self.unwind_lazy(lazy_id, lazy_exec),
            ColdEnd::CatchDefect { handler, dst } => {
                self.pending_handler = Some(handler);
                let handler = self.pending_handler.take().expect("defect handler");
                kernel_resources::unwind_catch_defect(self, handler, dst)
            }
            ColdEnd::AcquireRegister { release, .. } => self.drop_reg(release),
            ColdEnd::BracketUse {
                use_fn, release_fn, ..
            } => {
                let mut roots = Vec::new();
                KernelValue::push_roots(use_fn, &mut roots);
                KernelValue::push_roots(release_fn, &mut roots);
                self.heap.drop_values(roots)
            }
            ColdEnd::BracketRelease {
                resource,
                release_fn,
                dst,
            } => kernel_resources::unwind_bracket_release(self, resource, release_fn, dst),
            ColdEnd::BracketFinish {
                outcome,
                saved_mask,
                ..
            } => self.finish_masked_cleanup_err(outcome, saved_mask),
            other => self.unwind_async_end(End::cold(other)),
        }
    }
}
