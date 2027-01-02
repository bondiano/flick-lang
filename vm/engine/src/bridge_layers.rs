//! Engine adapters for `flick-vm-kernel` layers, providers, memo maps, and
//! `Context.*` operations.

use std::mem;

use flick_core::ir::memory::LayerIntrinsic;
use flick_vm_core::flat::{FlatCause, FlatHeap, FlatId, FlatVal};
use flick_vm_core::{DefectSpec, Error};
use flick_vm_kernel::layer_build as kernel_layer_build;
use flick_vm_kernel::layer_context as kernel_layer_context;
use flick_vm_kernel::layer_merge as kernel_layer_merge;
use flick_vm_kernel::layers::{
    self as kernel_layers, LayerBuildFinishArgs, LayerHost, ParkedLayerBuildSpec, ServiceLookupCtx,
};

use super::machine::{
    ColdEnd, CoordState, Discard, End, FiberContext, FiberRecord, Invocation, InvocationEnd,
    LayerBuildTarget, Machine, MemoMapState, OwnerEvidence, OwnerState, ParkReason, PendingProvide,
    Provider, ScopeOutcome,
};

impl LayerHost for Machine<'_, '_> {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;
    type Heap = FlatHeap;
    type Binding = usize;
    type Discard = Discard;

    fn l_execution(&self) -> usize {
        self.execution
    }

    fn l_heap(&self) -> &FlatHeap {
        self.heap
    }

    fn l_heap_mut(&mut self) -> &mut FlatHeap {
        self.heap
    }

    fn l_heap_and_fuel_mut(&mut self) -> (&mut FlatHeap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn l_scratch_mut(&mut self) -> &mut Vec<FlatVal> {
        &mut self.scratch
    }

    fn l_service_lookup_ctx(&mut self) -> ServiceLookupCtx<'_, FlatHeap> {
        ServiceLookupCtx {
            heap: self.heap,
            inherited: (self.inherited_services)
                .get(self.inherited_from.services..)
                .unwrap_or_default(),
            providers: &self.providers,
            root: self.root,
            fuel: &mut self.fuel,
        }
    }

    fn l_owners_mut(&mut self) -> &mut Vec<OwnerState> {
        &mut self.owners
    }

    fn l_owner_needs_async_close(&self, owner: usize) -> bool {
        self.owner_needs_async_close(owner)
    }

    fn l_close_extra_owner(&mut self, _owner: usize) -> Result<(), Error> {
        Ok(())
    }

    fn l_close_owner_sync(&mut self, owner: usize) -> Result<(), Error> {
        self.close_owner(owner)
    }

    fn l_current_owner(&self) -> usize {
        self.current_owner
    }

    fn l_set_current_owner(&mut self, owner: usize) {
        self.current_owner = owner;
    }

    fn l_current_evidence(&self) -> Option<OwnerEvidence> {
        self.current_evidence
    }

    fn l_set_current_evidence(&mut self, ev: Option<OwnerEvidence>) {
        self.current_evidence = ev;
    }

    fn l_active_fiber(&self) -> usize {
        self.active_fiber
    }

    fn l_seeded_random(&self) -> Option<usize> {
        self.seeded_random
    }

    fn l_alloc_fiber_id(&mut self) -> usize {
        self.alloc_fiber_id()
    }

    fn l_fiber_table_mut(&mut self) -> &mut flick_vm_core::IdMap<FiberRecord> {
        &mut self.fiber_table
    }

    fn l_run_queue_push_back(&mut self, fiber: usize) {
        self.run_queue.push_back(fiber);
    }

    fn l_insert_parked_layer_build(&mut self, spec: ParkedLayerBuildSpec<FlatVal>) {
        let mut ctx = FiberContext::empty(spec.owner, spec.ev);
        ctx.inherited_services = spec.services;
        ctx.fiber_refs = spec.refs;
        ctx.seeded_random = self.seeded_random;
        ctx.pending_layer_build = Some((spec.layer, spec.memo_id, spec.owner));
        self.parked_fibers.insert(spec.fiber, ctx);
    }

    fn l_fiber_refs(&self) -> &flick_vm_core::StringMap<FlatVal> {
        &self.fiber_refs
    }

    fn l_fiber_refs_mut(&mut self) -> &mut flick_vm_core::StringMap<FlatVal> {
        &mut self.fiber_refs
    }

    fn l_providers_mut(&mut self) -> &mut flick_vm_core::IdMap<Provider> {
        &mut self.providers
    }

    fn l_alloc_provider_id(&mut self) -> Result<usize, Error> {
        self.handler_identity()
    }

    fn l_root(&self) -> Option<usize> {
        self.root
    }

    fn l_set_root(&mut self, root: Option<usize>) {
        self.root = root;
    }

    fn l_memo_maps(&self) -> &flick_vm_core::IdMap<MemoMapState> {
        &self.memo_maps
    }

    fn l_memo_maps_mut(&mut self) -> &mut flick_vm_core::IdMap<MemoMapState> {
        &mut self.memo_maps
    }

    fn l_next_memo_mut(&mut self) -> &mut usize {
        &mut self.next_memo
    }

    fn l_pending_provides_mut(&mut self) -> &mut flick_vm_core::IdMap<PendingProvide> {
        &mut self.pending_provides
    }

    fn l_next_provide_mut(&mut self) -> &mut usize {
        &mut self.next_provide
    }

    fn l_coords_mut(&mut self) -> &mut flick_vm_core::IdMap<CoordState> {
        &mut self.coords
    }

    fn l_alloc_coord_id(&mut self) -> usize {
        self.alloc_coord_id()
    }

    fn l_store_value(&mut self, binding: usize, val: FlatVal) -> Result<(), Error> {
        self.store_value(binding, val)
    }

    fn l_store_unit(&mut self, binding: usize) -> Result<(), Error> {
        self.store_reg(binding, FlatVal::UNIT)
    }

    fn l_set_top_value(&mut self, val: FlatVal) {
        self.attn.set_top(val);
    }

    fn l_take_pending_value(&mut self) -> Result<FlatVal, Error> {
        Ok(self.pending.take().expect("built context"))
    }

    fn l_take_failure(&mut self) -> FlatCause {
        self.attn.take_failure().expect("layer build failure")
    }

    fn l_set_failure_elected(&mut self, cause: FlatCause) {
        self.attn.set_failure(cause);
        self.failure_elected = true;
    }

    fn l_take_discard(&mut self) -> Discard {
        self.attn.take_discard().expect("active transfer")
    }

    fn l_raise_defect(&mut self, defect: DefectSpec) -> Result<(), Error> {
        self.raise_defect(defect)
    }

    fn l_interrupt_cause(&mut self, by: u64) -> Result<FlatCause, Error> {
        self.interrupt_cause(by)
    }

    fn l_runtime_fibers_started(&self) -> u64 {
        self.runtime_fibers_started
    }

    fn l_bump_handler_epoch(&mut self) {
        Self::bump_handler_epoch(self);
    }

    fn l_lookup_frame_service(&mut self, effect: &str) -> Result<Option<FlatVal>, Error> {
        for frame in self.frames.iter().rev() {
            if let Some(rep) = Self::find_end_service(
                self.heap,
                &frame.end,
                &self.providers,
                effect,
                &mut self.fuel,
            )? {
                return Ok(Some(rep));
            }
        }
        Ok(None)
    }

    fn l_snapshot_services_for_merge(&mut self) -> Result<Vec<FlatVal>, Error> {
        self.snapshot_active_services()
    }

    fn l_snapshot_refs_for_merge(&mut self) -> Result<flick_vm_core::StringMap<FlatVal>, Error> {
        self.snapshot_fiber_refs()
    }

    fn l_park_current(&mut self, reason: ParkReason) -> Result<(), Error> {
        self.park_current(reason)
    }

    fn l_wake_fiber_build_value(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget,
        val: FlatVal,
    ) -> Result<(), Error> {
        self.wake_fiber_build_value(fiber, target, val)
    }

    fn l_wake_fiber_build_failure(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget,
        cause: FlatCause,
    ) -> Result<(), Error> {
        self.wake_fiber_build_failure(fiber, target, cause)
    }

    fn l_apply_layer_run(
        &mut self,
        body_thunk: FlatVal,
        provider: usize,
        dst: usize,
    ) -> Result<(), Error> {
        self.apply_reg(
            body_thunk,
            FlatVal::UNIT,
            End::LayerRun { provider, dst },
            false,
        )
    }

    fn l_await_provide_context(
        &mut self,
        task: FlatVal,
        context: FlatVal,
        dst: usize,
    ) -> Result<(), Error> {
        self.bump_handler_epoch();
        self.await_task_reg(task, End::cold(ColdEnd::ProvideContext { context, dst }))
    }

    fn l_await_restore_fiber_ref(
        &mut self,
        task: FlatVal,
        key: String,
        previous: Option<FlatVal>,
        dst: usize,
    ) -> Result<(), Error> {
        self.await_task_reg(
            task,
            End::cold(ColdEnd::RestoreFiberRef { key, previous, dst }),
        )
    }

    fn l_apply_bind(&mut self, callee: FlatVal, arg: FlatVal, dst: usize) -> Result<(), Error> {
        self.apply_reg(callee, arg, End::Store(dst), false)
    }

    fn l_apply_layer_build_finish(
        &mut self,
        build_fn: FlatVal,
        memo_arg: FlatVal,
        finish: LayerBuildFinishArgs<usize, FlatVal, FlatId>,
    ) -> Result<(), Error> {
        self.apply_reg(
            build_fn,
            memo_arg,
            End::cold(ColdEnd::LayerBuildFinish {
                inner_owner: finish.inner_owner,
                parent_scope: finish.parent_scope,
                prev_owner: finish.prev_owner,
                prev_ev: finish.prev_ev,
                prev_memo: finish.prev_memo,
                memo_entry: finish.memo_entry,
                or_die: finish.or_die,
                target: finish.target,
            }),
            false,
        )
    }

    fn l_queue_service_invocation(&mut self, function: FlatVal, dst: usize) -> Result<(), Error> {
        self.queue_service_invocation(function, dst)
    }

    fn l_begin_close_scope_elect(
        &mut self,
        owner: usize,
        previous: usize,
        outcome: ScopeOutcome,
        elect: bool,
    ) -> Result<(), Error> {
        self.begin_close_scope_elect(owner, previous, outcome, elect)
    }

    fn l_complete_scope_outcome(&mut self, outcome: ScopeOutcome) -> Result<(), Error> {
        self.complete_scope_outcome(outcome, None, false)
    }

    fn l_manual_scope_intrinsic(&mut self, op: LayerIntrinsic, dst: usize) -> Result<(), Error> {
        self.manual_scope_intrinsic(op, dst)
    }

    fn l_handle_foreign_build(
        &mut self,
        layer: FlatVal,
        _execution: usize,
        _host_id: u64,
        _scope_owner: usize,
        _or_die: bool,
        _target: LayerBuildTarget,
    ) -> Result<(), Error> {
        self.heap.drop_val(layer)?;
        Err(Error::ExpectedLayer)
    }

    fn l_handle_foreign_lookup_service(
        &mut self,
        _key: String,
        _dst: usize,
    ) -> Result<bool, Error> {
        Ok(false)
    }

    fn l_handle_foreign_service_op(
        &mut self,
        _impl_rep: FlatVal,
        _dst: usize,
        _op: &str,
    ) -> Result<bool, Error> {
        Ok(false)
    }
}

impl Machine<'_, '_> {
    pub(super) fn exec_layer_succeed(
        &mut self,
        dst: usize,
        tag: usize,
        implementation: usize,
    ) -> Result<(), Error> {
        self.stage_slots(&[tag, implementation])?;
        let imp = self.scratch.pop().expect("impl");
        let tag_val = self.scratch.pop().expect("tag");
        let out = self.heap.alloc_layer_succeed(tag_val, imp);
        self.finish_primitive(dst, out)
    }

    pub(super) fn exec_layer_merge(
        &mut self,
        dst: usize,
        left: usize,
        right: usize,
    ) -> Result<(), Error> {
        self.stage_slots(&[left, right])?;
        let right_val = self.scratch.pop().expect("right");
        let left_val = self.scratch.pop().expect("left");
        let out = self.heap.alloc_layer_merge(left_val, right_val);
        self.finish_primitive(dst, out)
    }

    pub(super) fn exec_layer_run(
        &mut self,
        dst: usize,
        layer: usize,
        body: usize,
    ) -> Result<(), Error> {
        self.stage_slots(&[layer, body])?;
        let body_thunk = self.scratch.pop().expect("body");
        let layer_val = self.scratch.pop().expect("layer");
        kernel_layers::exec_layer_run(self, layer_val, body_thunk, dst)
    }

    pub(super) fn exec_layer_op(
        &mut self,
        dst: usize,
        op: LayerIntrinsic,
        args: &[usize],
    ) -> Result<(), Error> {
        self.stage_slots(args)?;
        kernel_layer_context::exec_layer_op(self, op, dst)
    }

    pub(super) fn begin_build_layer(
        &mut self,
        layer: FlatVal,
        memo_id: usize,
        scope_owner: usize,
        or_die: bool,
        target: LayerBuildTarget,
    ) -> Result<(), Error> {
        kernel_layer_build::begin_build_layer(self, layer, memo_id, scope_owner, or_die, target)
    }

    pub(super) fn complete_dynamic_provide_ok(
        &mut self,
        pid: usize,
        built_ctx: FlatVal,
    ) -> Result<(), Error> {
        kernel_layer_build::complete_dynamic_provide_ok(self, pid, built_ctx)
    }

    pub(super) fn complete_dynamic_provide_err(
        &mut self,
        pid: usize,
        cause: FlatCause,
    ) -> Result<(), Error> {
        kernel_layer_build::complete_dynamic_provide_err(self, pid, cause)
    }

    pub(super) fn complete_layer_build_ok(
        &mut self,
        args: LayerBuildFinishArgs<usize, FlatVal, FlatId>,
    ) -> Result<(), Error> {
        kernel_layer_merge::complete_layer_build_ok(self, args)
    }

    pub(super) fn complete_layer_build_err(
        &mut self,
        args: LayerBuildFinishArgs<usize, FlatVal, FlatId>,
    ) -> Result<(), Error> {
        kernel_layer_merge::complete_layer_build_err(self, args)
    }

    pub(super) fn discard_layer_build_finish(
        &mut self,
        args: LayerBuildFinishArgs<usize, FlatVal, FlatId>,
        roots: Vec<FlatVal>,
    ) -> Result<(), Error> {
        kernel_layer_merge::discard_layer_build_finish(self, args, roots)
    }

    pub(super) fn release_memo_observer(
        &mut self,
        memo_id: usize,
        layer_id: FlatId,
        entry_owner: usize,
    ) -> Option<usize> {
        kernel_layer_merge::release_memo_observer(
            self.heap,
            &mut self.memo_maps,
            memo_id,
            layer_id,
            entry_owner,
        )
    }

    pub(super) fn cleanup_memo_maps(&mut self, roots: &mut Vec<FlatVal>) {
        kernel_layer_merge::cleanup_memo_maps(self.heap, &mut self.memo_maps, roots);
    }

    pub(super) fn install_root(&mut self) -> Result<(), Error> {
        let layer = self.attn.take_top().expect("root layer");
        kernel_layers::install_root(self, layer)
    }

    pub(super) fn root_with(&mut self, effect: &str) -> Result<Option<usize>, Error> {
        kernel_layers::root_with(self, effect)
    }

    pub(super) fn invoke_provider(
        &mut self,
        id: usize,
        dst: usize,
        effect: &str,
        op: &str,
    ) -> Result<(), Error> {
        kernel_layers::invoke_provider(self, id, dst, effect, op)
    }

    #[cfg_attr(
        target_pointer_width = "64",
        expect(
            clippy::trivially_copy_pass_by_ref,
            reason = "matches LayerHost &Self::Val signature"
        )
    )]
    pub(super) fn invoke_service_impl(
        &mut self,
        impl_rep: &FlatVal,
        dst: usize,
        op: &str,
    ) -> Result<(), Error> {
        kernel_layers::invoke_service_impl(self, impl_rep, dst, op)
    }

    pub(super) fn queue_service_invocation(
        &mut self,
        callee: FlatVal,
        dst: usize,
    ) -> Result<(), Error> {
        let invocation = match self.handler_identity() {
            Ok(id) => id,
            Err(err) => {
                self.drop_reg(callee)?;
                return Err(err);
            }
        };
        let args = mem::take(&mut self.scratch);
        self.invocations.insert(
            invocation,
            Invocation {
                evidence: self.current_evidence,
                callee: Some(callee),
                arguments: args.into(),
                end: InvocationEnd::Caller(dst),
            },
        );
        self.attn.set_ready(invocation);
        Ok(())
    }

    pub(super) fn leave_provider_outcome(
        &mut self,
        id: usize,
        outcome: ScopeOutcome,
    ) -> Result<(), Error> {
        kernel_layers::leave_provider_outcome(self, id, outcome)
    }

    pub(super) fn find_end_service(
        heap: &mut FlatHeap,
        end: &End,
        providers: &flick_vm_core::IdMap<Provider>,
        effect: &str,
        fuel: &mut u64,
    ) -> Result<Option<FlatVal>, Error> {
        match end {
            End::LayerRun { provider, .. } => {
                if let Some(p) = providers.get(provider)
                    && let Some(imp) = heap.lookup_layer_service(p.layer, effect, fuel)?
                {
                    return Ok(Some(imp));
                }
                Ok(None)
            }
            End::CachedComplete { next, .. } => {
                Self::find_end_service(heap, next, providers, effect, fuel)
            }
            End::Cold(cold) => match cold.as_ref() {
                ColdEnd::ProvideContext { context, .. } => {
                    heap.lookup_layer_service(*context, effect, fuel)
                }
                ColdEnd::WithServices { services, next } => {
                    for &s in services {
                        if let Some(imp) = heap.lookup_layer_service(s, effect, fuel)? {
                            return Ok(Some(imp));
                        }
                    }
                    Self::find_end_service(heap, next, providers, effect, fuel)
                }
                ColdEnd::RestoreMask { next, .. } => {
                    Self::find_end_service(heap, next, providers, effect, fuel)
                }
                _ => Ok(None),
            },
            _ => Ok(None),
        }
    }
}
