//! Engine adapters for `flick-vm-kernel` layers, providers, memo maps, and
//! `Context.*` operations.

use std::collections::BTreeMap;
use std::mem;

use flick_core::ir::memory::LayerIntrinsic;
use flick_vm_core::{CauseToken, DefectSpec, Error, Heap, ObjectId, Value};
use flick_vm_kernel::layer_build as kernel_layer_build;
use flick_vm_kernel::layer_context as kernel_layer_context;
use flick_vm_kernel::layer_merge as kernel_layer_merge;
use flick_vm_kernel::layers::{
    self as kernel_layers, LayerBuildFinishArgs, LayerHost, ParkedLayerBuildSpec, ServiceLookupCtx,
};
use flick_vm_stdlib::FuelCounter;
use flick_vm_stdlib::runtime::layers as std_layers;

use super::machine::{
    ColdEnd, CoordState, Discard, End, FiberContext, FiberRecord, Invocation, InvocationEnd,
    LayerBuildTarget, Machine, MemoMapState, OwnerEvidence, OwnerState, ParkReason, PendingProvide,
    Provider, RegVal, ScopeOutcome,
};

impl LayerHost for Machine<'_, '_> {
    type Binding = usize;
    type Val = RegVal;
    type Discard = Discard;

    fn l_execution(&self) -> usize {
        self.execution
    }

    fn l_heap(&self) -> &Heap {
        self.heap
    }

    fn l_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn l_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn l_scratch_mut(&mut self) -> &mut Vec<Value> {
        &mut self.scratch
    }

    fn l_service_lookup_ctx(&mut self) -> ServiceLookupCtx<'_> {
        ServiceLookupCtx {
            heap: self.heap,
            inherited: &self.inherited_services,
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

    fn l_fiber_table_mut(&mut self) -> &mut BTreeMap<usize, FiberRecord> {
        &mut self.fiber_table
    }

    fn l_run_queue_push_back(&mut self, fiber: usize) {
        self.run_queue.push_back(fiber);
    }

    fn l_insert_parked_layer_build(&mut self, spec: ParkedLayerBuildSpec) {
        let mut ctx = FiberContext::empty(spec.owner, spec.ev);
        ctx.inherited_services = spec.services;
        ctx.fiber_refs = spec.refs;
        ctx.seeded_random = self.seeded_random;
        ctx.pending_layer_build = Some((spec.layer, spec.memo_id, spec.owner));
        self.parked_fibers.insert(spec.fiber, ctx);
    }

    fn l_fiber_refs(&self) -> &BTreeMap<String, Value> {
        &self.fiber_refs
    }

    fn l_fiber_refs_mut(&mut self) -> &mut BTreeMap<String, Value> {
        &mut self.fiber_refs
    }

    fn l_providers_mut(&mut self) -> &mut BTreeMap<usize, Provider> {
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

    fn l_memo_maps(&self) -> &BTreeMap<usize, MemoMapState> {
        &self.memo_maps
    }

    fn l_memo_maps_mut(&mut self) -> &mut BTreeMap<usize, MemoMapState> {
        &mut self.memo_maps
    }

    fn l_next_memo_mut(&mut self) -> &mut usize {
        &mut self.next_memo
    }

    fn l_pending_provides_mut(&mut self) -> &mut BTreeMap<usize, PendingProvide> {
        &mut self.pending_provides
    }

    fn l_next_provide_mut(&mut self) -> &mut usize {
        &mut self.next_provide
    }

    fn l_coords_mut(&mut self) -> &mut BTreeMap<usize, CoordState> {
        &mut self.coords
    }

    fn l_alloc_coord_id(&mut self) -> usize {
        self.alloc_coord_id()
    }

    fn l_store_value(&mut self, binding: usize, val: Value) -> Result<(), Error> {
        self.store_value(binding, val)
    }

    fn l_store_unit(&mut self, binding: usize) -> Result<(), Error> {
        self.store_reg(binding, RegVal::Unit)
    }

    fn l_set_top_value(&mut self, val: Value) {
        self.attn.set_top(RegVal::from_value(val));
    }

    fn l_take_pending_value(&mut self) -> Result<Value, Error> {
        let reg = self.pending.take().expect("built context");
        Ok(self.materialize_reg(reg))
    }

    fn l_take_failure(&mut self) -> CauseToken {
        self.attn.take_failure().expect("layer build failure")
    }

    fn l_set_failure_elected(&mut self, cause: CauseToken) {
        self.attn.set_failure(cause);
        self.failure_elected = true;
    }

    fn l_take_discard(&mut self) -> Discard {
        self.attn.take_discard().expect("active transfer")
    }

    fn l_raise_defect(&mut self, defect: DefectSpec) -> Result<(), Error> {
        self.raise_defect(defect)
    }

    fn l_interrupt_cause(&mut self, by: u64) -> Result<CauseToken, Error> {
        self.interrupt_cause(by)
    }

    fn l_runtime_fibers_started(&self) -> u64 {
        self.runtime_fibers_started
    }

    fn l_bump_handler_epoch(&mut self) {
        Self::bump_handler_epoch(self);
    }

    fn l_lookup_frame_service(&mut self, effect: &str) -> Result<Option<Value>, Error> {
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

    fn l_snapshot_services_for_merge(&mut self) -> Result<Vec<Value>, Error> {
        self.snapshot_active_services()
    }

    fn l_snapshot_refs_for_merge(&mut self) -> Result<BTreeMap<String, Value>, Error> {
        self.snapshot_fiber_refs()
    }

    fn l_park_current(&mut self, reason: ParkReason) -> Result<(), Error> {
        self.park_current(reason)
    }

    fn l_wake_fiber_build_value(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget,
        val: Value,
    ) -> Result<(), Error> {
        self.wake_fiber_build_value(fiber, target, val)
    }

    fn l_wake_fiber_build_failure(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget,
        cause: CauseToken,
    ) -> Result<(), Error> {
        self.wake_fiber_build_failure(fiber, target, cause)
    }

    fn l_apply_layer_run(
        &mut self,
        body_thunk: Value,
        provider: usize,
        dst: usize,
    ) -> Result<(), Error> {
        self.apply_reg(
            RegVal::from_value(body_thunk),
            RegVal::Unit,
            End::LayerRun { provider, dst },
            false,
        )
    }

    fn l_await_provide_context(
        &mut self,
        task: Value,
        context: Value,
        dst: usize,
    ) -> Result<(), Error> {
        self.bump_handler_epoch();
        self.await_task_reg(
            RegVal::from_value(task),
            End::cold(ColdEnd::ProvideContext { context, dst }),
        )
    }

    fn l_await_restore_fiber_ref(
        &mut self,
        task: Value,
        key: String,
        previous: Option<Value>,
        dst: usize,
    ) -> Result<(), Error> {
        self.await_task_reg(
            RegVal::from_value(task),
            End::cold(ColdEnd::RestoreFiberRef { key, previous, dst }),
        )
    }

    fn l_apply_bind(&mut self, callee: Value, arg: Value, dst: usize) -> Result<(), Error> {
        self.apply_reg(
            RegVal::from_value(callee),
            RegVal::from_value(arg),
            End::Store(dst),
            false,
        )
    }

    fn l_apply_layer_build_finish(
        &mut self,
        build_fn: Value,
        memo_arg: Value,
        finish: LayerBuildFinishArgs<usize>,
    ) -> Result<(), Error> {
        self.apply_reg(
            RegVal::from_value(build_fn),
            RegVal::from_value(memo_arg),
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

    fn l_queue_service_invocation(&mut self, function: Value, dst: usize) -> Result<(), Error> {
        self.queue_service_invocation(RegVal::from_value(function), dst)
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
        layer: Value,
        _execution: usize,
        _host_id: u64,
        _scope_owner: usize,
        _or_die: bool,
        _target: LayerBuildTarget,
    ) -> Result<(), Error> {
        self.heap.drop_value(layer)?;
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
        _impl_rep: Value,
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
        let out = std_layers::layer_succeed(self.heap, &mut self.scratch)?;
        self.finish_primitive(dst, out)
    }

    pub(super) fn exec_layer_merge(
        &mut self,
        dst: usize,
        left: usize,
        right: usize,
    ) -> Result<(), Error> {
        self.stage_slots(&[left, right])?;
        let out = std_layers::layer_merge(self.heap, &mut self.scratch)?;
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
        layer: Value,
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
        built_ctx: Value,
    ) -> Result<(), Error> {
        kernel_layer_build::complete_dynamic_provide_ok(self, pid, built_ctx)
    }

    pub(super) fn complete_dynamic_provide_err(
        &mut self,
        pid: usize,
        cause: CauseToken,
    ) -> Result<(), Error> {
        kernel_layer_build::complete_dynamic_provide_err(self, pid, cause)
    }

    pub(super) fn complete_layer_build_ok(
        &mut self,
        args: LayerBuildFinishArgs<usize>,
    ) -> Result<(), Error> {
        kernel_layer_merge::complete_layer_build_ok(self, args)
    }

    pub(super) fn complete_layer_build_err(
        &mut self,
        args: LayerBuildFinishArgs<usize>,
    ) -> Result<(), Error> {
        kernel_layer_merge::complete_layer_build_err(self, args)
    }

    pub(super) fn discard_layer_build_finish(
        &mut self,
        args: LayerBuildFinishArgs<usize>,
        roots: Vec<Value>,
    ) -> Result<(), Error> {
        kernel_layer_merge::discard_layer_build_finish(self, args, roots)
    }

    pub(super) fn release_memo_observer(
        &mut self,
        memo_id: usize,
        layer_id: ObjectId,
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

    pub(super) fn cleanup_memo_maps(&mut self, roots: &mut Vec<Value>) {
        kernel_layer_merge::cleanup_memo_maps(&mut self.memo_maps, roots);
    }

    pub(super) fn install_root(&mut self) -> Result<(), Error> {
        let reg = self.attn.take_top().expect("root layer");
        let layer = self.materialize_reg(reg);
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

    pub(super) fn invoke_service_impl(
        &mut self,
        impl_rep: &Value,
        dst: usize,
        op: &str,
    ) -> Result<(), Error> {
        kernel_layers::invoke_service_impl(self, impl_rep, dst, op)
    }

    pub(super) fn queue_service_invocation(
        &mut self,
        callee: RegVal,
        dst: usize,
    ) -> Result<(), Error> {
        let invocation = match self.handler_identity() {
            Ok(id) => id,
            Err(err) => {
                self.drop_reg(callee)?;
                return Err(err);
            }
        };
        let args = mem::take(&mut self.scratch)
            .into_iter()
            .map(RegVal::from_value)
            .collect();
        self.invocations.insert(
            invocation,
            Invocation {
                evidence: self.current_evidence,
                callee: Some(callee),
                arguments: args,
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
        heap: &Heap,
        end: &End,
        providers: &BTreeMap<usize, Provider>,
        effect: &str,
        fuel: &mut u64,
    ) -> Result<Option<Value>, Error> {
        match end {
            End::LayerRun { provider, .. } => {
                if let Some(p) = providers.get(provider)
                    && let Some(imp) = std_layers::lookup_layer_service(
                        heap,
                        &p.layer,
                        effect,
                        &mut FuelCounter(fuel),
                    )?
                {
                    return Ok(Some(imp.representation()));
                }
                Ok(None)
            }
            End::CachedComplete { next, .. } => {
                Self::find_end_service(heap, next, providers, effect, fuel)
            }
            End::Cold(cold) => match cold.as_ref() {
                ColdEnd::ProvideContext { context, .. } => {
                    if let Some(imp) = std_layers::lookup_layer_service(
                        heap,
                        context,
                        effect,
                        &mut FuelCounter(fuel),
                    )? {
                        return Ok(Some(imp.representation()));
                    }
                    Ok(None)
                }
                ColdEnd::WithServices { services, next } => {
                    for s in services {
                        if let Some(imp) = std_layers::lookup_layer_service(
                            heap,
                            s,
                            effect,
                            &mut FuelCounter(fuel),
                        )? {
                            return Ok(Some(imp.representation()));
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
