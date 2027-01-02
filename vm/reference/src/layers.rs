use std::mem;

use flick_core::ir::memory::{Intrinsic, LayerIntrinsic};
use flick_vm_core::{CauseToken, DefectSpec, Error, Heap, ObjectId, Value};
use flick_vm_kernel::layer_build as kernel_layer_build;
use flick_vm_kernel::layer_context as kernel_layer_context;
use flick_vm_kernel::layer_merge as kernel_layer_merge;
use flick_vm_kernel::layers::{
    self as kernel_layers, LayerBuildFinishArgs, LayerHost, ParkedLayerBuildSpec, ServiceLookupCtx,
};
use flick_vm_stdlib::FuelCounter;
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use flick_vm_stdlib::runtime::context::service_tag_key as std_service_tag_key;
use flick_vm_stdlib::runtime::layers as std_layers;

use super::{
    CoordState, Destination, Discard, FiberContext, FiberRecord, Invocation, InvocationEnd,
    LayerBuildTarget, Local, Machine, MemoMapState, OwnerEvidence, OwnerState, ParkReason,
    PendingProvide, Provider, ScopeOutcome,
};

impl LayerHost for Machine<'_, '_> {
    type Id = ObjectId;
    type Val = Value;
    type Cause = CauseToken;
    type Heap = Heap;
    type Binding = Local;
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

    fn l_service_lookup_ctx(&mut self) -> ServiceLookupCtx<'_, Heap> {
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

    fn l_close_extra_owner(&mut self, owner: usize) -> Result<(), Error> {
        self.close_mirrored_owner(owner)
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

    fn l_insert_parked_layer_build(&mut self, spec: ParkedLayerBuildSpec) {
        let mut ctx = FiberContext::empty(spec.owner, spec.ev);
        ctx.inherited_services = spec.services;
        ctx.fiber_refs = spec.refs;
        ctx.seeded_random = self.seeded_random;
        ctx.pending_layer_build = Some((spec.layer, spec.memo_id, spec.owner));
        self.parked_fibers.insert(spec.fiber, ctx);
    }

    fn l_fiber_refs(&self) -> &flick_vm_core::StringMap<Value> {
        &self.fiber_refs
    }

    fn l_fiber_refs_mut(&mut self) -> &mut flick_vm_core::StringMap<Value> {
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

    fn l_store_value(&mut self, binding: Local, val: Value) -> Result<(), Error> {
        self.store(binding, val)
    }

    fn l_store_unit(&mut self, binding: Local) -> Result<(), Error> {
        self.store(binding, Value::Unit)
    }

    fn l_set_top_value(&mut self, val: Value) {
        self.top = Some(val);
    }

    fn l_take_pending_value(&mut self) -> Result<Value, Error> {
        Ok(self.pending.take().expect("built context"))
    }

    fn l_take_failure(&mut self) -> CauseToken {
        self.failure.take().expect("layer build failure")
    }

    fn l_set_failure_elected(&mut self, cause: CauseToken) {
        self.failure = Some(cause);
        self.failure_elected = true;
    }

    fn l_take_discard(&mut self) -> Discard {
        self.discard.take().expect("active transfer")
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

    fn l_bump_handler_epoch(&mut self) {}

    fn l_lookup_frame_service(&mut self, effect: &str) -> Result<Option<Value>, Error> {
        for frame in self.frames.iter().rev() {
            if let Some(rep) = Self::find_dest_service(
                self.heap,
                &frame.destination,
                &self.providers,
                effect,
                &mut self.fuel,
            )? {
                return Ok(Some(self.heap.dup(&rep)?));
            }
        }
        Ok(None)
    }

    fn l_snapshot_services_for_merge(&mut self) -> Result<Vec<Value>, Error> {
        self.snapshot_active_services()
    }

    fn l_snapshot_refs_for_merge(&mut self) -> Result<flick_vm_core::StringMap<Value>, Error> {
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
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([body_thunk, Value::Unit]);
        self.apply_fresh(Destination::LayerRun { provider, binding })
    }

    fn l_await_provide_context(
        &mut self,
        task: Value,
        context: Value,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([task, Value::Unit]);
        self.await_task_fresh(Destination::ProvideContext { context, binding })
    }

    fn l_await_restore_fiber_ref(
        &mut self,
        task: Value,
        key: String,
        previous: Option<Value>,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([task, Value::Unit]);
        self.await_task_fresh(Destination::RestoreFiberRef {
            key,
            previous,
            binding,
        })
    }

    fn l_apply_bind(&mut self, callee: Value, arg: Value, binding: Local) -> Result<(), Error> {
        self.scratch.extend([callee, arg]);
        self.apply_fresh(Destination::Bind(binding))
    }

    fn l_apply_layer_build_finish(
        &mut self,
        build_fn: Value,
        memo_arg: Value,
        finish: LayerBuildFinishArgs<Local>,
    ) -> Result<(), Error> {
        self.scratch.extend([build_fn, memo_arg]);
        self.apply_fresh(Destination::LayerBuildFinish {
            inner_owner: finish.inner_owner,
            parent_scope: finish.parent_scope,
            prev_owner: finish.prev_owner,
            prev_ev: finish.prev_ev,
            prev_memo: finish.prev_memo,
            memo_entry: finish.memo_entry,
            or_die: finish.or_die,
            target: finish.target,
        })
    }

    fn l_queue_service_invocation(&mut self, function: Value, binding: Local) -> Result<(), Error> {
        self.scratch.insert(0, function);
        self.queue_service_invocation(binding)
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

    fn l_manual_scope_intrinsic(
        &mut self,
        op: LayerIntrinsic,
        binding: Local,
    ) -> Result<(), Error> {
        self.manual_scope_intrinsic(op, binding)
    }

    fn l_handle_foreign_build(
        &mut self,
        layer: Value,
        execution: usize,
        host_id: u64,
        scope_owner: usize,
        or_die: bool,
        target: LayerBuildTarget,
    ) -> Result<(), Error> {
        self.foreign_build_layer(layer, execution, host_id, scope_owner, or_die, target)
    }

    fn l_handle_foreign_lookup_service(
        &mut self,
        key: String,
        binding: Local,
    ) -> Result<bool, Error> {
        if self.foreign.bridge_opened {
            self.foreign_lookup_service(binding, &key)?;
            return Ok(true);
        }
        Ok(false)
    }

    fn l_handle_foreign_service_op(
        &mut self,
        impl_rep: Value,
        binding: Local,
        op: &str,
    ) -> Result<bool, Error> {
        if let Value::Object(tok) = impl_rep
            && let flick_vm_core::Data::ForeignHandle { execution, host_id } =
                self.heap.object(tok.id())?.data
        {
            self.foreign_invoke_service_op(binding, execution, host_id, op)?;
            return Ok(true);
        }
        Ok(false)
    }
}

impl Machine<'_, '_> {
    pub(super) fn layer_intrinsic(&mut self, kind: Intrinsic, binding: Local) -> Result<(), Error> {
        match kind {
            Intrinsic::LayerSucceed => {
                let value = std_layers::layer_succeed(self.heap, &mut self.scratch)?;
                self.store(binding, value)
            }
            Intrinsic::LayerMerge => {
                let value = std_layers::layer_merge(self.heap, &mut self.scratch)?;
                self.store(binding, value)
            }
            Intrinsic::LayerRun => {
                let body_thunk = self.scratch.pop().expect("layer body thunk");
                let layer = self.scratch.pop().expect("layer");
                kernel_layers::exec_layer_run(self, layer, body_thunk, binding)
            }
            _ => unreachable!("layer intrinsic"),
        }
    }

    pub(super) fn layer_std_intrinsic(
        &mut self,
        op: LayerIntrinsic,
        binding: Local,
    ) -> Result<(), Error> {
        kernel_layer_context::exec_layer_op(self, op, binding)
    }

    #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
    pub(super) fn service_tag_key(&self, val: &Value) -> Result<&str, Error> {
        std_service_tag_key(self.heap, val)
    }

    pub(super) fn layer_is_static(&self, layer: &Value) -> Result<bool, Error> {
        std_layers::layer_is_static(self.heap, layer)
    }

    pub(super) fn alloc_memo_map(&mut self, parent: Option<usize>) -> usize {
        kernel_layer_build::alloc_memo_map(self, parent)
    }

    pub(super) fn restore_fiber_memo(&mut self, prev: Option<Value>) -> Result<(), Error> {
        kernel_layer_merge::restore_fiber_memo(self, prev)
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

    pub(super) fn deliver_layer_build_ok(
        &mut self,
        target: LayerBuildTarget,
        ctx: Value,
    ) -> Result<(), Error> {
        kernel_layer_build::deliver_layer_build_ok(self, target, ctx)
    }

    pub(super) fn deliver_layer_build_err(
        &mut self,
        target: LayerBuildTarget,
        cause: CauseToken,
    ) -> Result<(), Error> {
        kernel_layer_build::deliver_layer_build_err(self, target, cause)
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
        args: LayerBuildFinishArgs<Local>,
    ) -> Result<(), Error> {
        kernel_layer_merge::complete_layer_build_ok(self, args)
    }

    pub(super) fn complete_layer_build_err(
        &mut self,
        args: LayerBuildFinishArgs<Local>,
    ) -> Result<(), Error> {
        kernel_layer_merge::complete_layer_build_err(self, args)
    }

    pub(super) fn discard_layer_build_finish(
        &mut self,
        args: LayerBuildFinishArgs<Local>,
        roots: Vec<Value>,
    ) -> Result<(), Error> {
        kernel_layer_merge::discard_layer_build_finish(self, args, roots)
    }

    pub(super) fn discard_foreign_layer_build_finish(
        &mut self,
        target: LayerBuildTarget,
        roots: Vec<Value>,
    ) -> Result<(), Error> {
        self.heap.drop_values(roots)?;
        if let LayerBuildTarget::Provide(pid) = target
            && let Some(pp) = self.pending_provides.remove(&pid)
        {
            self.heap.drop_value(pp.body_thunk)?;
            self.restore_fiber_memo(pp.prev_memo)?;
            self.current_evidence = pp.saved_evidence;
            if self.owner_needs_async_close(pp.owner) {
                let paused = self.discard.take().expect("active transfer");
                return self.begin_close_scope(
                    pp.owner,
                    pp.previous,
                    ScopeOutcome::Discard(Box::new(paused)),
                );
            }
            self.close_mirrored_owner(pp.owner)?;
            self.close_owner(pp.owner)?;
            self.current_owner = pp.previous;
        }
        Ok(())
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
        kernel_layer_merge::cleanup_memo_maps(self.heap, &mut self.memo_maps, roots);
    }

    pub(super) fn invoke_provider(
        &mut self,
        id: usize,
        binding: Local,
        effect: &str,
        op: &str,
    ) -> Result<(), Error> {
        kernel_layers::invoke_provider(self, id, binding, effect, op)
    }

    pub(super) fn invoke_service_impl(
        &mut self,
        impl_rep: &Value,
        binding: Local,
        op: &str,
    ) -> Result<(), Error> {
        kernel_layers::invoke_service_impl(self, impl_rep, binding, op)
    }

    fn queue_service_invocation(&mut self, binding: Local) -> Result<(), Error> {
        let invocation = self.handler_identity()?;
        let mut operands = mem::take(&mut self.scratch).into_iter();
        self.invocations.insert(
            invocation,
            Invocation {
                evidence: self.current_evidence,
                callee: operands.next(),
                arguments: operands.collect(),
                end: InvocationEnd::Caller(binding),
            },
        );
        self.ready = Some(invocation);
        Ok(())
    }

    pub(super) fn install_root(&mut self) -> Result<(), Error> {
        let layer = self.top.take().expect("root layer");
        kernel_layers::install_root(self, layer)
    }

    pub(super) fn root_with(&mut self, effect: &str) -> Result<Option<usize>, Error> {
        kernel_layers::root_with(self, effect)
    }

    pub(super) fn leave_provider_outcome(
        &mut self,
        id: usize,
        outcome: ScopeOutcome,
    ) -> Result<(), Error> {
        kernel_layers::leave_provider_outcome(self, id, outcome)
    }

    pub(super) fn find_dest_service(
        heap: &Heap,
        dest: &Destination,
        providers: &flick_vm_core::IdMap<Provider>,
        effect: &str,
        fuel: &mut u64,
    ) -> Result<Option<Value>, Error> {
        match dest {
            Destination::LayerRun { provider, .. } => {
                if let Some(p) = providers.get(provider)
                    && let Some(imp) = lookup_layer_service(heap, &p.layer, effect, fuel)?
                {
                    return Ok(Some(imp.representation()));
                }
                Ok(None)
            }
            Destination::ProvideContext { context, .. } => {
                if let Some(imp) = lookup_layer_service(heap, context, effect, fuel)? {
                    return Ok(Some(imp.representation()));
                }
                Ok(None)
            }
            Destination::WithServices { services, next } => {
                for s in services {
                    if let Some(imp) = lookup_layer_service(heap, s, effect, fuel)? {
                        return Ok(Some(imp.representation()));
                    }
                }
                Self::find_dest_service(heap, next, providers, effect, fuel)
            }
            Destination::RestoreMask { next, .. } | Destination::CachedComplete { next, .. } => {
                Self::find_dest_service(heap, next, providers, effect, fuel)
            }
            _ => Ok(None),
        }
    }
}

pub(super) fn lookup_layer_service<'a>(
    heap: &'a Heap,
    value: &'a Value,
    effect: &str,
    fuel: &mut u64,
) -> Result<Option<&'a Value>, Error> {
    std_layers::lookup_layer_service(heap, value, effect, &mut FuelCounter(fuel))
}
