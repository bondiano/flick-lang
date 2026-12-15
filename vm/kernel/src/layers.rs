//! Shared `Layer` execution, service lookup, `Provider` scopes, and `Context`
//! / `Context.Reference` operations across Reference and Engine VMs.

use flick_core::ir::memory::LayerIntrinsic;
use flick_vm_core::{DefectSpec, Error, ObjectId, Value};

use crate::async_types::{
    CoordState, FiberRecord, LayerBuildTarget, MemoMapState, MemoRestore, ParkReason,
    PendingProvide, Provider,
};
use crate::evidence::OwnerEvidence;
use crate::kernel_heap::KernelHeap;
use crate::kernel_heap_rt::KernelRuntimeHeap;
use crate::layer_build::begin_dynamic_layer_run;
use crate::layer_merge::restore_fiber_memo;
use crate::scopes::{OwnerState, ScopeOutcome};
use crate::value::{KernelCause, KernelValue};

/// Bundled state passed through `LayerBuildFinish` frames and completion handlers.
pub struct LayerBuildFinishArgs<B, V = Value, Id = ObjectId> {
    pub inner_owner: usize,
    pub parent_scope: usize,
    pub prev_owner: usize,
    pub prev_ev: Option<OwnerEvidence>,
    pub prev_memo: Option<V>,
    pub memo_entry: Option<(usize, Id)>,
    pub or_die: bool,
    pub target: LayerBuildTarget<B>,
}

/// Bundled parked fiber initialization payload for `Layer.mergeAll` child builds.
pub struct ParkedLayerBuildSpec<V = Value> {
    pub fiber: usize,
    pub owner: usize,
    pub ev: Option<OwnerEvidence>,
    pub services: Vec<V>,
    pub refs: flick_vm_core::StringMap<V>,
    pub layer: V,
    pub memo_id: usize,
}

/// Borrowed context needed by [`lookup_service_impl`] and [`root_with`] without
/// duplicating service search order in callers.
pub struct ServiceLookupCtx<'a, H: KernelRuntimeHeap> {
    pub heap: &'a mut H,
    pub inherited: &'a [H::Val],
    pub providers: &'a flick_vm_core::IdMap<Provider<H::Val>>,
    pub root: Option<usize>,
    pub fuel: &'a mut u64,
}

/// Host abstraction implemented by Reference and Engine `Machine` types to drive
/// shared `Layer` and `Context` semantics.
pub trait LayerHost {
    type Id: Copy + Eq + Ord;
    type Val: KernelValue<Id = Self::Id>;
    type Cause: KernelCause<Id = Self::Id>;
    type Heap: KernelRuntimeHeap<Id = Self::Id, Val = Self::Val, Cause = Self::Cause>;
    type Binding: Copy;
    type Discard;

    fn l_execution(&self) -> usize;
    fn l_heap(&self) -> &Self::Heap;
    fn l_heap_mut(&mut self) -> &mut Self::Heap;
    fn l_heap_and_fuel_mut(&mut self) -> (&mut Self::Heap, &mut u64);
    fn l_scratch_mut(&mut self) -> &mut Vec<Self::Val>;
    fn l_service_lookup_ctx(&mut self) -> ServiceLookupCtx<'_, Self::Heap>;

    fn l_owners_mut(&mut self) -> &mut Vec<OwnerState<Self::Val, Self::Cause, Self::Id>>;
    fn l_owner_needs_async_close(&self, owner: usize) -> bool;
    fn l_close_extra_owner(&mut self, owner: usize) -> Result<(), Error>;
    fn l_close_owner_sync(&mut self, owner: usize) -> Result<(), Error>;

    fn l_current_owner(&self) -> usize;
    fn l_set_current_owner(&mut self, owner: usize);
    fn l_current_evidence(&self) -> Option<OwnerEvidence>;
    fn l_set_current_evidence(&mut self, ev: Option<OwnerEvidence>);

    fn l_active_fiber(&self) -> usize;
    fn l_seeded_random(&self) -> Option<usize>;
    fn l_alloc_fiber_id(&mut self) -> usize;
    fn l_fiber_table_mut(
        &mut self,
    ) -> &mut flick_vm_core::IdMap<FiberRecord<Self::Binding, Self::Val, Self::Cause, Self::Id>>;
    fn l_run_queue_push_back(&mut self, fiber: usize);
    fn l_insert_parked_layer_build(&mut self, spec: ParkedLayerBuildSpec<Self::Val>);

    fn l_fiber_refs(&self) -> &flick_vm_core::StringMap<Self::Val>;
    fn l_fiber_refs_mut(&mut self) -> &mut flick_vm_core::StringMap<Self::Val>;
    fn l_providers_mut(&mut self) -> &mut flick_vm_core::IdMap<Provider<Self::Val>>;
    fn l_alloc_provider_id(&mut self) -> Result<usize, Error>;
    fn l_root(&self) -> Option<usize>;
    fn l_set_root(&mut self, root: Option<usize>);

    fn l_memo_maps(
        &self,
    ) -> &flick_vm_core::IdMap<MemoMapState<Self::Binding, Self::Val, Self::Cause, Self::Id>>;
    fn l_memo_maps_mut(
        &mut self,
    ) -> &mut flick_vm_core::IdMap<MemoMapState<Self::Binding, Self::Val, Self::Cause, Self::Id>>;
    fn l_next_memo_mut(&mut self) -> &mut usize;
    fn l_pending_provides_mut(
        &mut self,
    ) -> &mut flick_vm_core::IdMap<PendingProvide<Self::Binding, Self::Val>>;
    fn l_next_provide_mut(&mut self) -> &mut usize;
    fn l_coords_mut(
        &mut self,
    ) -> &mut flick_vm_core::IdMap<CoordState<Self::Binding, Self::Val, Self::Cause>>;
    fn l_alloc_coord_id(&mut self) -> usize;

    fn l_store_value(&mut self, binding: Self::Binding, val: Self::Val) -> Result<(), Error>;
    fn l_store_unit(&mut self, binding: Self::Binding) -> Result<(), Error>;
    fn l_set_top_value(&mut self, val: Self::Val);
    fn l_take_pending_value(&mut self) -> Result<Self::Val, Error>;
    fn l_take_failure(&mut self) -> Self::Cause;
    fn l_set_failure_elected(&mut self, cause: Self::Cause);
    fn l_take_discard(&mut self) -> Self::Discard;
    fn l_raise_defect(&mut self, defect: DefectSpec) -> Result<(), Error>;
    fn l_interrupt_cause(&mut self, by: u64) -> Result<Self::Cause, Error>;
    fn l_runtime_fibers_started(&self) -> u64;

    fn l_bump_handler_epoch(&mut self);
    fn l_lookup_frame_service(&mut self, effect: &str) -> Result<Option<Self::Val>, Error>;
    fn l_snapshot_services_for_merge(&mut self) -> Result<Vec<Self::Val>, Error>;
    fn l_snapshot_refs_for_merge(&mut self) -> Result<flick_vm_core::StringMap<Self::Val>, Error>;

    fn l_park_current(&mut self, reason: ParkReason<Self::Binding, Self::Id>) -> Result<(), Error>;
    fn l_wake_fiber_build_value(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget<Self::Binding>,
        val: Self::Val,
    ) -> Result<(), Error>;
    fn l_wake_fiber_build_failure(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget<Self::Binding>,
        cause: Self::Cause,
    ) -> Result<(), Error>;

    fn l_apply_layer_run(
        &mut self,
        body_thunk: Self::Val,
        provider: usize,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn l_await_provide_context(
        &mut self,
        task: Self::Val,
        context: Self::Val,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn l_await_restore_fiber_ref(
        &mut self,
        task: Self::Val,
        key: String,
        previous: Option<Self::Val>,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn l_apply_bind(
        &mut self,
        callee: Self::Val,
        arg: Self::Val,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn l_apply_layer_build_finish(
        &mut self,
        build_fn: Self::Val,
        memo_arg: Self::Val,
        finish: LayerBuildFinishArgs<Self::Binding, Self::Val, Self::Id>,
    ) -> Result<(), Error>;
    fn l_queue_service_invocation(
        &mut self,
        function: Self::Val,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn l_begin_close_scope_elect(
        &mut self,
        owner: usize,
        previous: usize,
        outcome: ScopeOutcome<Self::Val, Self::Binding, Self::Discard, Self::Cause, Self::Id>,
        elect: bool,
    ) -> Result<(), Error>;
    fn l_complete_scope_outcome(
        &mut self,
        outcome: ScopeOutcome<Self::Val, Self::Binding, Self::Discard, Self::Cause, Self::Id>,
    ) -> Result<(), Error>;

    fn l_manual_scope_intrinsic(
        &mut self,
        op: LayerIntrinsic,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn l_handle_foreign_build(
        &mut self,
        layer: Self::Val,
        execution: usize,
        host_id: u64,
        scope_owner: usize,
        or_die: bool,
        target: LayerBuildTarget<Self::Binding>,
    ) -> Result<(), Error>;
    fn l_handle_foreign_lookup_service(
        &mut self,
        key: String,
        binding: Self::Binding,
    ) -> Result<bool, Error>;
    fn l_handle_foreign_service_op(
        &mut self,
        impl_rep: Self::Val,
        binding: Self::Binding,
        op: &str,
    ) -> Result<bool, Error>;
}

/// Runs `Layer.provide(layer, body_thunk)` across both static and dynamic layers.
pub fn exec_layer_run<H: LayerHost>(
    host: &mut H,
    layer: H::Val,
    body_thunk: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let is_static = match host.l_heap().k_layer_is_static(&layer) {
        Ok(b) => b,
        Err(err) => {
            host.l_heap_mut().k_drop_values(vec![layer, body_thunk])?;
            return Err(err);
        }
    };
    if is_static {
        let id = match host.l_alloc_provider_id() {
            Ok(id) => id,
            Err(err) => {
                host.l_heap_mut().k_drop_values(vec![layer, body_thunk])?;
                return Err(err);
            }
        };
        let owner = host.l_owners_mut().len();
        let previous = host.l_current_owner();
        host.l_owners_mut().push(OwnerState::default());
        host.l_providers_mut().insert(
            id,
            Provider {
                layer,
                owner,
                previous,
                restore_memo: MemoRestore::Unchanged,
            },
        );
        host.l_bump_handler_epoch();
        host.l_set_current_owner(owner);
        host.l_apply_layer_run(body_thunk, id, binding)
    } else {
        begin_dynamic_layer_run(host, layer, body_thunk, binding)
    }
}

/// Installs the evaluated root `Layer` value as the machine's fallback provider.
pub fn install_root<H: LayerHost>(host: &mut H, layer: H::Val) -> Result<(), Error> {
    if let Err(err) = host.l_heap().k_ensure_layer(&layer) {
        host.l_heap_mut().k_drop(layer)?;
        return Err(err);
    }
    let id = match host.l_alloc_provider_id() {
        Ok(id) => id,
        Err(err) => {
            host.l_heap_mut().k_drop(layer)?;
            return Err(err);
        }
    };
    let owner = host.l_current_owner();
    host.l_providers_mut().insert(
        id,
        Provider {
            layer,
            owner,
            previous: owner,
            restore_memo: MemoRestore::Unchanged,
        },
    );
    host.l_set_root(Some(id));
    host.l_bump_handler_epoch();
    Ok(())
}

/// Returns `Some(root_id)` when a root provider is installed and provides `effect`.
pub fn root_with<H: LayerHost>(host: &mut H, effect: &str) -> Result<Option<usize>, Error> {
    let ctx = host.l_service_lookup_ctx();
    let Some(root) = ctx.root else {
        return Ok(None);
    };
    let root_layer = ctx.providers[&root].layer.clone_rep();
    let imp = ctx
        .heap
        .k_lookup_layer_service(&root_layer, effect, ctx.fuel)?;
    let matched = imp.is_some();
    if let Some(v) = imp {
        ctx.heap.k_drop(v)?;
    }
    Ok(matched.then_some(root))
}

/// Invokes operation `op` of service `effect` from installed provider `id`.
pub fn invoke_provider<H: LayerHost>(
    host: &mut H,
    id: usize,
    binding: H::Binding,
    effect: &str,
    op: &str,
) -> Result<(), Error> {
    let layer_rep = host.l_providers_mut()[&id].layer.clone_rep();
    let function = {
        let (heap, fuel) = host.l_heap_and_fuel_mut();
        let implementation = heap
            .k_lookup_layer_service(&layer_rep, effect, fuel)?
            .expect("selected provider service");
        let fn_res = heap.k_named_field(&implementation, op);
        heap.k_drop(implementation)?;
        fn_res?
    };
    host.l_queue_service_invocation(function, binding)
}

/// Invokes operation `op` on already-resolved service implementation value `impl_rep`.
pub fn invoke_service_impl<H: LayerHost>(
    host: &mut H,
    impl_rep: &H::Val,
    binding: H::Binding,
    op: &str,
) -> Result<(), Error> {
    if host.l_handle_foreign_service_op(impl_rep.clone_rep(), binding, op)? {
        return Ok(());
    }
    let function = host.l_heap_mut().k_named_field(impl_rep, op)?;
    host.l_queue_service_invocation(function, binding)
}

/// Leaves provider `id`, restoring any fiber memo entry and closing its owner scope.
pub fn leave_provider_outcome<H: LayerHost>(
    host: &mut H,
    id: usize,
    outcome: ScopeOutcome<H::Val, H::Binding, H::Discard, H::Cause, H::Id>,
) -> Result<(), Error> {
    let provider = host
        .l_providers_mut()
        .remove(&id)
        .expect("departed provider");
    host.l_bump_handler_epoch();
    if let MemoRestore::Restore(prev_memo) = provider.restore_memo {
        restore_fiber_memo(host, prev_memo)?;
    }
    let owner = provider.owner;
    let previous = provider.previous;
    if host.l_owner_needs_async_close(owner) {
        host.l_heap_mut().k_drop(provider.layer)?;
        return host.l_begin_close_scope_elect(owner, previous, outcome, false);
    }
    host.l_scratch_mut().push(provider.layer);
    host.l_close_extra_owner(owner)?;
    host.l_close_owner_sync(owner)?;
    host.l_set_current_owner(previous);
    let layer = host.l_scratch_mut().pop().expect("provider layer");
    host.l_heap_mut().k_drop(layer)?;
    host.l_complete_scope_outcome(outcome)
}

/// Searches active frames, inherited services, and root provider for `effect`.
pub fn lookup_service_impl<H: LayerHost>(
    host: &mut H,
    effect: &str,
) -> Result<Option<H::Val>, Error> {
    if let Some(found) = host.l_lookup_frame_service(effect)? {
        return Ok(Some(found));
    }
    let ctx = host.l_service_lookup_ctx();
    let inherited: Vec<H::Val> = ctx.inherited.iter().map(KernelValue::clone_rep).collect();
    for s in &inherited {
        if let Some(imp) = ctx.heap.k_lookup_layer_service(s, effect, ctx.fuel)? {
            return Ok(Some(imp));
        }
    }
    if let Some(root) = ctx.root {
        let root_layer = ctx.providers[&root].layer.clone_rep();
        if let Some(imp) = ctx
            .heap
            .k_lookup_layer_service(&root_layer, effect, ctx.fuel)?
        {
            return Ok(Some(imp));
        }
    }
    Ok(None)
}
