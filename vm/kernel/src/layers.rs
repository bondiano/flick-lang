//! Shared `Layer` execution, service lookup, `Provider` scopes, and `Context`
//! / `Context.Reference` operations across Reference and Engine VMs.

use std::collections::BTreeMap;

use flick_core::ir::memory::LayerIntrinsic;
use flick_vm_core::{CauseToken, DefectSpec, Error, Heap, ObjectId, Value};
use flick_vm_stdlib::FuelCounter;
use flick_vm_stdlib::runtime::layers::{ensure_layer, layer_is_static, lookup_layer_service};

use crate::async_types::{
    CoordState, FiberRecord, LayerBuildTarget, MemoMapState, MemoRestore, ParkReason,
    PendingProvide, Provider,
};
use crate::evidence::OwnerEvidence;
use crate::layer_build::begin_dynamic_layer_run;
use crate::layer_merge::restore_fiber_memo;
use crate::scopes::{OwnerState, ScopeOutcome};
use crate::value::KernelValue;

/// Bundled state passed through `LayerBuildFinish` frames and completion handlers.
pub struct LayerBuildFinishArgs<B> {
    pub inner_owner: usize,
    pub parent_scope: usize,
    pub prev_owner: usize,
    pub prev_ev: Option<OwnerEvidence>,
    pub prev_memo: Option<Value>,
    pub memo_entry: Option<(usize, ObjectId)>,
    pub or_die: bool,
    pub target: LayerBuildTarget<B>,
}

/// Bundled parked fiber initialization payload for `Layer.mergeAll` child builds.
pub struct ParkedLayerBuildSpec {
    pub fiber: usize,
    pub owner: usize,
    pub ev: Option<OwnerEvidence>,
    pub services: Vec<Value>,
    pub refs: BTreeMap<String, Value>,
    pub layer: Value,
    pub memo_id: usize,
}

/// Borrowed read-only context needed by [`lookup_service_impl`] without
/// duplicating service search order in callers.
pub struct ServiceLookupCtx<'a> {
    pub heap: &'a Heap,
    pub inherited: &'a [Value],
    pub providers: &'a BTreeMap<usize, Provider>,
    pub root: Option<usize>,
    pub fuel: &'a mut u64,
}

/// Host abstraction implemented by Reference and Engine `Machine` types to drive
/// shared `Layer` and `Context` semantics.
pub trait LayerHost {
    type Binding: Copy;
    type Val: KernelValue;
    type Discard;

    fn l_execution(&self) -> usize;
    fn l_heap(&self) -> &Heap;
    fn l_heap_mut(&mut self) -> &mut Heap;
    fn l_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64);
    fn l_scratch_mut(&mut self) -> &mut Vec<Value>;
    fn l_service_lookup_ctx(&mut self) -> ServiceLookupCtx<'_>;

    fn l_owners_mut(&mut self) -> &mut Vec<OwnerState<Self::Val>>;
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
    fn l_fiber_table_mut(&mut self) -> &mut BTreeMap<usize, FiberRecord<Self::Binding>>;
    fn l_run_queue_push_back(&mut self, fiber: usize);
    fn l_insert_parked_layer_build(&mut self, spec: ParkedLayerBuildSpec);

    fn l_fiber_refs(&self) -> &BTreeMap<String, Value>;
    fn l_fiber_refs_mut(&mut self) -> &mut BTreeMap<String, Value>;
    fn l_providers_mut(&mut self) -> &mut BTreeMap<usize, Provider>;
    fn l_alloc_provider_id(&mut self) -> Result<usize, Error>;
    fn l_root(&self) -> Option<usize>;
    fn l_set_root(&mut self, root: Option<usize>);

    fn l_memo_maps(&self) -> &BTreeMap<usize, MemoMapState<Self::Binding>>;
    fn l_memo_maps_mut(&mut self) -> &mut BTreeMap<usize, MemoMapState<Self::Binding>>;
    fn l_next_memo_mut(&mut self) -> &mut usize;
    fn l_pending_provides_mut(&mut self) -> &mut BTreeMap<usize, PendingProvide<Self::Binding>>;
    fn l_next_provide_mut(&mut self) -> &mut usize;
    fn l_coords_mut(&mut self) -> &mut BTreeMap<usize, CoordState<Self::Binding>>;
    fn l_alloc_coord_id(&mut self) -> usize;

    fn l_store_value(&mut self, binding: Self::Binding, val: Value) -> Result<(), Error>;
    fn l_store_unit(&mut self, binding: Self::Binding) -> Result<(), Error>;
    fn l_set_top_value(&mut self, val: Value);
    fn l_take_pending_value(&mut self) -> Result<Value, Error>;
    fn l_take_failure(&mut self) -> CauseToken;
    fn l_set_failure_elected(&mut self, cause: CauseToken);
    fn l_take_discard(&mut self) -> Self::Discard;
    fn l_raise_defect(&mut self, defect: DefectSpec) -> Result<(), Error>;
    fn l_interrupt_cause(&mut self, by: u64) -> Result<CauseToken, Error>;
    fn l_runtime_fibers_started(&self) -> u64;

    fn l_bump_handler_epoch(&mut self);
    fn l_lookup_frame_service(&mut self, effect: &str) -> Result<Option<Value>, Error>;
    fn l_snapshot_services_for_merge(&mut self) -> Result<Vec<Value>, Error>;
    fn l_snapshot_refs_for_merge(&mut self) -> Result<BTreeMap<String, Value>, Error>;

    fn l_park_current(&mut self, reason: ParkReason<Self::Binding>) -> Result<(), Error>;
    fn l_wake_fiber_build_value(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget<Self::Binding>,
        val: Value,
    ) -> Result<(), Error>;
    fn l_wake_fiber_build_failure(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget<Self::Binding>,
        cause: CauseToken,
    ) -> Result<(), Error>;

    fn l_apply_layer_run(
        &mut self,
        body_thunk: Value,
        provider: usize,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn l_await_provide_context(
        &mut self,
        task: Value,
        context: Value,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn l_await_restore_fiber_ref(
        &mut self,
        task: Value,
        key: String,
        previous: Option<Value>,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn l_apply_bind(
        &mut self,
        callee: Value,
        arg: Value,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn l_apply_layer_build_finish(
        &mut self,
        build_fn: Value,
        memo_arg: Value,
        finish: LayerBuildFinishArgs<Self::Binding>,
    ) -> Result<(), Error>;
    fn l_queue_service_invocation(
        &mut self,
        function: Value,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn l_begin_close_scope_elect(
        &mut self,
        owner: usize,
        previous: usize,
        outcome: ScopeOutcome<Self::Val, Self::Binding, Self::Discard>,
        elect: bool,
    ) -> Result<(), Error>;
    fn l_complete_scope_outcome(
        &mut self,
        outcome: ScopeOutcome<Self::Val, Self::Binding, Self::Discard>,
    ) -> Result<(), Error>;

    fn l_manual_scope_intrinsic(
        &mut self,
        op: LayerIntrinsic,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn l_handle_foreign_build(
        &mut self,
        layer: Value,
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
        impl_rep: Value,
        binding: Self::Binding,
        op: &str,
    ) -> Result<bool, Error>;
}

/// Runs `Layer.provide(layer, body_thunk)` across both static and dynamic layers.
pub fn exec_layer_run<H: LayerHost>(
    host: &mut H,
    layer: Value,
    body_thunk: Value,
    binding: H::Binding,
) -> Result<(), Error> {
    let is_static = match layer_is_static(host.l_heap(), &layer) {
        Ok(b) => b,
        Err(err) => {
            host.l_heap_mut().drop_values(vec![layer, body_thunk])?;
            return Err(err);
        }
    };
    if is_static {
        let id = match host.l_alloc_provider_id() {
            Ok(id) => id,
            Err(err) => {
                host.l_heap_mut().drop_values(vec![layer, body_thunk])?;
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
pub fn install_root<H: LayerHost>(host: &mut H, layer: Value) -> Result<(), Error> {
    if let Err(err) = ensure_layer(host.l_heap(), &layer) {
        host.l_heap_mut().drop_value(layer)?;
        return Err(err);
    }
    let id = match host.l_alloc_provider_id() {
        Ok(id) => id,
        Err(err) => {
            host.l_heap_mut().drop_value(layer)?;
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
    let matched = lookup_layer_service(
        ctx.heap,
        &ctx.providers[&root].layer,
        effect,
        &mut FuelCounter(ctx.fuel),
    )?
    .is_some();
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
    let layer_rep = host.l_providers_mut()[&id].layer.representation();
    let func_rep = {
        let (heap, fuel) = host.l_heap_and_fuel_mut();
        let implementation =
            lookup_layer_service(heap, &layer_rep, effect, &mut FuelCounter(fuel))?
                .expect("selected provider service");
        heap.named_field(implementation, op)?.representation()
    };
    let function = host.l_heap_mut().dup(&func_rep)?;
    host.l_queue_service_invocation(function, binding)
}

/// Invokes operation `op` on already-resolved service implementation value `impl_rep`.
pub fn invoke_service_impl<H: LayerHost>(
    host: &mut H,
    impl_rep: &Value,
    binding: H::Binding,
    op: &str,
) -> Result<(), Error> {
    if host.l_handle_foreign_service_op(impl_rep.representation(), binding, op)? {
        return Ok(());
    }
    let func_rep = host.l_heap().named_field(impl_rep, op)?.representation();
    let function = host.l_heap_mut().dup(&func_rep)?;
    host.l_queue_service_invocation(function, binding)
}

/// Leaves provider `id`, restoring any fiber memo entry and closing its owner scope.
pub fn leave_provider_outcome<H: LayerHost>(
    host: &mut H,
    id: usize,
    outcome: ScopeOutcome<H::Val, H::Binding, H::Discard>,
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
        host.l_heap_mut().drop_value(provider.layer)?;
        return host.l_begin_close_scope_elect(owner, previous, outcome, false);
    }
    host.l_scratch_mut().push(provider.layer);
    host.l_close_extra_owner(owner)?;
    host.l_close_owner_sync(owner)?;
    host.l_set_current_owner(previous);
    let layer = host.l_scratch_mut().pop().expect("provider layer");
    host.l_heap_mut().drop_value(layer)?;
    host.l_complete_scope_outcome(outcome)
}

/// Searches active frames, inherited services, and root provider for `effect`.
pub fn lookup_service_impl<H: LayerHost>(
    host: &mut H,
    effect: &str,
) -> Result<Option<Value>, Error> {
    let mut found_rep = host.l_lookup_frame_service(effect)?;
    if found_rep.is_none() {
        let ctx = host.l_service_lookup_ctx();
        let mut fuel = FuelCounter(ctx.fuel);
        for s in ctx.inherited {
            if let Some(imp) = lookup_layer_service(ctx.heap, s, effect, &mut fuel)? {
                found_rep = Some(imp.representation());
                break;
            }
        }
        if found_rep.is_none()
            && let Some(root) = ctx.root
            && let Some(imp) =
                lookup_layer_service(ctx.heap, &ctx.providers[&root].layer, effect, &mut fuel)?
        {
            found_rep = Some(imp.representation());
        }
    }
    found_rep.map(|rep| host.l_heap_mut().dup(&rep)).transpose()
}
