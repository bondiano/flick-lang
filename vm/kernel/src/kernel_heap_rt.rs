//! Extended [`KernelRuntimeHeap`] supertrait for sequences, iterators,
//! concurrency handles, layers, contexts, and cold boundary marshaling.

use std::collections::BTreeMap;

use flick_core::ir::memory::LayerIntrinsic;
use flick_vm_core::{CauseToken, Error, Heap, ObjectId, Value};

use crate::kernel_heap::KernelHeap;
use crate::value::{KernelContextOutcome, KernelExitData, KernelSeqKind, KernelSeqNext};

/// Decomposed runtime action for evaluating a dynamic/fresh/merge layer node.
#[derive(Clone, Debug)]
pub enum KernelLayerStep<V> {
    Static,
    ForeignHandle { execution: usize, host_id: u64 },
    Dynamic { memo: bool, build: V },
    Fresh(V),
    Merge { left: V, right: V },
    MergeAll(Vec<V>),
    OrDie(V),
}

pub trait KernelRuntimeHeap: KernelHeap {
    fn k_inspect_seq(
        &mut self,
        execution: usize,
        source: &Self::Val,
    ) -> Result<KernelSeqKind<Self::Val>, Error>;
    fn k_alloc_list_iter(
        &mut self,
        execution: usize,
        backing: Self::Val,
        next: usize,
        end: usize,
    ) -> (Self::Val, Self::Val);
    fn k_alloc_gen_iter(&mut self, execution: usize, gen_id: usize) -> (Self::Val, Self::Val);
    fn k_detach_iter(&mut self, root: &Self::Val, detached: &mut Vec<Self::Val>) -> Option<usize>;
    fn k_advance_iter(
        &mut self,
        execution: usize,
        iter_val: &Self::Val,
    ) -> Result<KernelSeqNext<Self::Val>, Error>;
    fn k_close_iter(&mut self, execution: usize, iter_val: &Self::Val) -> Result<(), Error>;

    fn k_alloc_recovery_result(
        &mut self,
        execution: usize,
        recovery_id: usize,
        selected: Option<Self::Val>,
    ) -> Self::Val;
    fn k_recovery_marker(
        &self,
        execution: usize,
        value: &Self::Val,
        id: usize,
        active: bool,
    ) -> Result<Option<Self::Val>, Error>;
    fn k_alloc_exit(&mut self, ok: bool, payload: Self::Val) -> Self::Val;
    fn k_extract_exit(&mut self, val: Self::Val) -> Result<KernelExitData<Self::Val>, Error>;
    fn k_alloc_exit_task(&mut self, ok: bool, payload: Self::Val) -> Self::Val;
    fn k_alloc_fiber_handle(&mut self, execution: usize, id: usize) -> Self::Val;
    fn k_fiber_id_of(&self, execution: usize, val: &Self::Val) -> Result<usize, Error>;
    fn k_alloc_deferred(&mut self, execution: usize, id: usize) -> Self::Val;
    fn k_deferred_id_of(&self, execution: usize, val: &Self::Val) -> Result<usize, Error>;
    fn k_alloc_memo_map(&mut self, execution: usize, id: usize) -> Self::Val;
    fn k_memo_map_id_of(&self, execution: usize, val: &Self::Val) -> Result<usize, Error>;
    fn k_alloc_fiber_group(&mut self, execution: usize, id: usize) -> Self::Val;
    fn k_fiber_group_id_of(&self, execution: usize, val: &Self::Val) -> Result<usize, Error>;
    fn k_alloc_continuation(&mut self, execution: usize, id: usize) -> Self::Val;
    fn k_take_dropped_continuations(&mut self, execution: usize) -> Vec<usize>;
    fn k_alloc_list(&mut self, items: Vec<Self::Val>) -> Result<Self::Val, Error>;
    fn k_alloc_mask_restore(&mut self, execution: usize, outer_mask: usize) -> Self::Val;
    fn k_alloc_masked_task(&mut self, target_mask: usize, task: Self::Val) -> Self::Val;
    fn k_alloc_captured_env(
        &mut self,
        services: Vec<Self::Val>,
        refs: BTreeMap<String, Self::Val>,
    ) -> Self::Val;
    fn k_captured_env_parts(
        &mut self,
        val: &Self::Val,
    ) -> Result<(Vec<Self::Val>, BTreeMap<String, Self::Val>), Error>;
    fn k_alloc_cached_run_task(&mut self, execution: usize, id: usize) -> Self::Val;
    fn k_alloc_cached_invalidate_task(&mut self, execution: usize, id: usize) -> Self::Val;
    fn k_values_equal(
        &self,
        left: &Self::Val,
        right: &Self::Val,
        fuel: &mut u64,
    ) -> Result<bool, Error>;
    fn k_duration_sleep_nanos(&self, dur: &Self::Val) -> Result<Option<u64>, Error>;
    fn k_allocate_duration_nanos(&mut self, nanos: u64) -> Self::Val;
    fn k_decode_concurrency(&self, val: &Self::Val) -> Result<usize, Error>;
    fn k_extract_fiber_list(
        &self,
        execution: usize,
        list_val: &Self::Val,
    ) -> Result<Vec<usize>, Error>;

    // Layers & Context
    fn k_ensure_layer(&self, layer: &Self::Val) -> Result<(), Error>;
    fn k_layer_is_static(&self, layer: &Self::Val) -> Result<bool, Error>;
    fn k_lookup_layer_service(
        &mut self,
        layer: &Self::Val,
        effect: &str,
        fuel: &mut u64,
    ) -> Result<Option<Self::Val>, Error>;
    fn k_eval_static_layer_to_context(
        &mut self,
        layer: &Self::Val,
        fuel: &mut u64,
    ) -> Result<Self::Val, Error>;
    fn k_layer_build_step(
        &mut self,
        layer: &Self::Val,
    ) -> Result<KernelLayerStep<Self::Val>, Error>;
    fn k_eval_pure_context(
        &mut self,
        op: LayerIntrinsic,
        scratch: &mut Vec<Self::Val>,
    ) -> Result<KernelContextOutcome<Self::Val>, Error>;
    fn k_eval_layer_ctor(
        &mut self,
        op: LayerIntrinsic,
        scratch: &mut Vec<Self::Val>,
    ) -> Result<Self::Val, Error>;
    fn k_expect_context_map(&self, ctx: &Self::Val) -> Result<(), Error>;
    fn k_service_tag_key(&self, val: &Self::Val) -> Result<String, Error>;
    fn k_alloc_context_empty(&mut self) -> Self::Val;
    fn k_alloc_context_entry(&mut self, key: String, val: Self::Val) -> Self::Val;
    fn k_context_ref_parts(&self, val: &Self::Val) -> Result<(String, Self::Val), Error>;
    fn k_named_field(&mut self, val: &Self::Val, name: &str) -> Result<Self::Val, Error>;
    fn k_merge_context_values(&mut self, contexts: Vec<Self::Val>) -> Result<Self::Val, Error>;

    // Cold boundary conversion & debug identity
    fn k_export_val(&self, cold: &mut Heap, val: &Self::Val) -> Result<Value, Error>;
    fn k_import_val(&mut self, cold: &Heap, val: &Value) -> Result<Self::Val, Error>;
    fn k_export_cause(&self, cold: &mut Heap, cause: &Self::Cause) -> Result<CauseToken, Error>;
    fn k_import_cause(&mut self, cold: &Heap, cause: &CauseToken) -> Result<Self::Cause, Error>;
    fn k_debug_object_id(&self, id: Self::Id) -> ObjectId;
    fn k_ref_heap_opt(&self) -> Option<&Heap> {
        None
    }
    fn k_ref_heap_mut_opt(&mut self) -> Option<&mut Heap> {
        None
    }
}
