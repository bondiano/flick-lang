//! Flat [`FlatHeap`] implementation of [`KernelRuntimeHeap`].

use flick_core::ir::memory::LayerIntrinsic;
use flick_vm_core::flat::cold::{FlatExitData, FlatIteratorState};
use flick_vm_core::flat::ops_kernel_context::FlatContextOutcome;
use flick_vm_core::flat::ops_kernel_layers::FlatLayerStep;
use flick_vm_core::flat::ops_kernel_lazy::{FlatSeqKind, FlatSeqNext};
use flick_vm_core::flat::{
    FieldId, FlatCause, FlatHeap, FlatId, FlatVal, MarshalInState, MarshalOutState, TAG_LIST,
    export_cause, export_value, import_cause, import_value,
};
use flick_vm_core::{CauseToken, Data, Error, Heap, ObjectId, Value};
use flick_vm_stdlib::{FuelCounter, primitives};

use crate::kernel_heap_rt::{KernelLayerStep, KernelRuntimeHeap};
use crate::value::{KernelContextOutcome, KernelExitData, KernelSeqKind, KernelSeqNext};

impl KernelRuntimeHeap for FlatHeap {
    fn k_inspect_seq(
        &mut self,
        execution: usize,
        source: &FlatVal,
    ) -> Result<KernelSeqKind<FlatVal>, Error> {
        Ok(match self.inspect_seq(execution, *source)? {
            FlatSeqKind::ListBacking(v) => KernelSeqKind::ListBacking(v),
            FlatSeqKind::Generator { code, limit } => KernelSeqKind::Generator { code, limit },
        })
    }
    fn k_alloc_list_iter(
        &mut self,
        execution: usize,
        backing: FlatVal,
        next: usize,
        end: usize,
    ) -> (FlatVal, FlatVal) {
        let (_, v) = self.alloc_iter(execution, FlatIteratorState::List { backing, next, end });
        let handle = self.dup(v).expect("dup iter");
        (handle, v)
    }
    fn k_alloc_gen_iter(&mut self, execution: usize, gen_id: usize) -> (FlatVal, FlatVal) {
        let (_, v) = self.alloc_iter(execution, FlatIteratorState::Generator { id: gen_id });
        let handle = self.dup(v).expect("dup iter");
        (handle, v)
    }
    fn k_detach_iter(&mut self, root: &FlatVal, _detached: &mut Vec<FlatVal>) -> Option<usize> {
        self.detach_iter(*root)
    }
    fn k_advance_iter(
        &mut self,
        execution: usize,
        iter_val: &FlatVal,
    ) -> Result<KernelSeqNext<FlatVal>, Error> {
        Ok(match self.advance_iter(execution, *iter_val)? {
            FlatSeqNext::Element(v) => KernelSeqNext::Element(v),
            FlatSeqNext::Exhausted => KernelSeqNext::Exhausted,
            FlatSeqNext::DriveGenerator(id) => KernelSeqNext::DriveGenerator(id),
        })
    }
    fn k_close_iter(&mut self, execution: usize, iter_val: &FlatVal) -> Result<(), Error> {
        self.close_iter(execution, *iter_val)
    }
    fn k_alloc_recovery_result(
        &mut self,
        execution: usize,
        recovery_id: usize,
        selected: Option<FlatVal>,
    ) -> FlatVal {
        self.alloc_recovery_result(execution, recovery_id, selected)
    }
    fn k_recovery_marker(
        &self,
        execution: usize,
        value: &FlatVal,
        id: usize,
        active: bool,
    ) -> Result<Option<FlatVal>, Error> {
        self.recovery_marker(execution, *value, id, active)
    }
    fn k_alloc_exit(&mut self, ok: bool, payload: FlatVal) -> FlatVal {
        let ex = if ok {
            FlatExitData::Success(payload)
        } else {
            FlatExitData::Failure(payload)
        };
        self.alloc_exit(ex)
    }
    fn k_extract_exit(&mut self, val: FlatVal) -> Result<KernelExitData<FlatVal>, Error> {
        Ok(match self.extract_exit(val)? {
            FlatExitData::Success(v) => KernelExitData::Success(v),
            FlatExitData::Failure(v) => KernelExitData::Failure(v),
        })
    }
    fn k_alloc_exit_task(&mut self, ok: bool, payload: FlatVal) -> FlatVal {
        self.alloc_exit_task(ok, payload)
    }
    fn k_alloc_fiber_handle(&mut self, execution: usize, id: usize) -> FlatVal {
        self.alloc_cold_leaf(Data::FiberHandle { execution, id })
    }
    fn k_fiber_id_of(&self, execution: usize, val: &FlatVal) -> Result<usize, Error> {
        self.leaf_id_of(
            *val,
            || Error::ExpectedFiber,
            |d| match d {
                Data::FiberHandle { execution: ex, id } if *ex == execution => Some(*id),
                _ => None,
            },
        )
    }
    fn k_alloc_deferred(&mut self, execution: usize, id: usize) -> FlatVal {
        self.alloc_cold_leaf(Data::Deferred { execution, id })
    }
    fn k_deferred_id_of(&self, execution: usize, val: &FlatVal) -> Result<usize, Error> {
        self.leaf_id_of(
            *val,
            || Error::ExpectedDeferred,
            |d| match d {
                Data::Deferred { execution: ex, id } if *ex == execution => Some(*id),
                _ => None,
            },
        )
    }
    fn k_alloc_memo_map(&mut self, execution: usize, id: usize) -> FlatVal {
        self.alloc_cold_leaf(Data::MemoMap { execution, id })
    }
    fn k_memo_map_id_of(&self, execution: usize, val: &FlatVal) -> Result<usize, Error> {
        self.leaf_id_of(
            *val,
            || Error::ExpectedMemoMap,
            |d| match d {
                Data::MemoMap { execution: ex, id } if *ex == execution => Some(*id),
                _ => None,
            },
        )
    }
    fn k_alloc_fiber_group(&mut self, execution: usize, id: usize) -> FlatVal {
        self.alloc_cold_leaf(Data::FiberGroup { execution, id })
    }
    fn k_fiber_group_id_of(&self, execution: usize, val: &FlatVal) -> Result<usize, Error> {
        self.leaf_id_of(
            *val,
            || Error::ExpectedFiberGroup,
            |d| match d {
                Data::FiberGroup { execution: ex, id } if *ex == execution => Some(*id),
                _ => None,
            },
        )
    }
    fn k_alloc_continuation(&mut self, execution: usize, id: usize) -> FlatVal {
        self.alloc_cold_leaf(Data::Continuation { execution, id })
    }
    fn k_take_dropped_continuations(&mut self, execution: usize) -> Vec<usize> {
        self.take_dropped_continuations(execution)
    }
    fn k_alloc_list(&mut self, items: Vec<FlatVal>) -> Result<FlatVal, Error> {
        Ok(self.construct_tagged(TAG_LIST, items.len(), &items))
    }
    fn k_alloc_mask_restore(&mut self, execution: usize, outer_mask: usize) -> FlatVal {
        self.alloc_cold_leaf(Data::MaskRestore {
            execution,
            outer_mask,
        })
    }
    fn k_alloc_masked_task(&mut self, target_mask: usize, task: FlatVal) -> FlatVal {
        self.alloc_masked_task(target_mask, task)
    }
    fn k_alloc_captured_env(
        &mut self,
        services: Vec<FlatVal>,
        refs: flick_vm_core::StringMap<FlatVal>,
    ) -> FlatVal {
        self.alloc_captured_env(services, refs)
    }
    fn k_captured_env_parts(
        &mut self,
        val: &FlatVal,
    ) -> Result<(Vec<FlatVal>, flick_vm_core::StringMap<FlatVal>), Error> {
        self.captured_env_parts(*val)
    }
    fn k_alloc_cached_run_task(&mut self, execution: usize, id: usize) -> FlatVal {
        self.alloc_cold_leaf(Data::CachedRunTask { execution, id })
    }
    fn k_alloc_cached_invalidate_task(&mut self, execution: usize, id: usize) -> FlatVal {
        self.alloc_cold_leaf(Data::CachedInvalidateTask { execution, id })
    }
    fn k_values_equal(
        &self,
        left: &FlatVal,
        right: &FlatVal,
        fuel: &mut u64,
    ) -> Result<bool, Error> {
        if *left == *right && !left.is_ptr() && !left.is_unboxed_float() {
            if *fuel == 0 {
                return Err(Error::OutOfFuel);
            }
            *fuel -= 1;
            return Ok(true);
        }
        let mut cold = Heap::new();
        let mut st = MarshalOutState::default();
        let l = export_value(self, &mut cold, *left, &mut st)?;
        let r = export_value(self, &mut cold, *right, &mut st)?;
        let eq = primitives::values_equal(&cold, &l, &r, &mut FuelCounter(fuel));
        cold.drop_values(vec![l, r])?;
        cold.finish()?;
        eq
    }
    fn k_duration_sleep_nanos(&self, dur: &FlatVal) -> Result<Option<u64>, Error> {
        let mut cold = Heap::new();
        let mut st = MarshalOutState::default();
        let cv = export_value(self, &mut cold, *dur, &mut st)?;
        let res = primitives::duration_sleep_nanos(&cold, &cv);
        cold.drop_value(cv)?;
        cold.finish()?;
        res
    }
    fn k_allocate_duration_nanos(&mut self, nanos: u64) -> FlatVal {
        let mut cold = Heap::new();
        let dv = primitives::allocate_duration_nanos(&mut cold, nanos);
        let mut st = MarshalInState::default();
        let fv = import_value(&cold, self, &dv, &mut st).expect("duration import");
        let _ = cold.drop_value(dv);
        let _ = cold.finish();
        fv
    }
    fn k_decode_concurrency(&self, val: &FlatVal) -> Result<usize, Error> {
        self.decode_concurrency(*val)
    }
    fn k_extract_fiber_list(
        &self,
        execution: usize,
        list_val: &FlatVal,
    ) -> Result<Vec<usize>, Error> {
        self.extract_fiber_list(execution, *list_val)
    }
    fn k_ensure_layer(&self, layer: &FlatVal) -> Result<(), Error> {
        self.ensure_layer(*layer)
    }
    fn k_layer_is_static(&self, layer: &FlatVal) -> Result<bool, Error> {
        self.layer_is_static(*layer)
    }
    fn k_lookup_layer_service(
        &mut self,
        layer: &FlatVal,
        effect: &str,
        fuel: &mut u64,
    ) -> Result<Option<FlatVal>, Error> {
        self.lookup_layer_service(*layer, effect, fuel)
    }
    fn k_eval_static_layer_to_context(
        &mut self,
        layer: &FlatVal,
        fuel: &mut u64,
    ) -> Result<FlatVal, Error> {
        let dup = self.dup(*layer)?;
        self.eval_static_layer_to_context(dup, fuel)
    }
    fn k_layer_build_step(&mut self, layer: &FlatVal) -> Result<KernelLayerStep<FlatVal>, Error> {
        Ok(match self.layer_build_step(*layer)? {
            FlatLayerStep::Static => KernelLayerStep::Static,
            FlatLayerStep::ForeignHandle { execution, host_id } => {
                KernelLayerStep::ForeignHandle { execution, host_id }
            }
            FlatLayerStep::Dynamic { memo, build } => KernelLayerStep::Dynamic { memo, build },
            FlatLayerStep::Fresh(v) => KernelLayerStep::Fresh(v),
            FlatLayerStep::Merge { left, right } => KernelLayerStep::Merge { left, right },
            FlatLayerStep::MergeAll(items) => KernelLayerStep::MergeAll(items),
            FlatLayerStep::OrDie(v) => KernelLayerStep::OrDie(v),
        })
    }
    fn k_eval_pure_context(
        &mut self,
        op: LayerIntrinsic,
        scratch: &mut Vec<FlatVal>,
    ) -> Result<KernelContextOutcome<FlatVal>, Error> {
        Ok(match self.eval_pure_context(op, scratch)? {
            FlatContextOutcome::Value(v) => KernelContextOutcome::Value(v),
            FlatContextOutcome::Defect(d) => KernelContextOutcome::Defect(d),
        })
    }
    fn k_eval_layer_ctor(
        &mut self,
        op: LayerIntrinsic,
        scratch: &mut Vec<FlatVal>,
    ) -> Result<FlatVal, Error> {
        self.eval_layer_ctor(op, scratch)
    }
    fn k_expect_context_map(&self, ctx: &FlatVal) -> Result<(), Error> {
        self.expect_context_map(*ctx)
    }
    fn k_service_tag_key(&self, val: &FlatVal) -> Result<String, Error> {
        self.service_tag_key(*val)
    }
    fn k_alloc_context_empty(&mut self) -> FlatVal {
        self.alloc_context(flick_vm_core::StringMap::new())
    }
    fn k_alloc_context_entry(&mut self, key: String, val: FlatVal) -> FlatVal {
        let mut map = flick_vm_core::StringMap::new();
        map.insert(key, val);
        self.alloc_context(map)
    }
    fn k_context_ref_parts(&self, val: &FlatVal) -> Result<(String, FlatVal), Error> {
        self.context_ref_parts(*val)
    }
    fn k_named_field(&mut self, val: &FlatVal, name: &str) -> Result<FlatVal, Error> {
        self.record_field_by_id(*val, FieldId::intern(name), None)
    }
    fn k_merge_context_values(&mut self, contexts: Vec<FlatVal>) -> Result<FlatVal, Error> {
        self.merge_context_values(contexts)
    }
    fn k_export_val(&self, cold: &mut Heap, val: &FlatVal) -> Result<Value, Error> {
        let mut st = MarshalOutState::default();
        export_value(self, cold, *val, &mut st)
    }
    fn k_import_val(&mut self, cold: &Heap, val: &Value) -> Result<FlatVal, Error> {
        let mut st = MarshalInState::default();
        import_value(cold, self, val, &mut st)
    }
    fn k_export_cause(&self, cold: &mut Heap, cause: &FlatCause) -> Result<CauseToken, Error> {
        let mut st = MarshalOutState::default();
        export_cause(self, cold, cause, &mut st)
    }
    fn k_import_cause(&mut self, cold: &Heap, cause: &CauseToken) -> Result<FlatCause, Error> {
        let mut st = MarshalInState::default();
        import_cause(cold, self, cause, &mut st)
    }
    fn k_debug_object_id(&self, id: FlatId) -> ObjectId {
        self.debug_object_id(id)
    }
}
