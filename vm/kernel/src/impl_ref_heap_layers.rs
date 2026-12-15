//! Reference [`Heap`] implementation of [`KernelRuntimeHeap`].

use std::mem;

use flick_core::ir::memory::LayerIntrinsic;
use flick_vm_core::{
    CauseToken, Data, Error, ExitData, Heap, IteratorHandle, IteratorState, LayerData, ObjectId,
    ObjectToken, SeqData, Value,
};
use flick_vm_stdlib::runtime::context::{
    ContextOutcome, eval_pure_context, expect_context_map, merge_context_values, service_tag_key,
};
use flick_vm_stdlib::runtime::coop as std_coop;
use flick_vm_stdlib::runtime::layers as std_layers;
use flick_vm_stdlib::{FuelCounter, primitives};

use crate::impl_ref_heap_cells::{ref_advance_iter, ref_detach_iter};
use crate::kernel_heap_rt::{KernelLayerStep, KernelRuntimeHeap};
use crate::value::{KernelContextOutcome, KernelExitData, KernelSeqKind, KernelSeqNext};

impl KernelRuntimeHeap for Heap {
    fn k_inspect_seq(
        &mut self,
        execution: usize,
        source: &Value,
    ) -> Result<KernelSeqKind<Value>, Error> {
        ref_inspect_seq(self, execution, source)
    }
    fn k_alloc_list_iter(
        &mut self,
        execution: usize,
        backing: Value,
        next: usize,
        end: usize,
    ) -> (Value, Value) {
        let root = self.allocate(Data::Iterator {
            execution,
            state: IteratorState::List { backing, next, end },
        });
        let id = root.object_id().expect("iter id");
        (
            Value::Iterator(IteratorHandle::from_raw(id, execution)),
            root,
        )
    }
    fn k_alloc_gen_iter(&mut self, execution: usize, gen_id: usize) -> (Value, Value) {
        let root = self.allocate(Data::Iterator {
            execution,
            state: IteratorState::Generator { id: gen_id },
        });
        let id = root.object_id().expect("iter id");
        (
            Value::Iterator(IteratorHandle::from_raw(id, execution)),
            root,
        )
    }
    fn k_detach_iter(&mut self, root: &Value, detached: &mut Vec<Value>) -> Option<usize> {
        ref_detach_iter(self, root, detached)
    }
    fn k_advance_iter(
        &mut self,
        execution: usize,
        iter_val: &Value,
    ) -> Result<KernelSeqNext<Value>, Error> {
        ref_advance_iter(self, execution, iter_val)
    }
    fn k_close_iter(&mut self, execution: usize, iter_val: &Value) -> Result<(), Error> {
        let Value::Iterator(h) = iter_val else {
            return Err(Error::ExpectedIterator);
        };
        let old = mem::replace(
            self.iterator_state_mut(execution, &IteratorHandle::from_raw(h.id(), h.execution()))?,
            IteratorState::Exhausted,
        );
        if let IteratorState::List { backing, .. } = old {
            self.drop_value(backing)?;
        }
        Ok(())
    }
    fn k_alloc_recovery_result(
        &mut self,
        execution: usize,
        recovery_id: usize,
        selected: Option<Value>,
    ) -> Value {
        self.allocate(Data::RecoveryResult {
            execution,
            recovery_id,
            selected,
        })
    }
    fn k_recovery_marker(
        &self,
        execution: usize,
        value: &Value,
        id: usize,
        active: bool,
    ) -> Result<Option<Value>, Error> {
        let Value::Object(tok) = value else {
            return Err(Error::ExpectedRecoveryResult);
        };
        let Data::RecoveryResult {
            execution: ex,
            recovery_id,
            selected,
        } = &self.object(tok.id())?.data
        else {
            return Err(Error::ExpectedRecoveryResult);
        };
        if *ex != execution || *recovery_id != id || !active {
            return Err(Error::ForeignRecoveryResult);
        }
        Ok(selected.as_ref().map(Value::representation))
    }
    fn k_alloc_exit(&mut self, ok: bool, payload: Value) -> Value {
        self.allocate(Data::Exit(if ok {
            ExitData::Success(payload)
        } else {
            ExitData::Failure(payload)
        }))
    }
    fn k_extract_exit(&mut self, val: Value) -> Result<KernelExitData<Value>, Error> {
        match std_coop::extract_exit_data(self, val)? {
            ExitData::Success(v) => Ok(KernelExitData::Success(v)),
            ExitData::Failure(v) => Ok(KernelExitData::Failure(v)),
        }
    }
    fn k_alloc_exit_task(&mut self, ok: bool, payload: Value) -> Value {
        self.allocate(Data::ExitTask(if ok {
            ExitData::Success(payload)
        } else {
            ExitData::Failure(payload)
        }))
    }
    fn k_alloc_fiber_handle(&mut self, execution: usize, id: usize) -> Value {
        self.allocate(Data::FiberHandle { execution, id })
    }
    fn k_fiber_id_of(&self, execution: usize, val: &Value) -> Result<usize, Error> {
        let Value::Object(tok) = val else {
            return Err(Error::ExpectedFiber);
        };
        let Data::FiberHandle { execution: ex, id } = &self.object(tok.id())?.data else {
            return Err(Error::ExpectedFiber);
        };
        if *ex != execution {
            return Err(Error::ForeignTask);
        }
        Ok(*id)
    }
    fn k_alloc_deferred(&mut self, execution: usize, id: usize) -> Value {
        self.allocate(Data::Deferred { execution, id })
    }
    fn k_deferred_id_of(&self, execution: usize, val: &Value) -> Result<usize, Error> {
        let Value::Object(tok) = val else {
            return Err(Error::ExpectedDeferred);
        };
        let Data::Deferred { execution: ex, id } = &self.object(tok.id())?.data else {
            return Err(Error::ExpectedDeferred);
        };
        if *ex != execution {
            return Err(Error::ExpectedDeferred);
        }
        Ok(*id)
    }
    fn k_alloc_memo_map(&mut self, execution: usize, id: usize) -> Value {
        self.allocate(Data::MemoMap { execution, id })
    }
    fn k_memo_map_id_of(&self, execution: usize, val: &Value) -> Result<usize, Error> {
        let Value::Object(tok) = val else {
            return Err(Error::ExpectedMemoMap);
        };
        let Data::MemoMap { execution: ex, id } = &self.object(tok.id())?.data else {
            return Err(Error::ExpectedMemoMap);
        };
        if *ex != execution {
            return Err(Error::ExpectedMemoMap);
        }
        Ok(*id)
    }
    fn k_alloc_fiber_group(&mut self, execution: usize, id: usize) -> Value {
        self.allocate(Data::FiberGroup { execution, id })
    }
    fn k_fiber_group_id_of(&self, execution: usize, val: &Value) -> Result<usize, Error> {
        let Value::Object(tok) = val else {
            return Err(Error::ExpectedFiberGroup);
        };
        let Data::FiberGroup { execution: ex, id } = &self.object(tok.id())?.data else {
            return Err(Error::ExpectedFiberGroup);
        };
        if *ex != execution {
            return Err(Error::ExpectedFiberGroup);
        }
        Ok(*id)
    }
    fn k_alloc_continuation(&mut self, execution: usize, id: usize) -> Value {
        self.allocate(Data::Continuation { execution, id })
    }
    fn k_take_dropped_continuations(&mut self, execution: usize) -> Vec<usize> {
        self.take_dropped_continuations(execution)
    }
    fn k_alloc_list(&mut self, items: Vec<Value>) -> Result<Value, Error> {
        self.construct("$list", items)
    }
    fn k_alloc_mask_restore(&mut self, execution: usize, outer_mask: usize) -> Value {
        self.allocate(Data::MaskRestore {
            execution,
            outer_mask,
        })
    }
    fn k_alloc_masked_task(&mut self, target_mask: usize, task: Value) -> Value {
        self.allocate(Data::MaskedTask { target_mask, task })
    }
    fn k_alloc_captured_env(
        &mut self,
        services: Vec<Value>,
        refs: flick_vm_core::StringMap<Value>,
    ) -> Value {
        self.allocate(Data::CapturedEnv { services, refs })
    }
    fn k_captured_env_parts(
        &mut self,
        val: &Value,
    ) -> Result<(Vec<Value>, flick_vm_core::StringMap<Value>), Error> {
        ref_captured_env_parts(self, val)
    }
    fn k_alloc_cached_run_task(&mut self, execution: usize, id: usize) -> Value {
        self.allocate(Data::CachedRunTask { execution, id })
    }
    fn k_alloc_cached_invalidate_task(&mut self, execution: usize, id: usize) -> Value {
        self.allocate(Data::CachedInvalidateTask { execution, id })
    }
    fn k_values_equal(&self, left: &Value, right: &Value, fuel: &mut u64) -> Result<bool, Error> {
        primitives::values_equal(self, left, right, &mut FuelCounter(fuel))
    }
    fn k_duration_sleep_nanos(&self, dur: &Value) -> Result<Option<u64>, Error> {
        primitives::duration_sleep_nanos(self, dur)
    }
    fn k_allocate_duration_nanos(&mut self, nanos: u64) -> Value {
        primitives::allocate_duration_nanos(self, nanos)
    }
    fn k_decode_concurrency(&self, val: &Value) -> Result<usize, Error> {
        let Value::Object(tok) = val else {
            return Ok(1);
        };
        let Data::Tagged { tag, fields, .. } = &self.object(tok.id())?.data else {
            return Ok(1);
        };
        if tag.ends_with(".Sequential") {
            Ok(1)
        } else if tag.ends_with(".Unbounded") {
            Ok(0)
        } else if tag.ends_with(".Bounded") {
            match fields.first() {
                #[expect(clippy::cast_sign_loss, reason = "guard *n > 0 ensures non-negative")]
                Some(Value::Int(n)) if *n > 0 => Ok(*n as usize),
                _ => Ok(1),
            }
        } else {
            Ok(1)
        }
    }
    fn k_extract_fiber_list(
        &self,
        execution: usize,
        list_val: &Value,
    ) -> Result<Vec<usize>, Error> {
        let (backing_id, offset, len) = self.list_view(list_val)?;
        let mut ids = Vec::with_capacity(len);
        for i in offset..offset + len {
            let Data::Tagged { fields, .. } = &self.object(backing_id)?.data else {
                unreachable!("list_view verified tagged list")
            };
            ids.push(self.k_fiber_id_of(execution, &fields[i])?);
        }
        Ok(ids)
    }
    fn k_ensure_layer(&self, layer: &Value) -> Result<(), Error> {
        std_layers::ensure_layer(self, layer)
    }
    fn k_layer_is_static(&self, layer: &Value) -> Result<bool, Error> {
        std_layers::layer_is_static(self, layer)
    }
    fn k_lookup_layer_service(
        &mut self,
        layer: &Value,
        effect: &str,
        fuel: &mut u64,
    ) -> Result<Option<Value>, Error> {
        let rep = std_layers::lookup_layer_service(self, layer, effect, &mut FuelCounter(fuel))?
            .map(Value::representation);
        rep.map(|r| self.dup(&r)).transpose()
    }
    fn k_eval_static_layer_to_context(
        &mut self,
        layer: &Value,
        _fuel: &mut u64,
    ) -> Result<Value, Error> {
        let dup = self.dup(layer)?;
        std_layers::eval_static_layer_to_context(self, dup)
    }
    fn k_layer_build_step(&mut self, layer: &Value) -> Result<KernelLayerStep<Value>, Error> {
        ref_layer_build_step(self, layer)
    }
    fn k_eval_pure_context(
        &mut self,
        op: LayerIntrinsic,
        scratch: &mut Vec<Value>,
    ) -> Result<KernelContextOutcome<Value>, Error> {
        match eval_pure_context(self, op, scratch)? {
            ContextOutcome::Value(v) => Ok(KernelContextOutcome::Value(v)),
            ContextOutcome::Defect(d) => Ok(KernelContextOutcome::Defect(d)),
        }
    }
    fn k_eval_layer_ctor(
        &mut self,
        op: LayerIntrinsic,
        scratch: &mut Vec<Value>,
    ) -> Result<Value, Error> {
        std_layers::eval_layer_ctor(self, op, scratch)
    }
    fn k_expect_context_map(&self, ctx: &Value) -> Result<(), Error> {
        expect_context_map(self, ctx).map(|_| ())
    }
    fn k_service_tag_key(&self, val: &Value) -> Result<String, Error> {
        service_tag_key(self, val).map(ToOwned::to_owned)
    }
    fn k_alloc_context_empty(&mut self) -> Value {
        self.allocate(Data::Context(flick_vm_core::StringMap::new()))
    }
    fn k_alloc_context_entry(&mut self, key: String, val: Value) -> Value {
        let mut map = flick_vm_core::StringMap::new();
        map.insert(key, val);
        self.allocate(Data::Context(map))
    }
    fn k_context_ref_parts(&self, val: &Value) -> Result<(String, Value), Error> {
        let Value::Object(tok) = val else {
            return Err(Error::ExpectedContextRef);
        };
        let Data::ContextRef { key, default_fn } = &self.object(tok.id())?.data else {
            return Err(Error::ExpectedContextRef);
        };
        Ok((key.clone(), default_fn.representation()))
    }
    fn k_named_field(&mut self, val: &Value, name: &str) -> Result<Value, Error> {
        let rep = self.named_field(val, name)?.representation();
        self.dup(&rep)
    }
    fn k_merge_context_values(&mut self, contexts: Vec<Value>) -> Result<Value, Error> {
        merge_context_values(self, contexts)
    }
    fn k_export_val(&self, _cold: &mut Heap, val: &Value) -> Result<Value, Error> {
        Ok(val.representation())
    }
    fn k_import_val(&mut self, _cold: &Heap, val: &Value) -> Result<Value, Error> {
        self.dup(val)
    }
    fn k_export_cause(&self, _cold: &mut Heap, cause: &CauseToken) -> Result<CauseToken, Error> {
        CauseToken::from_cause_value(
            self,
            Value::Object(ObjectToken::from_raw(cause.object_id())),
        )
    }
    fn k_import_cause(&mut self, _cold: &Heap, cause: &CauseToken) -> Result<CauseToken, Error> {
        self.dup_cause(cause)
    }
    fn k_debug_object_id(&self, id: ObjectId) -> ObjectId {
        id
    }
    fn k_ref_heap_opt(&self) -> Option<&Heap> {
        Some(self)
    }
    fn k_ref_heap_mut_opt(&mut self) -> Option<&mut Heap> {
        Some(self)
    }
}

pub(crate) fn ref_inspect_seq(
    heap: &mut Heap,
    execution: usize,
    source: &Value,
) -> Result<KernelSeqKind<Value>, Error> {
    if let Ok((backing_id, _, _)) = heap.list_view(source) {
        let backing = heap.dup(&Value::Object(flick_vm_core::ObjectToken::from_raw(
            backing_id,
        )))?;
        return Ok(KernelSeqKind::ListBacking(backing));
    }
    let Value::Object(tok) = source else {
        return Err(Error::ExpectedSeq);
    };
    let seq_info = match &heap.object(tok.id())?.data {
        Data::Seq(SeqData::FromList(list)) => Ok((Some(list.representation()), None, None)),
        Data::Seq(SeqData::Generator {
            execution: ex,
            code,
            limit,
            ..
        }) => {
            if *ex != execution {
                return Err(Error::ForeignSeq);
            }
            Ok((None, Some(*code), *limit))
        }
        _ => Err(Error::ExpectedSeq),
    }?;
    match seq_info {
        (Some(inner), _, _) => Ok(KernelSeqKind::ListBacking(heap.dup(&inner)?)),
        (None, Some(code), limit) => Ok(KernelSeqKind::Generator { code, limit }),
        _ => unreachable!(),
    }
}

pub(crate) fn ref_layer_build_step(
    heap: &mut Heap,
    layer: &Value,
) -> Result<KernelLayerStep<Value>, Error> {
    enum Raw {
        Static,
        Foreign(usize, u64),
        Dynamic(bool, Value),
        Fresh(Value),
        OrDie(Value),
        Merge(Value, Value),
        MergeAll(Vec<Value>),
    }
    let Value::Object(tok) = layer else {
        return Err(Error::ExpectedLayer);
    };
    let raw = match &heap.object(tok.id())?.data {
        Data::ForeignHandle { execution, host_id } => Raw::Foreign(*execution, *host_id),
        Data::Layer(ld) => match ld {
            LayerData::Succeed { .. } | LayerData::Empty | LayerData::Context(_) => Raw::Static,
            LayerData::Dynamic { memo, build } => Raw::Dynamic(*memo, build.representation()),
            LayerData::Fresh(v) => Raw::Fresh(v.representation()),
            LayerData::OrDie(v) => Raw::OrDie(v.representation()),
            LayerData::Merge { left, right } => {
                Raw::Merge(left.representation(), right.representation())
            }
            LayerData::MergeAll(items) => {
                Raw::MergeAll(items.iter().map(Value::representation).collect())
            }
        },
        _ => return Err(Error::ExpectedLayer),
    };
    Ok(match raw {
        Raw::Static => KernelLayerStep::Static,
        Raw::Foreign(execution, host_id) => KernelLayerStep::ForeignHandle { execution, host_id },
        Raw::Dynamic(m, b) => KernelLayerStep::Dynamic {
            memo: m,
            build: heap.dup(&b)?,
        },
        Raw::Fresh(v) => KernelLayerStep::Fresh(heap.dup(&v)?),
        Raw::OrDie(v) => KernelLayerStep::OrDie(heap.dup(&v)?),
        Raw::Merge(l, r) => KernelLayerStep::Merge {
            left: heap.dup(&l)?,
            right: heap.dup(&r)?,
        },
        Raw::MergeAll(items) => {
            let mut out = Vec::with_capacity(items.len());
            for it in items {
                out.push(heap.dup(&it)?);
            }
            KernelLayerStep::MergeAll(out)
        }
    })
}

pub(crate) fn ref_captured_env_parts(
    heap: &mut Heap,
    val: &Value,
) -> Result<(Vec<Value>, flick_vm_core::StringMap<Value>), Error> {
    let Value::Object(tok) = val else {
        return Err(Error::ExpectedObject);
    };
    let (sv_reps, ref_reps) = {
        let Data::CapturedEnv { services, refs } = &heap.object(tok.id())?.data else {
            return Err(Error::ExpectedObject);
        };
        (
            services
                .iter()
                .map(Value::representation)
                .collect::<Vec<_>>(),
            refs.iter()
                .map(|(k, v)| (k.clone(), v.representation()))
                .collect::<Vec<_>>(),
        )
    };
    let mut sv = Vec::with_capacity(sv_reps.len());
    for s in sv_reps {
        sv.push(heap.dup(&s)?);
    }
    let mut rv = flick_vm_core::StringMap::new();
    for (k, r) in ref_reps {
        rv.insert(k, heap.dup(&r)?);
    }
    Ok((sv, rv))
}
