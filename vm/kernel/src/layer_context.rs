//! Shared `Context.*`, `Context.Reference`, and `LayerIntrinsic` dispatch
//! across Reference and Engine VMs.

use std::collections::BTreeMap;
use std::mem;

use flick_core::ir::memory::LayerIntrinsic;
use flick_vm_core::{Data, DefectSpec, Error, Value};
use flick_vm_stdlib::runtime::context::{
    ContextOutcome, eval_pure_context, expect_context_map, service_tag_key,
};
use flick_vm_stdlib::runtime::coop::MEMO_REF_KEY;
use flick_vm_stdlib::runtime::layers::eval_layer_ctor;

use crate::layer_build::layer_memo_intrinsic;
use crate::layers::{LayerHost, lookup_service_impl};

/// Dispatches `LayerIntrinsic` using operands staged on `l_scratch_mut()`.
pub fn exec_layer_op<H: LayerHost>(
    host: &mut H,
    op: LayerIntrinsic,
    binding: H::Binding,
) -> Result<(), Error> {
    match op {
        LayerIntrinsic::ContextEmpty
        | LayerIntrinsic::ContextMake
        | LayerIntrinsic::ContextAdd
        | LayerIntrinsic::ContextAddOrOmit
        | LayerIntrinsic::ContextGet
        | LayerIntrinsic::ContextGetOption
        | LayerIntrinsic::ContextMerge
        | LayerIntrinsic::ContextMergeAll
        | LayerIntrinsic::ContextPick
        | LayerIntrinsic::ContextOmit
        | LayerIntrinsic::ContextReference => {
            let outcome = {
                let mut scratch = mem::take(host.l_scratch_mut());
                let res = eval_pure_context(host.l_heap_mut(), op, &mut scratch);
                *host.l_scratch_mut() = scratch;
                res?
            };
            match outcome {
                ContextOutcome::Value(out) => host.l_store_value(binding, out),
                ContextOutcome::Defect(spec) => host.l_raise_defect(spec),
            }
        }
        LayerIntrinsic::ContextRead => exec_context_read(host, binding),
        LayerIntrinsic::ContextWithReference => exec_context_with_ref(host, binding),
        LayerIntrinsic::ContextSetFiberRef => exec_context_set_fiber_ref(host, binding),
        LayerIntrinsic::LayerEmpty
        | LayerIntrinsic::LayerSucceedContext
        | LayerIntrinsic::LayerFromBuild
        | LayerIntrinsic::LayerFresh
        | LayerIntrinsic::LayerOrDie
        | LayerIntrinsic::LayerMergeAll => {
            let mut scratch = mem::take(host.l_scratch_mut());
            let res = eval_layer_ctor(host.l_heap_mut(), op, &mut scratch);
            *host.l_scratch_mut() = scratch;
            host.l_store_value(binding, res?)
        }
        LayerIntrinsic::LayerMakeMemoMap
        | LayerIntrinsic::LayerForkMemoMap
        | LayerIntrinsic::LayerCurrentMemoMap
        | LayerIntrinsic::LayerBuild
        | LayerIntrinsic::LayerBuildWithMemoMap => layer_memo_intrinsic(host, op, binding),
        LayerIntrinsic::LayerProvideContext => {
            let task = host.l_scratch_mut().pop().expect("task");
            let ctx = host.l_scratch_mut().pop().expect("context");
            if let Err(err) = expect_context_map(host.l_heap(), &ctx) {
                host.l_heap_mut().drop_values(vec![ctx, task])?;
                return Err(err);
            }
            host.l_await_provide_context(task, ctx, binding)
        }
        LayerIntrinsic::LayerLookupService => {
            let tag_val = host.l_scratch_mut().pop().expect("service tag");
            let key = match service_tag_key(host.l_heap(), &tag_val) {
                Ok(k) => k.to_owned(),
                Err(err) => {
                    host.l_heap_mut().drop_value(tag_val)?;
                    return Err(err);
                }
            };
            host.l_heap_mut().drop_value(tag_val)?;
            if let Some(impl_val) = lookup_service_impl(host, &key)? {
                return host.l_store_value(binding, impl_val);
            }
            if host.l_handle_foreign_lookup_service(key.clone(), binding)? {
                return Ok(());
            }
            host.l_raise_defect(DefectSpec::custom(format!("Service not found: {key}")))
        }
        LayerIntrinsic::OwnerNew
        | LayerIntrinsic::OwnerRun
        | LayerIntrinsic::OwnerClose
        | LayerIntrinsic::EnvCapture
        | LayerIntrinsic::EnvRun => host.l_manual_scope_intrinsic(op, binding),
        LayerIntrinsic::MetricRuntimeFibersStarted => {
            let dropped = mem::take(host.l_scratch_mut());
            host.l_heap_mut().drop_values(dropped)?;
            #[expect(clippy::cast_precision_loss, reason = "fiber count fits exact f64")]
            let count = host.l_runtime_fibers_started() as f64;
            host.l_store_value(binding, Value::Float(count))
        }
    }
}

fn exec_context_read<H: LayerHost>(host: &mut H, binding: H::Binding) -> Result<(), Error> {
    let ref_val = host.l_scratch_mut().pop().expect("context ref");
    let (key, default_rep) = {
        let Value::Object(tok) = &ref_val else {
            host.l_heap_mut().drop_value(ref_val)?;
            return Err(Error::ExpectedContextRef);
        };
        let Data::ContextRef { key, default_fn } = &host.l_heap().object(tok.id())?.data else {
            host.l_heap_mut().drop_value(ref_val)?;
            return Err(Error::ExpectedContextRef);
        };
        (key.clone(), default_fn.representation())
    };
    match lookup_service_impl(host, &key) {
        Ok(Some(bound)) => {
            host.l_heap_mut().drop_value(ref_val)?;
            return host.l_store_value(binding, bound);
        }
        Ok(None) => {}
        Err(err) => {
            host.l_heap_mut().drop_value(ref_val)?;
            return Err(err);
        }
    }
    if let Some(bound) = host.l_fiber_refs().get(&key).map(Value::representation) {
        let dup = host.l_heap_mut().dup(&bound)?;
        host.l_heap_mut().drop_value(ref_val)?;
        return host.l_store_value(binding, dup);
    }
    let default_fn = host.l_heap_mut().dup(&default_rep)?;
    host.l_heap_mut().drop_value(ref_val)?;
    host.l_apply_bind(default_fn, Value::Unit, binding)
}

fn exec_context_set_fiber_ref<H: LayerHost>(
    host: &mut H,
    binding: H::Binding,
) -> Result<(), Error> {
    let val = host.l_scratch_mut().pop().expect("fiber ref val");
    let ref_val = host.l_scratch_mut().pop().expect("context ref");
    let Value::Object(tok) = &ref_val else {
        host.l_heap_mut().drop_values(vec![ref_val, val])?;
        return Err(Error::ExpectedContextRef);
    };
    let Data::ContextRef { key, .. } = &host.l_heap().object(tok.id())?.data else {
        host.l_heap_mut().drop_values(vec![ref_val, val])?;
        return Err(Error::ExpectedContextRef);
    };
    let key = key.clone();
    host.l_heap_mut().drop_value(ref_val)?;
    if let Some(old) = host.l_fiber_refs_mut().insert(key, val) {
        host.l_heap_mut().drop_value(old)?;
    }
    host.l_store_unit(binding)
}

fn exec_context_with_ref<H: LayerHost>(host: &mut H, binding: H::Binding) -> Result<(), Error> {
    let task = host.l_scratch_mut().pop().expect("task");
    let val = host.l_scratch_mut().pop().expect("value");
    let ref_val = host.l_scratch_mut().pop().expect("ref");
    let Value::Object(tok) = &ref_val else {
        host.l_heap_mut().drop_values(vec![ref_val, val, task])?;
        return Err(Error::ExpectedContextRef);
    };
    let Data::ContextRef { key, .. } = &host.l_heap().object(tok.id())?.data else {
        host.l_heap_mut().drop_values(vec![ref_val, val, task])?;
        return Err(Error::ExpectedContextRef);
    };
    let key = key.clone();
    host.l_heap_mut().drop_value(ref_val)?;
    if key.starts_with("flick/Scheduler/")
        || key == MEMO_REF_KEY
        || key == "effect/References/CurrentLogAnnotations"
    {
        let prev = host.l_fiber_refs_mut().insert(key.clone(), val);
        return host.l_await_restore_fiber_ref(task, key, prev, binding);
    }
    let mut map = BTreeMap::new();
    map.insert(key, val);
    let ctx = host.l_heap_mut().allocate(Data::Context(map));
    host.l_await_provide_context(task, ctx, binding)
}
