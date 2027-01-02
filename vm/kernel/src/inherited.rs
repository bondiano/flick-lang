//! Operations a fiber has from the handlers around its start: each keeps the
//! place of its handler, so that its arm runs with what is around that one.

use flick_core::types::OpClass;
use flick_vm_core::Error;

use crate::handlers::{
    DispatchOpSpec, HandlerHost, InstalledOperation, PerformSpec, dispatch_handler_operation,
};
use crate::kernel_heap_rt::KernelRuntimeHeap;
use crate::value::KernelValue;

/// How many of the nearest inherited services and operations are out of reach,
/// those between the fiber and the handler whose arm runs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InheritedFrom {
    pub services: usize,
    pub operations: usize,
}

/// Where the handler of an inherited operation is.
#[derive(Clone, Copy, Debug)]
pub struct HandlerPlace {
    pub activation: usize,
    pub owner: usize,
    /// What is around the handler, among what the fiber inherits.
    pub around: InheritedFrom,
}

impl HandlerPlace {
    /// The place for a child started under `nearer`, out of a fiber that reaches
    /// what it inherits from `from` on.
    #[must_use]
    pub const fn in_child(self, from: InheritedFrom, nearer: InheritedFrom) -> Self {
        Self {
            around: InheritedFrom {
                services: self.around.services - from.services + nearer.services,
                operations: self.around.operations - from.operations + nearer.operations,
            },
            ..self
        }
    }
}

/// What [`perform_fallback`] looks through, in the order from the fiber outwards.
pub struct FallbackLookupCtx<'a, H: KernelRuntimeHeap, OpKey, Scalar, Memo> {
    pub heap: &'a mut H,
    pub inherited_services: &'a [H::Val],
    pub inherited_tail_ops: &'a [InstalledOperation<OpKey, H::Val, Scalar, Memo>],
    pub inherited_from: InheritedFrom,
    pub fuel: &'a mut u64,
}

/// The nearest provider of an operation outside the fiber.
enum Inherited<V> {
    Service(V),
    Handler {
        func: V,
        record: bool,
        place: HandlerPlace,
    },
    BadArity {
        expected_dicts: usize,
        expected_args: usize,
    },
}

fn nearest<H: HandlerHost>(
    host: &mut H,
    spec: &PerformSpec<'_, H::Binding>,
) -> Result<Option<Inherited<H::Val>>, Error> {
    let ctx = host.h_fallback_ctx();
    let op = (ctx.inherited_tail_ops.iter())
        .skip(ctx.inherited_from.operations)
        .find(|c| H::h_op_key_matches(&c.key, spec.effect, spec.op_name, spec.op_id))
        .and_then(|op| op.place.map(|place| (op, place)));
    // a service as near as the handler is around it
    let nearer = op.map_or(ctx.inherited_services.len(), |(_, p)| p.around.services);
    let services = &ctx.inherited_services[..nearer];
    for service in services.iter().skip(ctx.inherited_from.services) {
        if let Some(found) = ctx
            .heap
            .k_lookup_layer_service(service, spec.effect, ctx.fuel)?
        {
            return Ok(Some(Inherited::Service(found)));
        }
    }
    Ok(op.map(|(op, place)| {
        if op.dicts == spec.dict_count && op.arity == spec.arg_count {
            Inherited::Handler {
                func: op.function.clone_rep(),
                record: op.record,
                place,
            }
        } else {
            Inherited::BadArity {
                expected_dicts: op.dicts,
                expected_args: op.arity,
            }
        }
    }))
}

/// Performs an operation that no frame of the fiber handles.
pub(crate) fn perform_fallback<H: HandlerHost>(
    host: &mut H,
    spec: &PerformSpec<'_, H::Binding>,
) -> Result<(), Error> {
    let PerformSpec {
        binding,
        effect,
        op_name,
        op_id,
        dict_count,
        arg_count,
        perform_span,
    } = *spec;
    match nearest(host, spec)? {
        Some(Inherited::Service(found)) => {
            let res = host.h_invoke_service_impl(&found, binding, op_name);
            let _ = host.h_drop_val(found);
            return res;
        }
        Some(Inherited::BadArity {
            expected_dicts,
            expected_args,
        }) => {
            return Err(Error::OperationArgumentCount {
                effect: effect.to_owned(),
                op: op_name.to_owned(),
                expected_dicts,
                actual_dicts: dict_count,
                expected_args,
                actual_args: arg_count,
            });
        }
        Some(Inherited::Handler {
            func,
            record,
            place,
        }) => {
            let func = host.h_dup_val(&func)?;
            return dispatch_handler_operation(
                host,
                DispatchOpSpec {
                    at: 0,
                    binding,
                    result_binding: binding,
                    outer_owner: place.owner,
                    class: OpClass::Tail,
                    func,
                    perform_span,
                    memo_slot: None,
                    record,
                    place: Some(place),
                },
            );
        }
        None => {}
    }
    if let Some(root) = host.h_root_with(effect)? {
        return host.h_invoke_provider(root, binding, effect, op_name);
    }
    if host.h_host_fallback(binding, effect, op_name, op_id, dict_count, arg_count)? {
        return Ok(());
    }
    let cost = effect.len().saturating_add(op_name.len()).saturating_add(1);
    *host.h_fuel_mut() = host
        .h_fuel_mut()
        .checked_sub(u64::try_from(cost).unwrap_or(u64::MAX))
        .ok_or(Error::OutOfFuel)?;
    Err(Error::MissingHandler {
        effect: effect.to_owned(),
        op: op_name.to_owned(),
    })
}
