//! Shared effect handler installation, perform dispatch, control cutoff,
//! and abort/tail/control operation invocation across Reference and Engine VMs.

use std::collections::VecDeque;
use std::fmt;
use std::mem;

use flick_core::ir::memory::MemorySpan;
use flick_core::types::OpClass;
use flick_vm_core::{Error, IdMap, Value};

use crate::async_types::Provider;
use crate::evidence::OwnerEvidence;
use crate::kernel_heap::KernelHeap;
use crate::kernel_heap_rt::KernelRuntimeHeap;
use crate::value::{KernelCause, KernelValue};

/// Effect/operation name pair used as [`InstalledOperation::key`] in Reference.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefOpKey {
    pub effect: String,
    pub name: String,
}

/// One installed handler arm inside an active [`Activation`] or inherited fiber
/// tail-operation snapshot.
pub struct InstalledOperation<OpKey, V, Scalar, Memo> {
    pub key: OpKey,
    pub class: OpClass,
    pub dicts: usize,
    pub arity: usize,
    /// Whether a failure of this `tail` operation arrives at the call.
    pub record: bool,
    pub function: V,
    pub scalar_arm: Option<Scalar>,
    pub unit_memo: Option<Memo>,
}

/// Live handler frame state stored in `Machine::activations`.
pub struct Activation<Op, V> {
    pub operations: Vec<Op>,
    pub ret: Option<V>,
    pub errors: Option<V>,
    pub owner: usize,
}

/// Captured delimited frame stack for `OpClass::Tail` resume-at-completion.
pub struct Segment<Frames, B> {
    pub frames: Frames,
    pub owner: usize,
    pub binding: B,
    pub frame_base: usize,
    pub saved_epoch: u64,
    pub arm_epoch: u64,
    pub memo_slot: Option<(usize, usize)>,
    /// As [`InstalledOperation::record`].
    pub record: bool,
}

/// Captured one-shot continuation frames for `OpClass::Control`.
pub struct CapturedContinuation<Frames, B> {
    pub frames: Frames,
    pub owner: usize,
    pub binding: B,
}

/// Slot holding a resumable continuation or `None` after consumption/discontinuation.
pub struct CapturedSlot<Frames, B> {
    pub continuation: Option<CapturedContinuation<Frames, B>>,
    pub perform_span: Option<MemorySpan>,
}

/// Target continuation or return binding completed when an effect arm invocation finishes.
pub enum InvocationEnd<B> {
    Tail(usize),
    Abort(B),
    Control { cont_id: usize, binding: B },
    Caller(B),
}

/// Staged multi-argument curried call into a handler arm or service operation.
pub struct Invocation<V, B> {
    pub callee: Option<V>,
    pub arguments: VecDeque<V>,
    pub end: InvocationEnd<B>,
    pub evidence: Option<OwnerEvidence>,
}

/// Frame/activation/operation index pair recorded on handler lookup.
#[derive(Clone, Copy, Debug)]
pub struct CachedHandlerHit {
    pub frame_index: usize,
    pub activation_id: usize,
    pub op_index: usize,
}

/// Result of scanning frames for an effect operation or service provider.
pub enum PerformLookup<V = Value> {
    Handler(CachedHandlerHit),
    Service(V),
    None,
}

/// Inputs bundled cleanly for [`dispatch_handler_operation`].
pub struct DispatchOpSpec<V, B> {
    pub at: usize,
    pub binding: B,
    pub result_binding: B,
    pub outer_owner: usize,
    pub class: OpClass,
    pub func: V,
    pub perform_span: Option<MemorySpan>,
    pub memo_slot: Option<(usize, usize)>,
    pub record: bool,
}

/// Read-only view of inherited services, tail ops, and root provider needed by
/// [`perform_fallback`].
pub struct FallbackLookupCtx<'a, H: KernelRuntimeHeap, OpKey, Scalar, Memo> {
    pub heap: &'a mut H,
    pub inherited_services: &'a [H::Val],
    pub inherited_tail_ops: &'a [InstalledOperation<OpKey, H::Val, Scalar, Memo>],
    pub fuel: &'a mut u64,
}

/// Prepared handler operation closure plus optional Engine unit-memo slot.
pub struct PreparedArm<V> {
    pub func: V,
    pub memo_slot: Option<(usize, usize)>,
    pub record: bool,
}

/// Bundled operation dispatch specification for [`exec_perform`].
#[derive(Clone, Copy)]
pub struct PerformSpec<'a, B> {
    pub binding: B,
    pub effect: &'a str,
    pub op_name: &'a str,
    pub op_id: Option<usize>,
    pub dict_count: usize,
    pub arg_count: usize,
    pub perform_span: Option<MemorySpan>,
}

/// Map of live handler activations keyed by activation ID.
pub type ActivationMap<OpKey, V, Scalar, Memo> =
    IdMap<Activation<InstalledOperation<OpKey, V, Scalar, Memo>, V>>;

/// Pushes every heap root owned by `activation` into `roots`.
pub fn activation_roots<OpKey, V: KernelValue, Scalar, Memo>(
    activation: Activation<InstalledOperation<OpKey, V, Scalar, Memo>, V>,
    roots: &mut Vec<V>,
) {
    for op in activation.operations {
        op.function.push_roots(roots);
    }
    if let Some(ret) = activation.ret {
        ret.push_roots(roots);
    }
    if let Some(errors) = activation.errors {
        errors.push_roots(roots);
    }
}

/// Trait implemented by Reference and Engine `Machine` types to drive shared
/// handler installation, `perform` dispatch, control cutoffs, and fallback lookup.
pub trait HandlerHost {
    type Id: Copy + Eq + Ord + fmt::Debug;
    type Val: KernelValue<Id = Self::Id>;
    type Cause: KernelCause<Id = Self::Id>;
    type Heap: KernelRuntimeHeap<Id = Self::Id, Val = Self::Val, Cause = Self::Cause>;
    type Binding: Copy;
    type Frames;
    type OpKey;
    type Scalar;
    type Memo;

    fn h_execution(&self) -> usize;
    fn h_heap_mut(&mut self) -> &mut Self::Heap;
    fn h_fuel_mut(&mut self) -> &mut u64;
    fn h_scratch_mut(&mut self) -> &mut Vec<Self::Val>;
    fn h_current_owner(&self) -> usize;
    fn h_set_current_owner(&mut self, owner: usize);
    fn h_current_evidence(&self) -> Option<OwnerEvidence>;
    fn h_handler_epoch(&self) -> u64 {
        0
    }
    fn h_bump_handler_epoch(&mut self) {}
    fn h_handler_identity(&mut self) -> Result<usize, Error>;
    fn h_frames_len(&self) -> usize;
    fn h_split_frames(&mut self, at: usize) -> Self::Frames;
    fn h_transfer_fuel(&mut self, frames: usize) -> Result<(), Error>;
    fn h_drop_val(&mut self, val: Self::Val) -> Result<(), Error>;
    fn h_dup_val(&mut self, val: &Self::Val) -> Result<Self::Val, Error>;

    fn h_activations_mut(
        &mut self,
    ) -> &mut ActivationMap<Self::OpKey, Self::Val, Self::Scalar, Self::Memo>;
    fn h_segments_mut(&mut self) -> &mut IdMap<Segment<Self::Frames, Self::Binding>>;
    fn h_continuations_mut(&mut self) -> &mut IdMap<CapturedSlot<Self::Frames, Self::Binding>>;
    fn h_invocations_mut(&mut self) -> &mut IdMap<Invocation<Self::Val, Self::Binding>>;
    fn h_providers(&self) -> &IdMap<Provider<Self::Val>>;
    fn h_set_ready(&mut self, id: usize);

    fn h_apply_handle(
        &mut self,
        body: Self::Val,
        activation: usize,
        binding: Self::Binding,
    ) -> Result<(), Error>;

    fn h_lookup_perform(
        &mut self,
        effect: &str,
        op: &str,
        op_id: Option<usize>,
    ) -> Result<PerformLookup<Self::Val>, Error>;
    fn h_handle_result_binding(&self, frame_index: usize) -> Self::Binding;
    fn h_hit_op_spec(&self, hit: CachedHandlerHit) -> (usize, usize, OpClass, usize);
    fn h_prepare_matched_arm(
        &mut self,
        hit: CachedHandlerHit,
        class: OpClass,
        dict_count: usize,
        arg_count: usize,
    ) -> Result<PreparedArm<Self::Val>, Error>;
    fn h_is_cutoff_cleanup_frame(&self, frame_index: usize) -> Result<bool, Error>;
    fn h_release_operands(&mut self) -> Result<(), Error>;

    fn h_set_cutoff_discard(&mut self, frames: Self::Frames);
    fn h_set_abort_discard(&mut self, frames: Self::Frames, owner: usize, invocation_id: usize);

    fn h_invoke_service_impl(
        &mut self,
        impl_rep: &Self::Val,
        binding: Self::Binding,
        op: &str,
    ) -> Result<(), Error>;
    fn h_fallback_ctx(
        &mut self,
    ) -> FallbackLookupCtx<'_, Self::Heap, Self::OpKey, Self::Scalar, Self::Memo>;
    fn h_op_key_matches(key: &Self::OpKey, effect: &str, name: &str, op_id: Option<usize>) -> bool;
    fn h_invoke_inherited_tail_op(
        &mut self,
        func: Self::Val,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn h_root_with(&mut self, effect: &str) -> Result<Option<usize>, Error>;
    fn h_invoke_provider(
        &mut self,
        root: usize,
        binding: Self::Binding,
        effect: &str,
        op: &str,
    ) -> Result<(), Error>;
    fn h_host_fallback(
        &mut self,
        binding: Self::Binding,
        effect: &str,
        op_name: &str,
        op_id: Option<usize>,
        dict_count: usize,
        arg_count: usize,
    ) -> Result<bool, Error>;
}

/// Maps an ordered operation list cleanly onto [`exec_handle`].
pub type InstalledOpList<OpKey, V, Scalar, Memo> = Vec<InstalledOperation<OpKey, V, Scalar, Memo>>;

/// Registers an effect handler [`Activation`], bumps handler epoch, and starts
/// evaluating `body`.
pub fn exec_handle<H: HandlerHost>(
    host: &mut H,
    body: H::Val,
    operations: InstalledOpList<H::OpKey, H::Val, H::Scalar, H::Memo>,
    ret: Option<H::Val>,
    errors: Option<H::Val>,
    binding: H::Binding,
) -> Result<(), Error> {
    let activation = Activation {
        operations,
        ret,
        errors,
        owner: host.h_current_owner(),
    };
    let id = match host.h_handler_identity() {
        Ok(id) => id,
        Err(err) => {
            let mut roots = Vec::new();
            body.push_roots(&mut roots);
            activation_roots(activation, &mut roots);
            host.h_heap_mut().k_drop_values(roots)?;
            return Err(err);
        }
    };
    host.h_activations_mut().insert(id, activation);
    host.h_bump_handler_epoch();
    host.h_apply_handle(body, id, binding)
}

/// Dispatches an effect operation staged on `h_scratch_mut()` to the nearest
/// active service provider, handler arm, or host fallback.
pub fn exec_perform<H: HandlerHost>(
    host: &mut H,
    spec: PerformSpec<'_, H::Binding>,
) -> Result<(), Error> {
    let hit = match host.h_lookup_perform(spec.effect, spec.op_name, spec.op_id)? {
        PerformLookup::Service(impl_rep) => {
            let res = host.h_invoke_service_impl(&impl_rep, spec.binding, spec.op_name);
            let _ = host.h_drop_val(impl_rep);
            return res;
        }
        PerformLookup::Handler(hit) => hit,
        PerformLookup::None => {
            return perform_fallback(
                host,
                spec.binding,
                spec.effect,
                spec.op_name,
                spec.op_id,
                spec.dict_count,
                spec.arg_count,
            );
        }
    };
    let result_binding = host.h_handle_result_binding(hit.frame_index);
    let (expected_dicts, expected_args, class, outer_owner) = host.h_hit_op_spec(hit);
    if expected_dicts != spec.dict_count || expected_args != spec.arg_count {
        return Err(Error::OperationArgumentCount {
            effect: spec.effect.to_owned(),
            op: spec.op_name.to_owned(),
            expected_dicts,
            actual_dicts: spec.dict_count,
            expected_args,
            actual_args: spec.arg_count,
        });
    }
    if class == OpClass::Control && maybe_cutoff_control(host, hit.frame_index)? {
        return Ok(());
    }
    let arm = host.h_prepare_matched_arm(hit, class, spec.dict_count, spec.arg_count)?;
    dispatch_handler_operation(
        host,
        DispatchOpSpec {
            at: hit.frame_index,
            binding: spec.binding,
            result_binding,
            outer_owner,
            class,
            func: arm.func,
            perform_span: spec.perform_span,
            memo_slot: arm.memo_slot,
            record: arm.record,
        },
    )
}

fn perform_fallback<H: HandlerHost>(
    host: &mut H,
    binding: H::Binding,
    effect: &str,
    op_name: &str,
    op_id: Option<usize>,
    dict_count: usize,
    arg_count: usize,
) -> Result<(), Error> {
    enum InheritedMatch<V> {
        Service(V),
        TailBadArity {
            expected_dicts: usize,
            expected_args: usize,
        },
        TailFn(V),
        None,
    }
    let found = {
        let ctx = host.h_fallback_ctx();
        let mut service_rep = None;
        for s in ctx.inherited_services {
            if let Some(imp) = ctx.heap.k_lookup_layer_service(s, effect, ctx.fuel)? {
                service_rep = Some(imp);
                break;
            }
        }
        if let Some(rep) = service_rep {
            InheritedMatch::Service(rep)
        } else if let Some(cand) = ctx
            .inherited_tail_ops
            .iter()
            .find(|c| H::h_op_key_matches(&c.key, effect, op_name, op_id))
        {
            if cand.dicts != dict_count || cand.arity != arg_count {
                InheritedMatch::TailBadArity {
                    expected_dicts: cand.dicts,
                    expected_args: cand.arity,
                }
            } else {
                InheritedMatch::TailFn(cand.function.clone_rep())
            }
        } else {
            InheritedMatch::None
        }
    };
    match found {
        InheritedMatch::Service(rep) => {
            let res = host.h_invoke_service_impl(&rep, binding, op_name);
            let _ = host.h_drop_val(rep);
            return res;
        }
        InheritedMatch::TailBadArity {
            expected_dicts,
            expected_args,
        } => {
            return Err(Error::OperationArgumentCount {
                effect: effect.to_owned(),
                op: op_name.to_owned(),
                expected_dicts,
                actual_dicts: dict_count,
                expected_args,
                actual_args: arg_count,
            });
        }
        InheritedMatch::TailFn(rep_fn) => {
            let func = host.h_dup_val(&rep_fn)?;
            return host.h_invoke_inherited_tail_op(func, binding);
        }
        InheritedMatch::None => {}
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

/// Checks if an interruption/cutoff cleanup frame sits between `at` and the top
/// of the stack, unwinding up to that cleanup frame when a `Control` op runs.
pub fn maybe_cutoff_control<H: HandlerHost>(host: &mut H, at: usize) -> Result<bool, Error> {
    let len = host.h_frames_len();
    let mut cutoff_at = None;
    for idx in (at + 1..len).rev() {
        if host.h_is_cutoff_cleanup_frame(idx)? {
            cutoff_at = Some(idx);
            break;
        }
    }
    let Some(idx) = cutoff_at else {
        return Ok(false);
    };
    host.h_release_operands()?;
    host.h_transfer_fuel(len - (idx + 1))?;
    let cleanup_frames = host.h_split_frames(idx + 1);
    host.h_bump_handler_epoch();
    host.h_set_cutoff_discard(cleanup_frames);
    Ok(true)
}

/// Splits frames at `spec.at`, packages segment/continuation/discard state, and
/// stages an [`Invocation`] for `spec.func`.
pub fn dispatch_handler_operation<H: HandlerHost>(
    host: &mut H,
    spec: DispatchOpSpec<H::Val, H::Binding>,
) -> Result<(), Error> {
    let frames_to_transfer = host.h_frames_len() - spec.at;
    if let Err(err) = host.h_transfer_fuel(frames_to_transfer) {
        host.h_drop_val(spec.func)?;
        return Err(err);
    }
    let segment_id = match host.h_handler_identity() {
        Ok(id) => id,
        Err(err) => {
            host.h_drop_val(spec.func)?;
            return Err(err);
        }
    };
    let invocation_id = match host.h_handler_identity() {
        Ok(id) => id,
        Err(err) => {
            host.h_drop_val(spec.func)?;
            return Err(err);
        }
    };
    let saved_epoch = host.h_handler_epoch();
    let captured = host.h_split_frames(spec.at);
    let old_owner = host.h_current_owner();
    host.h_set_current_owner(spec.outer_owner);
    host.h_bump_handler_epoch();
    let arm_epoch = host.h_handler_epoch();

    let mut args: VecDeque<H::Val> = mem::take(host.h_scratch_mut()).into();
    let end = match spec.class {
        OpClass::Tail => {
            host.h_segments_mut().insert(
                segment_id,
                Segment {
                    frames: captured,
                    owner: old_owner,
                    binding: spec.binding,
                    frame_base: spec.at,
                    saved_epoch,
                    arm_epoch,
                    memo_slot: spec.memo_slot,
                    record: spec.record,
                },
            );
            InvocationEnd::Tail(segment_id)
        }
        OpClass::Abort => {
            host.h_set_abort_discard(captured, spec.outer_owner, invocation_id);
            InvocationEnd::Abort(spec.result_binding)
        }
        OpClass::Control => {
            host.h_continuations_mut().insert(
                segment_id,
                CapturedSlot {
                    continuation: Some(CapturedContinuation {
                        frames: captured,
                        owner: old_owner,
                        binding: spec.binding,
                    }),
                    perform_span: spec.perform_span,
                },
            );
            let execution = host.h_execution();
            let cont = host
                .h_heap_mut()
                .k_alloc_continuation(execution, segment_id);
            args.push_back(cont);
            InvocationEnd::Control {
                cont_id: segment_id,
                binding: spec.result_binding,
            }
        }
    };
    let evidence = host.h_current_evidence();
    host.h_invocations_mut().insert(
        invocation_id,
        Invocation {
            callee: Some(spec.func),
            arguments: args,
            end,
            evidence,
        },
    );
    if matches!(spec.class, OpClass::Tail | OpClass::Control) {
        host.h_set_ready(invocation_id);
    }
    Ok(())
}
