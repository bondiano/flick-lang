//! Explicit owned handler activations, parked frames and metered transfers.

use flick_core::ir::memory::{HandlerEffect, MemorySpan};
use flick_core::types::OpClass;
use flick_vm_core::CauseToken;
use flick_vm_kernel::async_ends as kernel_async_ends;
use flick_vm_kernel::continuations::{
    self as kernel_continuations, ApplyContinuationSpec, ContinuationHost,
};
use flick_vm_kernel::handlers::{
    self as kernel_handlers, CachedHandlerHit, FallbackLookupCtx, HandlerHost, PerformLookup,
    PerformSpec, PreparedArm, RefOpKey,
};
use flick_vm_kernel::unwind::{self as kernel_unwind, UnwindHost};

use super::{
    Activation, BracketOutcome, CapturedContinuation, CapturedSlot, Destination, Discard, Error,
    Exit, Frame, GeneratorRun, Heap, InstalledOperation, Invocation, InvocationEnd,
    LayerBuildFinishArgs, Local, LoopContinueState, Machine, ObjectId, Operation, OwnerEvidence,
    Provider, ScopeOutcome, Segment, TransferNext, Value, iter, mem,
};

impl HandlerHost for Machine<'_, '_> {
    type Id = ObjectId;
    type Val = Value;
    type Cause = CauseToken;
    type Heap = Heap;
    type Binding = Local;
    type Frames = Vec<Frame>;
    type OpKey = RefOpKey;
    type Scalar = ();
    type Memo = ();

    fn h_execution(&self) -> usize {
        self.execution
    }

    fn h_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn h_fuel_mut(&mut self) -> &mut u64 {
        &mut self.fuel
    }

    fn h_scratch_mut(&mut self) -> &mut Vec<Value> {
        &mut self.scratch
    }

    fn h_current_owner(&self) -> usize {
        self.current_owner
    }

    fn h_set_current_owner(&mut self, owner: usize) {
        self.current_owner = owner;
    }

    fn h_current_evidence(&self) -> Option<OwnerEvidence> {
        self.current_evidence
    }

    fn h_handler_identity(&mut self) -> Result<usize, Error> {
        self.handler_identity()
    }

    fn h_frames_len(&self) -> usize {
        self.frames.len()
    }

    fn h_split_frames(&mut self, at: usize) -> Vec<Frame> {
        self.frames.split_off(at)
    }

    fn h_transfer_fuel(&mut self, frames: usize) -> Result<(), Error> {
        self.transfer_fuel(frames)
    }

    fn h_drop_val(&mut self, val: Value) -> Result<(), Error> {
        self.heap.drop_value(val)
    }

    fn h_dup_val(&mut self, val: &Value) -> Result<Value, Error> {
        self.heap.dup(&val.representation())
    }

    fn h_activations_mut(&mut self) -> &mut flick_vm_core::IdMap<Activation> {
        &mut self.activations
    }

    fn h_segments_mut(&mut self) -> &mut flick_vm_core::IdMap<Segment> {
        &mut self.segments
    }

    fn h_continuations_mut(&mut self) -> &mut flick_vm_core::IdMap<CapturedSlot> {
        &mut self.continuations
    }

    fn h_invocations_mut(&mut self) -> &mut flick_vm_core::IdMap<Invocation> {
        &mut self.invocations
    }

    fn h_providers(&self) -> &flick_vm_core::IdMap<Provider> {
        &self.providers
    }

    fn h_set_ready(&mut self, id: usize) {
        self.ready = Some(id);
    }

    fn h_apply_handle(
        &mut self,
        body: Value,
        activation: usize,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.push(body);
        self.scratch.push(Value::Unit);
        self.apply(Destination::Handle {
            activation,
            binding,
        })
    }

    fn h_lookup_perform(
        &mut self,
        effect: &str,
        op: &str,
        _op_id: Option<usize>,
    ) -> Result<PerformLookup, Error> {
        for at in (0..self.frames.len()).rev() {
            if let Some(impl_rep) = Self::find_dest_service(
                self.heap,
                &self.frames[at].destination,
                &self.providers,
                effect,
                &mut self.fuel,
            )? {
                return Ok(PerformLookup::Service(self.heap.dup(&impl_rep)?));
            }
            if let Destination::Handle { activation, .. } = self.frames[at].destination {
                let handler = &self.activations[&activation];
                if let Some(op_index) = handler
                    .operations
                    .iter()
                    .position(|cand| cand.key.effect == effect && cand.key.name == op)
                {
                    return Ok(PerformLookup::Handler(CachedHandlerHit {
                        frame_index: at,
                        activation_id: activation,
                        op_index,
                    }));
                }
            }
        }
        Ok(PerformLookup::None)
    }

    fn h_handle_result_binding(&self, frame_index: usize) -> Local {
        let Destination::Handle { binding, .. } = self.frames[frame_index].destination else {
            unreachable!("handler hit must point at Destination::Handle");
        };
        binding
    }

    fn h_hit_op_spec(&self, hit: CachedHandlerHit) -> (usize, usize, OpClass, usize) {
        let handler = &self.activations[&hit.activation_id];
        let op = &handler.operations[hit.op_index];
        (op.dicts, op.arity, op.class, handler.owner)
    }

    fn h_prepare_matched_arm(
        &mut self,
        hit: CachedHandlerHit,
        _class: OpClass,
        _dict_count: usize,
        _arg_count: usize,
    ) -> Result<PreparedArm<Value>, Error> {
        let rep = self.activations[&hit.activation_id].operations[hit.op_index]
            .function
            .representation();
        Ok(PreparedArm {
            func: self.heap.dup(&rep)?,
            memo_slot: None,
        })
    }

    fn h_is_cutoff_cleanup_frame(&self, frame_index: usize) -> Result<bool, Error> {
        self.is_cutoff_cleanup_destination(&self.frames[frame_index].destination)
    }

    fn h_release_operands(&mut self) -> Result<(), Error> {
        self.release_operands()
    }

    fn h_set_cutoff_discard(&mut self, frames: Vec<Frame>) {
        self.discard = Some(Discard {
            frames,
            owner: Some(self.current_owner),
            next: TransferNext::FinishCutoff,
            aborted: true,
        });
    }

    fn h_set_abort_discard(&mut self, frames: Vec<Frame>, owner: usize, invocation_id: usize) {
        self.discard = Some(Discard {
            frames,
            owner: Some(owner),
            next: TransferNext::Invoke(invocation_id),
            aborted: true,
        });
    }

    fn h_invoke_service_impl(
        &mut self,
        impl_rep: &Value,
        binding: Local,
        op: &str,
    ) -> Result<(), Error> {
        self.invoke_service_impl(impl_rep, binding, op)
    }

    fn h_fallback_ctx(&mut self) -> FallbackLookupCtx<'_, Heap, RefOpKey, (), ()> {
        FallbackLookupCtx {
            heap: self.heap,
            inherited_services: &self.inherited_services,
            inherited_tail_ops: &self.inherited_tail_ops,
            fuel: &mut self.fuel,
        }
    }

    fn h_op_key_matches(key: &RefOpKey, effect: &str, name: &str, _op_id: Option<usize>) -> bool {
        key.effect == effect && key.name == name
    }

    fn h_invoke_inherited_tail_op(&mut self, func: Value, binding: Local) -> Result<(), Error> {
        self.scratch.insert(0, func);
        self.apply(Destination::Bind(binding))
    }

    fn h_root_with(&mut self, effect: &str) -> Result<Option<usize>, Error> {
        self.root_with(effect)
    }

    fn h_invoke_provider(
        &mut self,
        root: usize,
        binding: Local,
        effect: &str,
        op: &str,
    ) -> Result<(), Error> {
        self.invoke_provider(root, binding, effect, op)
    }

    fn h_host_fallback(
        &mut self,
        binding: Local,
        effect: &str,
        op_name: &str,
        _op_id: Option<usize>,
        _dict_count: usize,
        _arg_count: usize,
    ) -> Result<bool, Error> {
        if self.foreign.bridge_opened {
            self.foreign_perform_service(binding, effect, op_name)?;
            return Ok(true);
        }
        Ok(false)
    }
}

impl ContinuationHost for Machine<'_, '_> {
    type Id = ObjectId;
    type Val = Value;
    type Cause = CauseToken;
    type Heap = Heap;
    type Binding = Local;
    type Frames = Vec<Frame>;
    type End = Destination;
    type OpKey = RefOpKey;
    type Scalar = ();
    type Memo = ();

    fn c_execution(&self) -> usize {
        self.execution
    }

    fn c_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn c_current_owner(&self) -> usize {
        self.current_owner
    }

    fn c_set_current_owner(&mut self, owner: usize) {
        self.current_owner = owner;
    }

    fn c_set_current_evidence(&mut self, ev: Option<OwnerEvidence>) {
        self.current_evidence = ev;
    }

    fn c_restore_evidence(&mut self) {
        self.restore_evidence();
    }

    fn c_frames_len(&self) -> usize {
        self.frames.len()
    }

    fn c_frames_count(frames: &Vec<Frame>) -> usize {
        frames.len()
    }

    fn c_restore_frames(&mut self, frames: Vec<Frame>) {
        self.frames.extend(frames);
    }

    fn c_drain_captured_roots(&mut self, frames: Vec<Frame>, roots: &mut Vec<Value>) {
        for frame in frames {
            self.drain_frame_roots(frame, roots);
        }
    }

    fn c_drain_end_roots(&mut self, dest: Destination, roots: &mut Vec<Value>) {
        self.drain_destination_roots(dest, roots);
    }

    fn c_set_last_defect_span(&mut self, _span: Option<MemorySpan>) {}

    fn c_handler_epoch(&self) -> u64 {
        0
    }

    fn c_set_handler_epoch(&mut self, _epoch: u64) {}

    fn c_bump_handler_epoch(&mut self) {}

    fn c_transfer_fuel(&mut self, frames: usize) -> Result<(), Error> {
        self.transfer_fuel(frames)
    }

    fn c_check_stack_depth(&self, extra_frames: usize) -> Result<(), Error> {
        self.check_stack_depth(extra_frames)
    }

    fn c_drop_val(&mut self, val: Value) -> Result<(), Error> {
        self.heap.drop_value(val)
    }

    fn c_store_val(&mut self, binding: Local, val: Value) -> Result<(), Error> {
        self.store(binding, val)
    }

    fn c_take_pending(&mut self) -> Option<Value> {
        self.pending.take()
    }

    fn c_set_pending(&mut self, val: Option<Value>) {
        self.pending = val;
    }

    fn c_take_pending_handler(&mut self) -> Option<Value> {
        self.pending_handler.take()
    }

    fn c_set_pending_handler(&mut self, val: Option<Value>) {
        self.pending_handler = val;
    }

    fn c_take_failure_clear_elected(&mut self) -> Option<CauseToken> {
        let cause = self.failure.take();
        self.failure_elected = false;
        cause
    }

    fn c_activations_mut(&mut self) -> &mut flick_vm_core::IdMap<Activation> {
        &mut self.activations
    }

    fn c_segments_mut(&mut self) -> &mut flick_vm_core::IdMap<Segment> {
        &mut self.segments
    }

    fn c_continuations_mut(&mut self) -> &mut flick_vm_core::IdMap<CapturedSlot> {
        &mut self.continuations
    }

    fn c_invocations_mut(&mut self) -> &mut flick_vm_core::IdMap<Invocation> {
        &mut self.invocations
    }

    fn c_apply_invocation_step(
        &mut self,
        callee: Value,
        arg: Value,
        id: usize,
    ) -> Result<(), Error> {
        self.scratch.extend([callee, arg]);
        self.apply(Destination::Invocation(id))
    }

    fn c_apply_discontinue(
        &mut self,
        callee: Value,
        arg: Value,
        cont_id: usize,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([callee, arg]);
        self.apply(Destination::Discontinue { cont_id, binding })
    }

    fn c_apply_handler_return(
        &mut self,
        ret: Value,
        value: Value,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([ret, value]);
        self.apply(Destination::Bind(binding))
    }

    fn c_record_tail_unit_memo(&mut self, _slot: Option<(usize, usize)>, _value: &Value) {}

    fn c_should_skip_interrupted_handler(&mut self) -> Result<bool, Error> {
        Ok(false)
    }

    fn c_begin_recovery(&mut self, binding: Local) -> Result<(), Error> {
        self.begin_recovery(binding)
    }

    fn c_end_is_store(dest: &Destination) -> Option<Local> {
        let Destination::Bind(binding) = dest else {
            return None;
        };
        Some(*binding)
    }

    fn c_pop_tail_resume_binding(&mut self, cont_id: usize, binding: Local) -> Option<Local> {
        let top = self.frames.last()?;
        if top.block.resolve(self.program).is_ok_and(|blk| {
            top.at == blk.instructions.len()
                && matches!(blk.exit, Exit::Return(ret) if ret == binding)
        }) && top.locals.is_empty()
            && top.vars.is_empty()
            && top.iterators.is_empty()
            && top.recovery_id.is_none()
            && (matches!(top.destination, Destination::Bind(_))
                || matches!(top.destination, Destination::Discontinue { cont_id: c, .. } if c == cont_id))
        {
            let popped = self.frames.pop().expect("tail-resume frame");
            match popped.destination {
                Destination::Bind(outer) | Destination::Discontinue { binding: outer, .. } => {
                    Some(outer)
                }
                _ => unreachable!("matched tail-resume destination"),
            }
        } else {
            None
        }
    }

    fn c_retarget_handle_binding(captured: &mut CapturedContinuation, target_binding: Local) {
        if let Some(bottom) = captured.frames.first_mut()
            && let Destination::Handle {
                binding: handle_binding,
                ..
            } = &mut bottom.destination
        {
            *handle_binding = target_binding;
        }
    }

    fn c_set_discontinue_discard(&mut self, frames: Vec<Frame>, binding: Local, value: Value) {
        self.discard = Some(Discard {
            frames,
            owner: Some(self.current_owner),
            next: TransferNext::DeliverValue { binding, value },
            aborted: true,
        });
    }

    fn c_set_resume_failure_discard(&mut self, frames: Vec<Frame>, cause: Option<CauseToken>) {
        self.discard = Some(Discard {
            frames,
            owner: Some(self.current_owner),
            next: TransferNext::ResumeRunning {
                saved_failure: cause,
                propagate_exit: true,
            },
            aborted: true,
        });
    }

    fn c_take_discard_roots(&mut self, roots: &mut Vec<Value>) {
        if let Some(discard) = self.discard.take() {
            self.drain_discard_roots(discard, roots);
        }
    }
}

impl Machine<'_, '_> {
    pub(super) fn handler_operation(
        &mut self,
        binding: Local,
        operation: &Operation,
    ) -> Result<bool, Error> {
        match operation {
            Operation::ServiceTag(key) => {
                let value = self.heap.service_tag(key)?;
                self.store(binding, value)?;
            }
            Operation::Handle {
                body,
                effects,
                ret,
                errors,
            } => self.install_handler(binding, *body, effects, *ret, *errors)?,
            Operation::Perform {
                effect,
                op,
                dicts,
                args,
            } => self.perform_handler(binding, effect, op, dicts, args)?,
            _ => return Ok(false),
        }
        Ok(true)
    }

    pub(super) fn handler_identity(&mut self) -> Result<usize, Error> {
        let id = self.next_handler;
        self.next_handler = id.checked_add(1).ok_or(Error::HandlerIdentityOverflow)?;
        Ok(id)
    }

    pub(super) fn transfer_fuel(&mut self, frames: usize) -> Result<(), Error> {
        let amount = u64::try_from(frames).map_err(|_| Error::OutOfFuel)?;
        self.fuel = self.fuel.checked_sub(amount).ok_or(Error::OutOfFuel)?;
        Ok(())
    }

    pub(super) fn install_handler(
        &mut self,
        binding: Local,
        body: Local,
        effects: &[HandlerEffect],
        ret: Option<Local>,
        errors: Option<Local>,
    ) -> Result<(), Error> {
        self.stage(
            iter::once(body)
                .chain(
                    effects
                        .iter()
                        .flat_map(|e| e.operations.iter().map(|op| op.function)),
                )
                .chain(ret)
                .chain(errors),
        )?;
        let mut operands = mem::take(&mut self.scratch).into_iter();
        let body_val = operands.next().expect("handler body");
        let operations = effects
            .iter()
            .flat_map(|effect| {
                effect
                    .operations
                    .iter()
                    .map(|op| InstalledOperation {
                        key: RefOpKey {
                            effect: effect.effect.clone(),
                            name: op.name.clone(),
                        },
                        class: op.class,
                        dicts: op.dicts,
                        arity: op.arity,
                        function: operands.next().expect("handler operation"),
                        scalar_arm: None,
                        unit_memo: None,
                    })
                    .collect::<Vec<_>>()
            })
            .collect();
        let ret_val = ret.map(|_| operands.next().expect("return arm"));
        let errors_val = errors.map(|_| operands.next().expect("error dispatcher"));
        kernel_handlers::exec_handle(self, body_val, operations, ret_val, errors_val, binding)
    }

    pub(super) fn perform_handler(
        &mut self,
        binding: Local,
        effect: &str,
        op: &str,
        dicts: &[Local],
        args: &[Local],
    ) -> Result<(), Error> {
        self.stage(dicts.iter().chain(args).copied())?;
        kernel_handlers::exec_perform(
            self,
            PerformSpec {
                binding,
                effect,
                op_name: op,
                op_id: None,
                dict_count: dicts.len(),
                arg_count: args.len(),
                perform_span: None,
            },
        )
    }

    pub(super) fn apply_continuation_ref(
        &mut self,
        callee: Value,
        argument: Value,
        execution: usize,
        id: usize,
        destination: Destination,
    ) -> Result<(), Error> {
        kernel_continuations::apply_continuation(
            self,
            ApplyContinuationSpec {
                callee,
                argument,
                execution,
                id,
                end: destination,
                tail: true,
            },
        )
    }

    pub(super) fn invoke_step(&mut self, id: usize) -> Result<(), Error> {
        kernel_continuations::invoke_step(self, id)
    }

    pub(super) fn activation_roots(activation: Activation, roots: &mut Vec<Value>) {
        kernel_handlers::activation_roots(activation, roots);
    }

    pub(super) fn handler_returned(&mut self, id: usize, binding: Local) -> Result<(), Error> {
        kernel_continuations::handler_returned(self, id, binding)
    }

    pub(super) fn handler_failed(&mut self, id: usize, binding: Local) -> Result<(), Error> {
        kernel_continuations::handler_failed(self, id, binding)
    }

    pub(super) fn discontinue_returned(
        &mut self,
        cont_id: usize,
        binding: Local,
    ) -> Result<(), Error> {
        kernel_continuations::discontinue_returned(self, cont_id, binding)
    }

    pub(super) fn unwind_discontinue(&mut self, cont_id: usize) {
        kernel_continuations::unwind_discontinue(self, cont_id);
    }

    pub(super) fn invocation_failed(&mut self, id: usize) -> Result<(), Error> {
        kernel_continuations::invocation_failed(self, id)
    }

    pub(super) fn cleanup_handlers(&mut self, roots: &mut Vec<Value>) {
        kernel_continuations::cleanup_handlers(self, roots);
    }
}

include!("handlers_discard.rs");
