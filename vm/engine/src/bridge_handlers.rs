//! Engine adapters for `flick-vm-kernel` handler installation, epoch-cached
//! lookup, service/console fallback, and tail/abort/control dispatch.

use std::iter;

use flick_core::ir::memory::MemorySpan;
use flick_core::types::OpClass;
use flick_vm_core::flat::{
    FlatCause, FlatHeap, FlatId, FlatVal, MarshalInState, MarshalOutState, export_value,
    import_value,
};
use flick_vm_core::{Error, Heap};
use flick_vm_kernel::handlers::{
    self as kernel_handlers, CachedHandlerHit, HandlerHost,
    InstalledOperation as KInstalledOperation, PerformLookup as KPerformLookup, PerformSpec,
    PreparedArm,
};
use flick_vm_kernel::inherited::{FallbackLookupCtx, InheritedFrom};
use flick_vm_kernel::value::KernelValue;
use flick_vm_stdlib::{self as stdlib, HostContext, HostMode};

use super::machine::{
    Activation, CapturedFrames, CapturedSlot, Discard, End, Invocation, Machine, OwnerEvidence,
    Provider, Segment, TransferNext,
};
use super::machine_try_fuse::UnitArmMemo;
use super::opcode::CompiledHandlerOp;
use super::opt_scalar_handlers::FoldedScalarArm;

pub(super) type InstalledOperation =
    KInstalledOperation<usize, FlatVal, FoldedScalarArm, UnitArmMemo>;

impl HandlerHost for Machine<'_, '_> {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;
    type Heap = FlatHeap;
    type Binding = usize;
    type Frames = CapturedFrames;
    type OpKey = usize;
    type Scalar = FoldedScalarArm;
    type Memo = UnitArmMemo;

    fn h_execution(&self) -> usize {
        self.execution
    }

    fn h_heap_mut(&mut self) -> &mut FlatHeap {
        self.heap
    }

    fn h_fuel_mut(&mut self) -> &mut u64 {
        &mut self.fuel
    }

    fn h_scratch_mut(&mut self) -> &mut Vec<FlatVal> {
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

    fn h_handler_epoch(&self) -> u64 {
        self.handler_epoch
    }

    fn h_bump_handler_epoch(&mut self) {
        Self::bump_handler_epoch(self);
    }

    fn h_handler_identity(&mut self) -> Result<usize, Error> {
        self.handler_identity()
    }

    fn h_frames_len(&self) -> usize {
        self.frames.len()
    }

    fn h_split_frames(&mut self, at: usize) -> CapturedFrames {
        self.split_frames(at)
    }

    fn h_transfer_fuel(&mut self, frames: usize) -> Result<(), Error> {
        self.transfer_fuel(frames)
    }

    fn h_drop_val(&mut self, val: FlatVal) -> Result<(), Error> {
        self.drop_reg(val)
    }

    fn h_dup_val(&mut self, val: &FlatVal) -> Result<FlatVal, Error> {
        self.dup_reg(*val)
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
        self.attn.set_ready(id);
    }

    fn h_apply_handle(
        &mut self,
        body: FlatVal,
        activation: usize,
        dst: usize,
    ) -> Result<(), Error> {
        self.apply_reg(body, FlatVal::UNIT, End::Handle { activation, dst }, false)
    }

    fn h_lookup_perform(
        &mut self,
        _effect: &str,
        _op: &str,
        op_id: Option<usize>,
    ) -> Result<KPerformLookup<FlatVal>, Error> {
        self.lookup_perform(op_id.expect("engine perform op_id"))
    }

    fn h_handle_result_binding(&self, frame_index: usize) -> usize {
        let End::Handle { dst, .. } = self.frames[frame_index].end else {
            unreachable!("cached handler hit must point at End::Handle");
        };
        dst
    }

    fn h_hit_op_spec(&self, hit: CachedHandlerHit) -> (usize, usize, OpClass, usize) {
        let handler = &self.activations[&hit.activation_id];
        let op = &handler.operations[hit.op_index];
        (op.dicts, op.arity, op.class, handler.owner)
    }

    fn h_prepare_matched_arm(
        &mut self,
        hit: CachedHandlerHit,
        class: OpClass,
        dict_count: usize,
        arg_count: usize,
    ) -> Result<PreparedArm<FlatVal>, Error> {
        let (fn_rep, memo_slot, record) = {
            let op = &self.activations[&hit.activation_id].operations[hit.op_index];
            let m_slot = (class == OpClass::Tail
                && dict_count == 0
                && arg_count == 1
                && self.scratch.first().copied().is_some_and(FlatVal::is_unit)
                && op.unit_memo.as_ref().is_some_and(|m| m.cached.is_none()))
            .then_some((hit.activation_id, hit.op_index));
            (op.function, m_slot, op.record)
        };
        let func = self.dup_reg(fn_rep)?;
        Ok(PreparedArm {
            func,
            memo_slot,
            record,
        })
    }

    fn h_is_cutoff_cleanup_frame(&self, frame_index: usize) -> Result<bool, Error> {
        self.is_cutoff_cleanup_end(&self.frames[frame_index].end)
    }

    fn h_release_operands(&mut self) -> Result<(), Error> {
        self.release_operands()
    }

    fn h_set_cutoff_discard(&mut self, frames: CapturedFrames) {
        self.attn.set_discard(Discard {
            frames,
            owner: Some(self.current_owner),
            next: TransferNext::FinishCutoff,
            aborted: true,
        });
    }

    fn h_set_abort_discard(&mut self, frames: CapturedFrames, owner: usize, invocation_id: usize) {
        self.attn.set_discard(Discard {
            frames,
            owner: Some(owner),
            next: TransferNext::Invoke(invocation_id),
            aborted: true,
        });
    }

    fn h_invoke_service_impl(
        &mut self,
        impl_rep: &FlatVal,
        dst: usize,
        op: &str,
    ) -> Result<(), Error> {
        self.invoke_service_impl(impl_rep, dst, op)
    }

    fn h_fallback_ctx(
        &mut self,
    ) -> FallbackLookupCtx<'_, FlatHeap, usize, FoldedScalarArm, UnitArmMemo> {
        FallbackLookupCtx {
            heap: self.heap,
            inherited_services: &self.inherited_services,
            inherited_tail_ops: &self.inherited_tail_ops,
            inherited_from: self.inherited_from,
            fuel: &mut self.fuel,
        }
    }

    fn h_op_key_matches(key: &usize, _effect: &str, _name: &str, op_id: Option<usize>) -> bool {
        Some(*key) == op_id
    }

    fn h_inherited_from_mut(&mut self) -> &mut InheritedFrom {
        &mut self.inherited_from
    }

    fn h_root_with(&mut self, effect: &str) -> Result<Option<usize>, Error> {
        self.root_with(effect)
    }

    fn h_invoke_provider(
        &mut self,
        root: usize,
        dst: usize,
        effect: &str,
        op: &str,
    ) -> Result<(), Error> {
        self.invoke_provider(root, dst, effect, op)
    }

    fn h_host_fallback(
        &mut self,
        dst: usize,
        _effect: &str,
        _op_name: &str,
        op_id: Option<usize>,
        dict_count: usize,
        arg_count: usize,
    ) -> Result<bool, Error> {
        let Some(op_id) = op_id else {
            return Ok(false);
        };
        let console_fallback = self.image.operations[op_id].console_fallback;
        if self.root.is_none()
            && let Some(kind) = console_fallback
            && dict_count == 0
            && arg_count == 1
        {
            let mut cold = Heap::new();
            let mut out_st = MarshalOutState::default();
            let cold_arg = export_value(self.heap, &mut cold, self.scratch[0], &mut out_st)?;
            let res = {
                let mut hooks = HostContext::new(&mut self.fuel, self.host_mode, &mut self.stdout)
                    .with_stderr(&mut self.stderr)
                    .with_program_args(&self.program_args)
                    .with_host_services(&mut self.host_services)
                    .with_capabilities(self.sandbox.capabilities);
                if let Some(sink) = self.console_sink.as_deref_mut() {
                    hooks = hooks.with_console_sink(sink);
                }
                if let Some(cb) = self.host_callbacks.as_deref_mut() {
                    hooks = hooks.with_host_callbacks(cb);
                }
                if self.host_mode == HostMode::Deterministic || self.test_clock_mode {
                    hooks = hooks.with_virtual_now_ns(self.virtual_now_ns);
                }
                stdlib::eval_intrinsic(&mut cold, kind, &cold_arg, &mut hooks)
            };
            let _ = cold.drop_value(cold_arg);
            let cold_out = match res {
                Ok(v) => v,
                Err(err) => {
                    let _ = cold.finish();
                    return Err(err);
                }
            };
            let mut in_st = MarshalInState::default();
            let flat_res = import_value(&cold, self.heap, &cold_out, &mut in_st);
            let _ = cold.drop_value(cold_out);
            cold.finish()?;
            self.finish_primitive(dst, flat_res?)?;
            return Ok(true);
        }
        Ok(false)
    }
}

impl Machine<'_, '_> {
    pub(super) fn bump_handler_epoch(&mut self) {
        self.handler_epoch = self.next_handler_epoch;
        self.next_handler_epoch = self.next_handler_epoch.wrapping_add(1);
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

    pub(super) fn activation_roots(activation: Activation, roots: &mut Vec<FlatVal>) {
        kernel_handlers::activation_roots(activation, roots);
    }

    fn admit_reg_ordinary(&self, reg: FlatVal) -> Result<(), Error> {
        self.heap.admit_ordinary(reg)
    }

    pub(super) fn exec_handle(
        &mut self,
        dst: usize,
        body_slot: usize,
        compiled_ops: &[CompiledHandlerOp],
        ret_slot: Option<usize>,
        errors_slot: Option<usize>,
    ) -> Result<(), Error> {
        let mut taken: Vec<FlatVal> = Vec::with_capacity(
            1 + compiled_ops.len()
                + usize::from(ret_slot.is_some())
                + usize::from(errors_slot.is_some()),
        );
        let slots = iter::once(body_slot)
            .chain(compiled_ops.iter().map(|op| op.function))
            .chain(ret_slot)
            .chain(errors_slot);
        for slot in slots {
            let reg = match self.take_reg(slot) {
                Ok(reg) => reg,
                Err(err) => {
                    let mut roots = Vec::new();
                    for r in taken {
                        KernelValue::push_roots(r, &mut roots);
                    }
                    self.heap.drop_values(roots)?;
                    return Err(err);
                }
            };
            let admit = self.admit_reg_ordinary(reg);
            taken.push(reg);
            if let Err(err) = admit {
                let mut roots = Vec::new();
                for r in taken {
                    KernelValue::push_roots(r, &mut roots);
                }
                self.heap.drop_values(roots)?;
                return Err(err);
            }
        }
        let mut it = taken.into_iter();
        let body = it.next().expect("handler body");
        let operations: Vec<InstalledOperation> = compiled_ops
            .iter()
            .map(|op| {
                let function = it.next().expect("handler operation");
                let scalar_arm =
                    self.fold_installed_scalar_arm(op.class, op.dicts, op.arity, function);
                let unit_memo =
                    self.init_installed_unit_memo(op.class, op.dicts, op.arity, function);
                InstalledOperation {
                    key: op.op_id,
                    class: op.class,
                    dicts: op.dicts,
                    arity: op.arity,
                    record: op.record,
                    function,
                    scalar_arm,
                    unit_memo,
                    place: None,
                }
            })
            .collect();
        let ret = ret_slot.map(|_| it.next().expect("return arm"));
        let errors = errors_slot.map(|_| it.next().expect("error dispatcher"));
        kernel_handlers::exec_handle(self, body, operations, ret, errors, dst)
    }

    pub(super) fn lookup_perform(
        &mut self,
        op_id: usize,
    ) -> Result<KPerformLookup<FlatVal>, Error> {
        if self.handler_cache_epoch != self.handler_epoch {
            self.handler_cache.clear();
            self.handler_cache_epoch = self.handler_epoch;
        }
        if let Some(&cached) = self.handler_cache.get(&op_id) {
            #[cfg(test)]
            {
                self.handler_cache_hits += 1;
            }
            return Ok(cached.map_or(KPerformLookup::None, KPerformLookup::Handler));
        }
        #[cfg(test)]
        {
            self.handler_cache_misses += 1;
        }
        let effect = &self.image.operations[op_id].effect;
        let mut found = None;
        for at in (0..self.frames.len()).rev() {
            if let Some(impl_rep) = Self::find_end_service(
                self.heap,
                &self.frames[at].end,
                &self.providers,
                effect,
                &mut self.fuel,
            )? {
                return Ok(KPerformLookup::Service(impl_rep));
            }
            if let End::Handle { activation, .. } = self.frames[at].end
                && let Some(handler) = self.activations.get(&activation)
                && let Some(op_index) = handler.operations.iter().position(|op| op.key == op_id)
            {
                found = Some(CachedHandlerHit {
                    frame_index: at,
                    activation_id: activation,
                    op_index,
                });
                break;
            }
        }
        self.handler_cache.insert(op_id, found);
        Ok(found.map_or(KPerformLookup::None, KPerformLookup::Handler))
    }

    /// The arm an operation reaches, unless a service answers it or nothing
    /// does: [`Self::exec_perform`] then looks again.
    pub(super) fn lookup_arm(&mut self, op_id: usize) -> Result<Option<CachedHandlerHit>, Error> {
        match self.lookup_perform(op_id)? {
            KPerformLookup::Handler(hit) => Ok(Some(hit)),
            KPerformLookup::Service(found) => {
                self.heap.drop_val(found)?;
                Ok(None)
            }
            KPerformLookup::None => Ok(None),
        }
    }

    pub(super) fn exec_perform(
        &mut self,
        dst: usize,
        op_id: usize,
        dicts: &[usize],
        args: &[usize],
        perform_span: Option<MemorySpan>,
    ) -> Result<(), Error> {
        self.stage_slots(dicts)?;
        self.stage_slots(args)?;
        let prep_op = &self.image.operations[op_id];
        let effect = prep_op.effect.clone();
        let op_name = prep_op.op.clone();
        kernel_handlers::exec_perform(
            self,
            PerformSpec {
                binding: dst,
                effect: &effect,
                op_name: &op_name,
                op_id: Some(op_id),
                dict_count: dicts.len(),
                arg_count: args.len(),
                perform_span,
            },
        )
    }
}

#[cfg(test)]
#[path = "machine_handlers_tests.rs"]
mod tests;
