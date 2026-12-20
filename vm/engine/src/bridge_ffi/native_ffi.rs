//! Native C FFI calls and callbacks on the Engine.

use std::collections::VecDeque;
use std::mem;
use std::sync::atomic::{AtomicU64, Ordering};

use flick_core::ir::memory::CType;
use flick_vm_core::causes::StepFailure;
use flick_vm_core::flat::{
    FlatCause, FlatVal, MarshalInState, MarshalOutState, export_cause, export_value, import_cause,
    import_value,
};
use flick_vm_core::sandbox::{
    Capability, CapabilitySet, LimitKind, required_capability_for_foreign_call,
};
use flick_vm_core::{CauseToken, Data, Error, Heap, Value};
use flick_vm_kernel::SandboxAbort;
use flick_vm_kernel::c_ffi::{
    FfiHost, exec_ffi_call_staged, invoke_callback_shared, link_foreign_specs,
};
use flick_vm_stdlib::ffi_abi::{CallbackInvoker, CallbackOutcome, FfiCallOutcome, LinkedFfi};

use super::super::machine::{ColdEnd, End, Machine};
use super::super::machine_state::{LayerBuildTarget, PendingProvideResult};
use super::lend_struct::lendable;

static NEXT_ENGINE_CB_ID: AtomicU64 = AtomicU64::new(1 << 61);

pub(super) struct SavedCallbackState {
    scratch: Vec<FlatVal>,
    pending: Option<FlatVal>,
    native_cb_result: Option<(u64, Result<FlatVal, FlatCause>)>,
}

impl Machine<'_, '_> {
    pub(crate) fn link_native_ffi(&mut self) -> Result<(), Error> {
        if self.image.native_calls.is_empty() {
            return Ok(());
        }
        if !self.sandbox.capabilities.contains(Capability::Ffi) {
            let spec = &self.image.native_calls[0];
            let binding = required_capability_for_foreign_call(spec)
                .map_or_else(|| spec.name.clone(), |(_, binding)| binding);
            return Err(Error::CapabilityDenied {
                capability: Capability::Ffi,
                binding,
            });
        }
        if self.native_ffi.len() >= self.image.native_calls.len() {
            return Ok(());
        }
        link_foreign_specs(
            &self.image.native_calls,
            self.sandbox.capabilities,
            &mut self.native_ffi,
        )
    }

    pub(crate) fn exec_native_ffi(
        &mut self,
        dst: usize,
        call: usize,
        args: &[usize],
    ) -> Result<(), Error> {
        self.stage_slots(args)?;
        let staged_flat = mem::take(&mut self.scratch);
        self.heap.set_execution(self.execution);
        let owns_cold = self.host_cold_heap.is_none();
        if owns_cold {
            self.host_cold_heap = Some(Box::new(Heap::new()));
        }
        let spec = &self.image.native_calls[call];
        let params = spec
            .native_abi
            .as_ref()
            .map_or(&[][..], |abi| &abi.params[..]);
        let mut cold_args = Vec::with_capacity(staged_flat.len());
        let mut lent = vec![None; params.len()];
        {
            let cold = self.host_cold_heap.as_deref_mut().expect("ffi cold heap");
            let mut out_st = MarshalOutState::default();
            for (pos, &fv) in staged_flat.iter().enumerate() {
                // `Bytes` and a C struct by `pointer` are lent to C in place
                let param = pos
                    .checked_sub(spec.dicts)
                    .filter(|&idx| idx < params.len());
                if let Some(idx) = param {
                    let addr = if params[idx] == CType::Bytes {
                        self.heap.bytes_slice(fv).ok().map(|b| b.as_ptr() as usize)
                    } else {
                        lendable(self.heap, spec, &params[idx], idx, fv)
                    };
                    if addr.is_some() {
                        lent[idx] = addr;
                        cold_args.push(Value::Unit);
                        continue;
                    }
                }
                match export_value(self.heap, cold, fv, &mut out_st) {
                    Ok(cv) => {
                        self.ffi_copies += u64::from(copied(cold, &cv));
                        cold_args.push(cv);
                    }
                    Err(err) => {
                        let _ = cold.drop_values(cold_args);
                        let _ = self.heap.drop_values(staged_flat);
                        if owns_cold {
                            let _ = self.host_cold_heap.take().map(|h| h.finish());
                        }
                        return Err(err);
                    }
                }
            }
        }
        self.ffi_calls += 1;
        let mut host = FfiDstHost {
            machine: self,
            dst,
            lent,
        };
        let res = exec_ffi_call_staged(&mut host, spec, cold_args);
        // the staged arguments keep the lent bytes alive until C returns
        let drop_res = self.heap.drop_values(staged_flat);
        if owns_cold && let Some(cold) = self.host_cold_heap.take() {
            let _ = cold.finish();
        }
        res.and(drop_res)
    }
}

/// Whether `val`, exported to or imported from the cold heap, was copied:
/// scalars, native handles and constructors without fields carry no contents.
fn copied(cold: &Heap, val: &Value) -> bool {
    let Value::Object(token) = val else {
        return false;
    };
    cold.object(token.id()).is_ok_and(|obj| match &obj.data {
        Data::NativeHandle(_) => false,
        Data::Tagged { fields, .. } => !fields.is_empty(),
        _ => true,
    })
}

struct FfiDstHost<'m, 'h, 'p> {
    machine: &'m mut Machine<'h, 'p>,
    dst: usize,
    lent: Vec<Option<usize>>,
}

impl CallbackInvoker for FfiDstHost<'_, '_, '_> {
    fn heap_mut(&mut self) -> &mut Heap {
        self.machine
            .host_cold_heap
            .as_deref_mut()
            .expect("ffi cold heap")
    }

    fn invoke_callback(&mut self, closure: &Value, args: Vec<Value>) -> CallbackOutcome {
        let req_id = NEXT_ENGINE_CB_ID.fetch_add(1, Ordering::Relaxed);
        invoke_callback_shared(self, closure, args, req_id)
    }

    fn lent_bytes(&self, index: usize) -> Option<usize> {
        self.lent.get(index).copied().flatten()
    }

    fn record_copies(&mut self, n: u64) {
        self.machine.ffi_copies += n;
    }
}

impl FfiHost for FfiDstHost<'_, '_, '_> {
    type SavedState = SavedCallbackState;

    fn capabilities(&self) -> CapabilitySet {
        self.machine.sandbox.capabilities
    }

    fn cloned_native_ffi(&self) -> LinkedFfi {
        self.machine.native_ffi.clone()
    }

    fn finish_ffi_outcome(&mut self, outcome: FfiCallOutcome) -> Result<(), Error> {
        let mut in_st = MarshalInState::default();
        match outcome {
            FfiCallOutcome::Value(val) => {
                let fv = {
                    let cold = self
                        .machine
                        .host_cold_heap
                        .as_deref_mut()
                        .expect("ffi cold heap");
                    self.machine.ffi_copies += u64::from(copied(cold, &val));
                    let res = import_value(cold, self.machine.heap, &val, &mut in_st);
                    let _ = cold.drop_value(val);
                    res?
                };
                self.machine.store_value(self.dst, fv)
            }
            FfiCallOutcome::Defect(spec) => self.machine.raise_defect(spec),
            FfiCallOutcome::Raised(val) => {
                let fv = {
                    let cold = self
                        .machine
                        .host_cold_heap
                        .as_deref_mut()
                        .expect("ffi cold heap");
                    let res = import_value(cold, self.machine.heap, &val, &mut in_st);
                    let _ = cold.drop_value(val);
                    res?
                };
                self.machine.scratch.push(fv);
                self.machine.raise_ordinary()
            }
            FfiCallOutcome::Failed(cause) => {
                let fc = {
                    let cold = self
                        .machine
                        .host_cold_heap
                        .as_deref_mut()
                        .expect("ffi cold heap");
                    let res = import_cause(cold, self.machine.heap, &cause, &mut in_st);
                    let _ = cold.drop_cause(cause);
                    res?
                };
                self.machine.attn.set_failure(fc);
                self.machine.failure_elected = self.machine.sandbox.abort.is_some();
                Ok(())
            }
        }
    }

    fn check_callback_stack(&self) -> Result<(), Error> {
        Ok(())
    }

    fn save_callback_state(&mut self) -> Self::SavedState {
        self.machine.save_cb_state()
    }

    fn restore_callback_state(&mut self, saved: Self::SavedState) {
        self.machine.restore_cb_state(saved);
    }

    fn push_callback_frame(
        &mut self,
        callee: Value,
        first_arg: Value,
        remaining_args: VecDeque<Value>,
        req_id: u64,
    ) -> Result<(), Error> {
        self.machine
            .push_cb_frame(callee, first_arg, remaining_args, req_id)
    }

    fn run_callback_loop(
        &mut self,
        req_id: u64,
        min_frames: usize,
    ) -> Result<Result<Value, CauseToken>, Error> {
        self.machine.run_native_callback(req_id, min_frames)
    }

    fn frame_depth_for_cb(&self) -> usize {
        self.machine.frames.len()
    }

    fn release_operands_after_cb(&mut self) -> Result<(), Error> {
        self.machine.release_operands()
    }
}

impl Machine<'_, '_> {
    fn save_cb_state(&mut self) -> SavedCallbackState {
        SavedCallbackState {
            scratch: mem::take(&mut self.scratch),
            pending: self.pending.take(),
            native_cb_result: self.native_cb_result.take(),
        }
    }

    fn restore_cb_state(&mut self, saved: SavedCallbackState) {
        self.scratch = saved.scratch;
        self.pending = saved.pending;
        self.native_cb_result = saved.native_cb_result;
    }

    fn push_cb_frame(
        &mut self,
        callee: Value,
        first_arg: Value,
        remaining_args: VecDeque<Value>,
        req_id: u64,
    ) -> Result<(), Error> {
        let mut in_st = MarshalInState::default();
        let (f_callee, f_first, f_rem) = {
            let cold = self.host_cold_heap.as_deref_mut().expect("ffi cold heap");
            self.ffi_copies += [&callee, &first_arg]
                .into_iter()
                .chain(&remaining_args)
                .map(|val| u64::from(copied(cold, val)))
                .sum::<u64>();
            let fc = import_value(cold, self.heap, &callee, &mut in_st);
            let _ = cold.drop_value(callee);
            let fc = fc?;
            let ff = import_value(cold, self.heap, &first_arg, &mut in_st);
            let _ = cold.drop_value(first_arg);
            let ff = ff?;
            let mut fr = VecDeque::with_capacity(remaining_args.len());
            for arg in remaining_args {
                let imp = import_value(cold, self.heap, &arg, &mut in_st);
                let _ = cold.drop_value(arg);
                fr.push_back(imp?);
            }
            (fc, ff, fr)
        };
        self.apply_reg(
            f_callee,
            f_first,
            End::cold(ColdEnd::NativeCallback {
                req_id,
                remaining_args: f_rem,
            }),
            false,
        )
    }

    #[allow(clippy::too_many_lines)]
    fn run_native_callback(
        &mut self,
        req_id: u64,
        min_frames: usize,
    ) -> Result<Result<Value, CauseToken>, Error> {
        let image = self.image;
        loop {
            if let Some((done_id, _)) = self.native_cb_result.as_ref()
                && *done_id == req_id
            {
                let (_, res) = self.native_cb_result.take().expect("native cb result");
                let cold = self.host_cold_heap.as_deref_mut().expect("ffi cold heap");
                let mut out_st = MarshalOutState::default();
                return match res {
                    Ok(fv) => {
                        let cv = export_value(self.heap, cold, fv, &mut out_st);
                        let _ = self.heap.drop_val(fv);
                        let cv = cv?;
                        self.ffi_copies += u64::from(copied(cold, &cv));
                        Ok(Ok(cv))
                    }
                    Err(cause) => {
                        let cc = export_cause(self.heap, cold, &cause, &mut out_st);
                        let _ = self.heap.drop_cause(cause);
                        Ok(Err(cc?))
                    }
                };
            }
            if let Some(owner) = self.attn.take_pending_resume_close() {
                self.resume_owner_close(owner)?;
                continue;
            }
            if let Some(res) = self.attn.take_pending_provide_result() {
                match res {
                    PendingProvideResult::Ready(pid, ctx) => {
                        self.complete_dynamic_provide_ok(pid, ctx)?;
                    }
                    PendingProvideResult::Failed(pid, cause) => {
                        self.complete_dynamic_provide_err(pid, cause)?;
                    }
                }
                continue;
            }
            if let Some((layer, memo_id, sub_owner)) = self.attn.take_pending_layer_build() {
                self.begin_build_layer(layer, memo_id, sub_owner, false, LayerBuildTarget::Top)?;
                continue;
            }
            if self.attn.has_failure() && !self.failure_elected {
                self.prepare_failure()?;
            }
            self.drain_dropped_continuations();
            if self.check_sandbox_pre_step()? {
                continue;
            }
            if self.fuel == 0 {
                if let Some(abort) = self.take_sandbox_abort() {
                    return Err(abort.into_error());
                }
                if self.sandbox.fuel_limited {
                    self.begin_sandbox_unwind(SandboxAbort::Limit(LimitKind::Fuel))?;
                    continue;
                }
                return Err(Error::OutOfFuel);
            }
            self.fuel -= 1;
            if self.attn.has_discard() {
                let res = self.discard_step();
                self.handle_sandbox_step_result(res)?;
            } else if let Some(id) = self.attn.take_ready() {
                let res = self.invoke_step(id);
                self.handle_sandbox_step_result(res)?;
            } else if self.attn.has_failure() && self.frames.len() > min_frames {
                let res = self.unwind_frame();
                self.handle_sandbox_step_result(res)?;
            } else if self.frames.len() > min_frames {
                let (code, pc) = {
                    let frame = self.frames.last_mut().expect("running callback frame");
                    let at = frame.pc;
                    frame.pc += 1;
                    (frame.code, at)
                };
                let instr = &image.functions[code].instructions[pc];
                if let Some(t2) = self.native.as_mut() {
                    t2.counters.instructions_dispatched += 1;
                }
                let step_res = match self.step_at(code, pc, instr) {
                    Ok(()) => Ok(()),
                    Err(error) => match StepFailure::classify(error) {
                        StepFailure::Language(spec) => {
                            let span = image
                                .span(code, pc)
                                .or_else(|| self.last_defect_span.take());
                            self.last_defect_span = None;
                            self.raise_defect(spec.with_span(span))
                        }
                        StepFailure::Evaluator(err) => Err(err),
                    },
                };
                self.handle_sandbox_step_result(step_res)?;
            } else if let Some(abort) = self.take_sandbox_abort() {
                return Err(abort.into_error());
            } else if let Some(fc) = self.attn.take_failure() {
                self.failure_elected = false;
                let cold = self.host_cold_heap.as_deref_mut().expect("ffi cold heap");
                let mut out_st = MarshalOutState::default();
                let cc = export_cause(self.heap, cold, &fc, &mut out_st);
                let _ = self.heap.drop_cause(fc);
                return Ok(Err(cc?));
            } else {
                return Err(Error::NativeFfi(
                    "native C callback returned without reaching callback boundary".into(),
                ));
            }
        }
    }
}
