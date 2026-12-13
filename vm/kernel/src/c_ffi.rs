//! Shared native C FFI linking, call marshalling, and synchronous `FuncRef`
//! callback invocation across Reference and Engine VMs.

#[cfg(not(target_arch = "wasm32"))]
use std::collections::VecDeque;

#[cfg(not(target_arch = "wasm32"))]
use flick_core::ir::memory::ForeignCallSpec;
#[cfg(not(target_arch = "wasm32"))]
use flick_vm_core::causes::StepFailure;
#[cfg(not(target_arch = "wasm32"))]
use flick_vm_core::sandbox::CapabilitySet;
#[cfg(not(target_arch = "wasm32"))]
use flick_vm_core::{CauseToken, Error, Value};
#[cfg(not(target_arch = "wasm32"))]
use flick_vm_stdlib::ffi_abi::{
    CallbackInvoker, CallbackOutcome, FfiCallOutcome, FfiLinkError, LinkedFfi, link_specs_with,
};
#[cfg(not(target_arch = "wasm32"))]
use flick_vm_stdlib::foreign_bridge::default_host_runtime;

#[cfg(not(target_arch = "wasm32"))]
use crate::sandbox::check_foreign_call_capability;

/// Links a slice of [`ForeignCallSpec`] descriptors with the default host FFI
/// linker under `capabilities`.
#[cfg(not(target_arch = "wasm32"))]
pub fn link_foreign_specs(
    specs: &[ForeignCallSpec],
    capabilities: CapabilitySet,
    target: &mut LinkedFfi,
) -> Result<(), Error> {
    let linked = link_specs_with(specs, capabilities, default_host_runtime().ffi_linker)
        .map_err(FfiLinkError::into_vm_error)?;
    target.extend(&linked);
    Ok(())
}

/// Host abstraction for native C FFI invocation and synchronous callbacks.
#[cfg(not(target_arch = "wasm32"))]
pub trait FfiHost: CallbackInvoker + Sized {
    type SavedState;

    fn capabilities(&self) -> CapabilitySet;
    fn cloned_native_ffi(&self) -> LinkedFfi;
    fn finish_ffi_outcome(&mut self, outcome: FfiCallOutcome) -> Result<(), Error>;
    fn check_callback_stack(&self) -> Result<(), Error>;
    fn save_callback_state(&mut self) -> Self::SavedState;
    fn restore_callback_state(&mut self, saved: Self::SavedState);
    fn push_callback_frame(
        &mut self,
        callee: Value,
        first_arg: Value,
        remaining_args: VecDeque<Value>,
        req_id: u64,
    ) -> Result<(), Error>;
    fn run_callback_loop(
        &mut self,
        req_id: u64,
        min_frames: usize,
    ) -> Result<Result<Value, CauseToken>, Error>;
    fn frame_depth_for_cb(&self) -> usize;
    fn release_operands_after_cb(&mut self) -> Result<(), Error>;
}

/// Executes a single native C FFI call given staged arguments.
#[cfg(not(target_arch = "wasm32"))]
pub fn exec_ffi_call_staged<H: FfiHost>(
    host: &mut H,
    spec: &ForeignCallSpec,
    staged_args: Vec<Value>,
) -> Result<(), Error> {
    check_foreign_call_capability(host.capabilities(), spec)?;
    let linked = host.cloned_native_ffi();
    let call_res = linked.call(spec, &staged_args, host);
    let drop_res = host.heap_mut().drop_values(staged_args);
    let outcome = call_res?;
    drop_res?;
    host.finish_ffi_outcome(outcome)
}

/// Shared `CallbackInvoker::invoke_callback` driver preserving operands,
/// scratch/pending/callback state, error classification, and frame boundary.
#[cfg(not(target_arch = "wasm32"))]
pub fn invoke_callback_shared<H: FfiHost>(
    host: &mut H,
    closure: &Value,
    args: Vec<Value>,
    req_id: u64,
) -> CallbackOutcome {
    let callee = match host.heap_mut().dup(closure) {
        Ok(c) => c,
        Err(err) => {
            let _ = host.heap_mut().drop_values(args);
            return CallbackOutcome::Fault(err);
        }
    };
    if let Err(err) = host.check_callback_stack() {
        let _ = host.heap_mut().drop_value(callee);
        let _ = host.heap_mut().drop_values(args);
        return CallbackOutcome::Fault(err);
    }
    let mut arg_queue: VecDeque<Value> = args.into();
    let first_arg = arg_queue.pop_front().unwrap_or(Value::Unit);
    let saved = host.save_callback_state();
    let min_frames = host.frame_depth_for_cb();

    if let Err(err) = host.push_callback_frame(callee, first_arg, arg_queue, req_id) {
        let _ = host.release_operands_after_cb();
        host.restore_callback_state(saved);
        return match StepFailure::classify(err) {
            StepFailure::Language(spec) => CallbackOutcome::Defect(spec),
            StepFailure::Evaluator(err) => CallbackOutcome::Fault(err),
        };
    }

    let run_res = host.run_callback_loop(req_id, min_frames);
    let _ = host.release_operands_after_cb();
    host.restore_callback_state(saved);

    match run_res {
        Ok(Ok(val)) => CallbackOutcome::Value(val),
        Ok(Err(cause)) => CallbackOutcome::Failed(cause),
        Err(err) => match StepFailure::classify(err) {
            StepFailure::Language(spec) => CallbackOutcome::Defect(spec),
            StepFailure::Evaluator(err) => CallbackOutcome::Fault(err),
        },
    }
}
