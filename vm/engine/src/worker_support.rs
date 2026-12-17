//! Pluggable HTTP worker certification hook and narrow worker-VM runner
//! consumed by `flick-vm-host` without exposing `Machine` internals.

use std::sync::OnceLock;
use std::{fmt, mem};

use flick_vm_core::flat::{
    FlatCause, FlatHeap, FlatVal, MarshalInState, MarshalOutState, export_value, import_value,
};
use flick_vm_core::sandbox::CapabilitySet;
use flick_vm_core::{Error, Heap, ProgramOutcome, Value};
use flick_vm_kernel::value::KernelLanguageExit;
use flick_vm_stdlib::{HostMode, HostServices};

use crate::flat_cold_boundary::{
    export_outcome_preserving_error, import_value_consuming, import_values_consuming,
    new_flat_heap_like,
};
use crate::machine::{GlobalState, Machine};
use crate::opcode::Prepared;
use crate::stepper::StepLoopExit;

/// Callback-worker certification hook registered by `flick-vm-host` when the
/// `http` feature is enabled on native targets.
pub trait HttpWorkerHook: fmt::Debug + Send + Sync {
    fn offer_http_callbacks(
        &self,
        heap: &Heap,
        image: &Prepared,
        handler: &Value,
        respond: &Value,
        host_services: &mut HostServices,
    );
}

static DEFAULT_HTTP_WORKER_HOOK: OnceLock<&'static dyn HttpWorkerHook> = OnceLock::new();

/// Registers the process-wide [`HttpWorkerHook`] implementation supplied by `flick-vm-host`.
pub fn register_http_worker_hook(hook: &'static dyn HttpWorkerHook) -> bool {
    DEFAULT_HTTP_WORKER_HOOK.set(hook).is_ok()
}

/// Returns the registered [`HttpWorkerHook`], if any.
#[must_use]
pub fn default_http_worker_hook() -> Option<&'static dyn HttpWorkerHook> {
    DEFAULT_HTTP_WORKER_HOOK.get().copied()
}

/// Persistent worker-local global table for running certified HTTP callbacks
/// on an isolated worker thread heap.
pub struct WorkerSession {
    globals: Vec<Option<Value>>,
}

impl fmt::Debug for WorkerSession {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkerSession")
            .field("globals", &self.globals.len())
            .finish()
    }
}

impl WorkerSession {
    /// Creates an empty worker-local global table sized for `image`.
    #[must_use]
    pub fn new(image: &Prepared) -> Self {
        Self {
            globals: (0..image.globals.len()).map(|_| None).collect(),
        }
    }

    /// Runs one certified HTTP callback invocation in instruction batches,
    /// interrupting and unwinding if `between` cancels the request.
    #[expect(clippy::too_many_arguments, reason = "worker callback runner inputs")]
    pub fn run_callback(
        &mut self,
        heap: &mut Heap,
        image: &Prepared,
        execution: usize,
        respond: Value,
        arguments: Vec<Value>,
        batch_steps: usize,
        max_unwind_batches: usize,
        between: &mut dyn FnMut() -> bool,
    ) -> ProgramOutcome {
        let mut flat = new_flat_heap_like(heap);
        let flat_respond = match import_value_consuming(heap, &mut flat, respond) {
            Ok(v) => v,
            Err(err) => {
                let _ = heap.drop_values(arguments);
                let _ = flat.finish();
                return ProgramOutcome::Fault(err);
            }
        };
        let flat_args = match import_values_consuming(heap, &mut flat, arguments) {
            Ok(args) => args,
            Err(err) => {
                let _ = flat.drop_val(flat_respond);
                let _ = flat.finish();
                return ProgramOutcome::Fault(err);
            }
        };
        let flat_globals = match import_worker_globals(heap, &mut flat, &mut self.globals) {
            Ok(g) => g,
            Err(err) => {
                let _ = flat.drop_val(flat_respond);
                let _ = flat.drop_values(flat_args);
                let _ = flat.finish();
                return ProgramOutcome::Fault(err);
            }
        };

        let k_outcome = {
            let mut machine = Machine::new(
                &mut flat,
                image,
                flat_args,
                u64::MAX,
                HostMode::LiveOs,
                Vec::new(),
                false,
            );
            // Only request-local operations are certified. Never give the
            // callback the owner's host permissions, even for a dev runtime.
            machine.sandbox.capabilities = CapabilitySet::pure();
            machine.set_execution(execution);
            machine.globals = flat_globals;
            machine.attn.set_top(flat_respond);
            let result = drive_worker(&mut machine, batch_steps, max_unwind_batches, between);
            export_worker_globals(heap, &mut machine, &mut self.globals);
            machine.finish(result)
        };
        let po = export_outcome_preserving_error(&mut flat, heap, k_outcome);
        match flat.finish() {
            Ok(stats) => heap.merge_external_stats(&stats, flat.peak_live_bytes()),
            Err(err) => return ProgramOutcome::Fault(err),
        }
        po
    }

    /// Moves all worker-cached global roots into `roots` for counted teardown.
    pub fn drain_roots(&mut self, roots: &mut Vec<Value>) {
        for slot in &mut self.globals {
            if let Some(val) = slot.take() {
                roots.push(val);
            }
        }
    }
}

fn import_worker_globals(
    cold: &mut Heap,
    flat: &mut FlatHeap,
    globals: &mut [Option<Value>],
) -> Result<Vec<GlobalState>, Error> {
    let mut state = MarshalInState::default();
    let mut out = Vec::with_capacity(globals.len());
    let mut to_drop = Vec::new();
    for slot in globals.iter_mut() {
        if let Some(val) = slot.take() {
            let fv = match import_value(cold, flat, &val, &mut state) {
                Ok(fv) => fv,
                Err(err) => {
                    let _ = cold.drop_value(val);
                    let _ = cold.drop_values(to_drop);
                    for g in out {
                        if let GlobalState::Ready(v) = g {
                            let _ = flat.drop_val(v);
                        }
                    }
                    return Err(err);
                }
            };
            to_drop.push(val);
            out.push(GlobalState::Ready(fv));
        } else {
            out.push(GlobalState::Empty);
        }
    }
    cold.drop_values(to_drop)?;
    Ok(out)
}

fn export_worker_globals(
    cold: &mut Heap,
    machine: &mut Machine<'_, '_>,
    dst: &mut Vec<Option<Value>>,
) {
    let globals = mem::take(&mut machine.globals);
    dst.resize_with(globals.len(), || None);
    let mut out_st = MarshalOutState::default();
    for (idx, state) in globals.into_iter().enumerate() {
        // A global a cancelled callback was initializing starts over.
        if let GlobalState::Ready(fv) = state {
            dst[idx] = export_value(machine.heap, cold, fv, &mut out_st).ok();
            let _ = machine.heap.drop_val(fv);
        } else {
            dst[idx] = None;
        }
    }
    let _ = out_st.drain_owned(cold);
}

fn drive_worker(
    machine: &mut Machine<'_, '_>,
    batch_steps: usize,
    max_unwind_batches: usize,
    between: &mut dyn FnMut() -> bool,
) -> Result<KernelLanguageExit<FlatVal, FlatCause>, Error> {
    let mut unwinding = None;
    loop {
        match machine.run_steps(batch_steps)? {
            StepLoopExit::Finished(exit) => return Ok(exit),
            StepLoopExit::Paused(_) | StepLoopExit::Idle => match unwinding.as_mut() {
                None if !between() => {
                    unwinding = Some(0);
                    machine.interrupt_active_fiber()?;
                }
                None => {}
                Some(batches) if *batches >= max_unwind_batches => {
                    return Err(Error::UnsupportedOperation(
                        "a cancelled HTTP callback did not unwind",
                    ));
                }
                Some(batches) => {
                    *batches += 1;
                    machine.interrupt_active_fiber()?;
                }
            },
        }
    }
}
