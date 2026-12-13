//! Pluggable HTTP worker certification hook and narrow worker-VM runner
//! consumed by `flick-vm-host` without exposing `Machine` internals.

use std::sync::OnceLock;
use std::{fmt, mem};

use flick_vm_core::{Error, Heap, LanguageExit, ProgramOutcome, Value};
use flick_vm_stdlib::{HostMode, HostServices};

use crate::machine::{GlobalState, Machine, RegVal};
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
    globals: Vec<GlobalState>,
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
            globals: (0..image.globals.len())
                .map(|_| GlobalState::Empty)
                .collect(),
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
        let mut machine = Machine::new(
            heap,
            image,
            arguments,
            u64::MAX,
            HostMode::LiveOs,
            Vec::new(),
            false,
        );
        machine.execution = execution;
        machine.globals = mem::take(&mut self.globals);
        machine.attn.set_top(RegVal::from_value(respond));
        let result = drive_worker(&mut machine, batch_steps, max_unwind_batches, between);
        self.globals = mem::take(&mut machine.globals);
        let outcome = machine.finish(result);
        // A global a cancelled callback was initializing starts over.
        for global in &mut self.globals {
            if matches!(global, GlobalState::Initializing) {
                *global = GlobalState::Empty;
            }
        }
        outcome
    }

    /// Moves all worker-cached global roots into `roots` for counted teardown.
    pub fn drain_roots(&mut self, roots: &mut Vec<Value>) {
        for global in mem::take(&mut self.globals) {
            if let GlobalState::Ready(reg) = global {
                Machine::reg_into_roots(reg, roots);
            }
        }
    }
}

fn drive_worker(
    machine: &mut Machine<'_, '_>,
    batch_steps: usize,
    max_unwind_batches: usize,
    between: &mut dyn FnMut() -> bool,
) -> Result<LanguageExit, Error> {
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
