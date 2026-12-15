// Sandbox capability enforcement, resource limit metering, and LIFO finalizer
// unwinding hooks for Reference `Machine`.

use std::slice;

use flick_vm_core::sandbox::{LimitKind, SandboxConfig, check_program_capabilities};
#[cfg(not(target_arch = "wasm32"))]
use flick_vm_core::sandbox::{CapabilitySet, is_embed_host_module};
use flick_vm_kernel::NoopObserver;
use flick_vm_kernel::sandbox::{
    SandboxAbort, SandboxHost, SandboxRuntime, begin_sandbox_unwind, check_ffi_capability,
    check_foreign_call_capability, check_sandbox_pre_step, check_stack_depth, configure_sandbox,
    handle_sandbox_step_result, restore_heap_limit, sandbox_error_to_vm_error,
};

/// Executes `entry` with `arguments` under an explicit [`SandboxConfig`]
/// (static + dynamic capability checks and fuel/heap/wall-time/stack limits
/// with LIFO scope finalization on abort).
pub fn execute_sandboxed_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
) -> ExecutionReport {
    if let Err(err) =
        check_program_capabilities(program, Some(slice::from_ref(entry)), sandbox.capabilities)
    {
        let _ = heap.drop_values(arguments);
        return ExecutionReport {
            outcome: ProgramOutcome::Fault(sandbox_error_to_vm_error(err)),
            stdout: String::new(),
            stderr: String::new(),
        };
    }
    let arguments = match prepare_arguments(heap, program, entry, arguments) {
        Ok(arguments) => arguments,
        Err(error) => {
            return ExecutionReport {
                outcome: ProgramOutcome::Fault(error),
                stdout: String::new(),
                stderr: String::new(),
            };
        }
    };
    let execution = next_execution_id();
    let fuel = sandbox.limits.fuel.unwrap_or(u64::MAX);
    let mut machine = Machine::new(heap, program, execution, arguments, fuel, MainStage::Done);
    machine.host_mode = host_mode;
    machine.configure_sandbox(sandbox);
    let result = machine
        .link_native_ffi()
        .and_then(|()| machine.global(entry, None))
        .and_then(|()| machine.run());
    let outcome = machine.finish(result);
    ExecutionReport {
        outcome,
        stdout: machine.stdout,
        stderr: machine.stderr,
    }
}

/// Executes `entry` using the `main` protocol under an explicit [`SandboxConfig`].
pub fn execute_sandboxed_main_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
) -> ExecutionReport {
    if let Err(err) =
        check_program_capabilities(program, Some(slice::from_ref(entry)), sandbox.capabilities)
    {
        return ExecutionReport {
            outcome: ProgramOutcome::Fault(sandbox_error_to_vm_error(err)),
            stdout: String::new(),
            stderr: String::new(),
        };
    }
    let arguments = match prepare_arguments(heap, program, entry, vec![]) {
        Ok(arguments) => arguments,
        Err(error) => {
            return ExecutionReport {
                outcome: ProgramOutcome::Fault(error),
                stdout: String::new(),
                stderr: String::new(),
            };
        }
    };
    let execution = next_execution_id();
    let fuel = sandbox.limits.fuel.unwrap_or(u64::MAX);
    let mut machine = Machine::new(
        heap,
        program,
        execution,
        arguments,
        fuel,
        MainStage::Function,
    );
    machine.host_mode = host_mode;
    machine.configure_sandbox(sandbox);
    let result = machine
        .link_native_ffi()
        .and_then(|()| machine.global(entry, None))
        .and_then(|()| machine.run());
    let outcome = machine.finish(result);
    ExecutionReport {
        outcome,
        stdout: machine.stdout,
        stderr: machine.stderr,
    }
}

impl SandboxHost for Machine<'_, '_> {
    type Id = ObjectId;
    type Val = Value;
    type Cause = CauseToken;
    type Heap = Heap;
    type Observer = NoopObserver;

    fn sandbox_ref(&self) -> &SandboxRuntime {
        &self.sandbox
    }

    fn sandbox_mut(&mut self) -> &mut SandboxRuntime {
        &mut self.sandbox
    }

    fn frame_depth(&self) -> usize {
        self.frames.len()
    }

    fn sandbox_heap(&self) -> &Heap {
        self.heap
    }

    fn sandbox_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn sandbox_fuel_mut(&mut self) -> &mut u64 {
        &mut self.fuel
    }

    fn clear_active_fiber_parked(&mut self) {}

    fn release_pending_on_sandbox_abort(&mut self) -> Result<(), Error> {
        self.release_operands()?;
        if let Some(pending) = self.pending.take() {
            self.heap.drop_value(pending)?;
        }
        if let Some(handler) = self.pending_handler.take() {
            self.heap.drop_value(handler)?;
        }
        Ok(())
    }

    fn replace_failure_for_sandbox_abort(&mut self, cause: CauseToken) -> Option<CauseToken> {
        self.failure.replace(cause)
    }

    fn mark_failure_elected_for_abort(&mut self) {
        self.failure_elected = true;
    }
}

impl Machine<'_, '_> {
    fn configure_sandbox(&mut self, config: &SandboxConfig) {
        configure_sandbox(self, config);
    }

    fn restore_heap_limit(&mut self) {
        restore_heap_limit(self);
    }

    fn check_stack_depth(&self, added_frames: usize) -> Result<(), Error> {
        check_stack_depth(self, added_frames)
    }

    fn check_foreign_call_capability(&self, spec: &ForeignCallSpec) -> Result<(), Error> {
        check_foreign_call_capability(self.sandbox.capabilities, spec)
    }

    fn check_ffi_capability(&self, binding: &str) -> Result<(), Error> {
        check_ffi_capability(self.sandbox.capabilities, binding)
    }

    /// Checks heap byte cap and wall-clock deadline before executing a step.
    /// Returns `Ok(true)` if a limit fired and sandbox unwind was initiated.
    fn check_sandbox_pre_step(&mut self) -> Result<bool, Error> {
        check_sandbox_pre_step(self)
    }

    /// Intercepts sandbox-level step errors (`LimitExceeded`, `CapabilityDenied`,
    /// or sandboxed `OutOfFuel`) and initiates a clean LIFO finalizer unwind.
    fn handle_sandbox_step_result(&mut self, res: Result<(), Error>) -> Result<(), Error> {
        handle_sandbox_step_result(self, res)
    }

    fn begin_sandbox_unwind(&mut self, abort: SandboxAbort) -> Result<(), Error> {
        begin_sandbox_unwind(self, abort)
    }

    /// Uninstalls a handler activation during a sandbox-abort unwind without
    /// invoking its user `errors` recovery arm.
    fn handler_abort_unwind(&mut self, id: usize) -> Result<(), Error> {
        let activation = self.activations.remove(&id).expect("aborted handler");
        self.current_owner = activation.owner;
        let mut roots: Vec<Value> = activation
            .operations
            .into_iter()
            .map(|op| op.function)
            .collect();
        roots.extend(activation.ret);
        roots.extend(activation.errors);
        self.heap.drop_values(roots)
    }
}
