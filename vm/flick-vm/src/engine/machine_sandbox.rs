//! Sandbox capability enforcement, resource limit metering, and LIFO finalizer
//! unwinding for the Engine.

use std::mem;
use std::slice;

use flick_core::ir::memory::{Name, Program};

use crate::engine::native::compiled::CompiledLoopTable;
use crate::engine::native::region::CompiledRegionModule;
use crate::engine::native::{BailoutHook, RegionBailoutHook};
use crate::reference::{Error, ExecutionReport, Heap, HostMode, ProgramOutcome, Reason, Value};
use crate::sandbox::{
    Capability, CapabilitySet, LimitKind, SandboxConfig, SandboxError, WallDeadline,
    check_program_capabilities, verify_bytecode,
};
use crate::stdlib::ConsoleSink;

use super::machine::{LinkedPlugins, Machine};
use super::machine_native::NativeRuntime;
use super::opcode::{PrepareError, Prepared};
use super::prepare::{prepare, prepare_rooted};

/// Bounded fuel granted while running LIFO scope finalizers after a resource
/// limit fires, so cleanup finalizers execute while adversarial finalizers
/// remain bounded.
const FINALIZER_GRACE_FUEL: u64 = 16_384;

/// Additional stack-frame headroom granted while running LIFO scope finalizers
/// after `max_stack_depth` or another limit fires.
const FINALIZER_GRACE_STACK: usize = 64;

/// Check wall-clock deadlines every 64 VM steps (cheap bitwise mask).
const WALL_TIME_CHECK_MASK: u64 = 63;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum SandboxAbort {
    Limit(LimitKind),
    CapabilityDenied {
        capability: Capability,
        binding: String,
    },
    Abandoned,
}

impl SandboxAbort {
    pub(super) fn into_error(self) -> Error {
        match self {
            Self::Limit(kind) => Error::LimitExceeded(kind),
            Self::CapabilityDenied {
                capability,
                binding,
            } => Error::CapabilityDenied {
                capability,
                binding,
            },
            Self::Abandoned => Error::OutOfFuel,
        }
    }
}

#[derive(Default)]
pub(super) enum SavedHeapLimit {
    #[default]
    Unchanged,
    Restore(Option<usize>),
}

pub(super) struct SandboxRuntime {
    pub(super) capabilities: CapabilitySet,
    pub(super) fuel_limited: bool,
    pub(super) max_stack_depth: Option<usize>,
    pub(super) wall_deadline: Option<WallDeadline>,
    pub(super) step_counter: u64,
    pub(super) abort: Option<SandboxAbort>,
    pub(super) saved_heap_limit: SavedHeapLimit,
}

impl SandboxRuntime {
    /// Whether the run bounds its fuel, stack, wall time or heap: work
    /// moved to another VM would escape those bounds.
    #[cfg(all(feature = "http", not(target_arch = "wasm32")))]
    pub(super) fn bounds_work(&self) -> bool {
        self.fuel_limited
            || self.max_stack_depth.is_some()
            || self.wall_deadline.is_some()
            || matches!(self.saved_heap_limit, SavedHeapLimit::Restore(_))
    }
}

impl Default for SandboxRuntime {
    fn default() -> Self {
        Self {
            capabilities: CapabilitySet::all(),
            fuel_limited: false,
            max_stack_depth: None,
            wall_deadline: None,
            step_counter: 0,
            abort: None,
            saved_heap_limit: SavedHeapLimit::Unchanged,
        }
    }
}

pub(super) fn sandbox_error_to_vm_error(err: SandboxError) -> Error {
    match err {
        SandboxError::CapabilityDenied {
            capability,
            binding,
            ..
        } => Error::CapabilityDenied {
            capability,
            binding,
        },
        other => Error::VerificationFailed(other.to_string()),
    }
}

/// Prepares and executes `entry` with `arguments` on the Engine under `sandbox`.
pub fn execute_sandboxed_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
) -> Result<ExecutionReport, PrepareError> {
    if let Err(err) =
        check_program_capabilities(program, Some(slice::from_ref(entry)), sandbox.capabilities)
    {
        let _ = heap.drop_values(arguments);
        return Ok(ExecutionReport {
            outcome: ProgramOutcome::Fault(sandbox_error_to_vm_error(err)),
            stdout: String::new(),
            stderr: String::new(),
        });
    }
    let image = prepare(program, entry)?;
    Ok(execute_prepared_sandboxed(
        heap,
        &image,
        None,
        arguments,
        host_mode,
        Vec::new(),
        false,
        None,
        sandbox,
        None,
    ))
}

/// Prepares and executes `entry` using the `main` protocol on the Engine under `sandbox`.
pub fn execute_sandboxed_main_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
) -> Result<ExecutionReport, PrepareError> {
    execute_sandboxed_main_program_outcome_opt_sink(
        heap,
        program,
        entry,
        None,
        host_mode,
        Vec::new(),
        None,
        sandbox,
    )
}

/// Prepares and executes `entry` (with optional `root` layer) using the `main`
/// protocol on the Engine under `sandbox`, streaming console writes to `console_sink`.
#[expect(
    clippy::too_many_arguments,
    reason = "public sandboxed execution entrypoint"
)]
pub fn execute_sandboxed_main_program_outcome_with_sink(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
    sandbox: &SandboxConfig,
) -> Result<ExecutionReport, PrepareError> {
    execute_sandboxed_main_program_outcome_opt_sink(
        heap,
        program,
        entry,
        root,
        host_mode,
        program_args,
        Some(console_sink),
        sandbox,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal sandboxed execution entrypoint"
)]
fn execute_sandboxed_main_program_outcome_opt_sink(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: &SandboxConfig,
) -> Result<ExecutionReport, PrepareError> {
    if let Err(err) =
        check_program_capabilities(program, Some(slice::from_ref(entry)), sandbox.capabilities)
    {
        return Ok(ExecutionReport {
            outcome: ProgramOutcome::Fault(sandbox_error_to_vm_error(err)),
            stdout: String::new(),
            stderr: String::new(),
        });
    }
    let image = match root {
        Some(root_name) => prepare_rooted(program, entry, root_name)?,
        None => prepare(program, entry)?,
    };
    Ok(execute_prepared_sandboxed(
        heap,
        &image,
        None,
        Vec::new(),
        host_mode,
        program_args,
        true,
        console_sink,
        sandbox,
        None,
    ))
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal native sandboxed execution entrypoint"
)]
pub(crate) fn execute_prepared_sandboxed_native(
    heap: &mut Heap,
    image: &Prepared,
    loops: &CompiledLoopTable,
    regions: &CompiledRegionModule,
    arguments: Vec<Value>,
    host_mode: HostMode,
    program_args: Vec<String>,
    main_protocol: bool,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: &SandboxConfig,
    plugins: Option<&LinkedPlugins>,
) -> ExecutionReport {
    execute_prepared_sandboxed(
        heap,
        image,
        Some(NativeRuntime::new(
            loops,
            regions,
            BailoutHook::None,
            RegionBailoutHook::None,
        )),
        arguments,
        host_mode,
        program_args,
        main_protocol,
        console_sink,
        sandbox,
        plugins,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal sandboxed execution entrypoint"
)]
pub(super) fn execute_prepared_sandboxed<'p>(
    heap: &mut Heap,
    image: &'p Prepared,
    native: Option<NativeRuntime<'p>>,
    arguments: Vec<Value>,
    host_mode: HostMode,
    program_args: Vec<String>,
    main_protocol: bool,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: &SandboxConfig,
    plugins: Option<&LinkedPlugins>,
) -> ExecutionReport {
    if let Err(err) = verify_bytecode(image) {
        let _ = heap.drop_values(arguments);
        return ExecutionReport {
            outcome: ProgramOutcome::Fault(Error::VerificationFailed(err.to_string())),
            stdout: String::new(),
            stderr: String::new(),
        };
    }
    if let Err(error) = heap.ensure_owned(&arguments) {
        return ExecutionReport {
            outcome: ProgramOutcome::Fault(error),
            stdout: String::new(),
            stderr: String::new(),
        };
    }
    if let Err(error) = heap.admit_values(&arguments) {
        let _ = heap.drop_values(arguments);
        return ExecutionReport {
            outcome: ProgramOutcome::Fault(error),
            stdout: String::new(),
            stderr: String::new(),
        };
    }
    let fuel = sandbox.limits.fuel.unwrap_or(u64::MAX);
    let mut machine = Machine::new(
        heap,
        image,
        arguments,
        fuel,
        host_mode,
        program_args,
        main_protocol,
    );
    machine.console_sink = console_sink;
    machine.native = native;
    #[cfg(feature = "vm-plugins")]
    {
        machine.plugins = plugins.cloned();
    }
    #[cfg(not(feature = "vm-plugins"))]
    let _ = plugins;
    machine.configure_sandbox(sandbox);
    let start_res = machine.start_entry();
    let result = machine
        .handle_sandbox_step_result(start_res)
        .and_then(|()| machine.run());
    let outcome = machine.finish(result);
    ExecutionReport {
        outcome,
        stdout: machine.stdout,
        stderr: machine.stderr,
    }
}

impl Machine<'_, '_> {
    pub(super) fn configure_sandbox(&mut self, config: &SandboxConfig) {
        self.sandbox.capabilities = config.capabilities;
        self.sandbox.max_stack_depth = config.limits.max_stack_depth;
        self.sandbox.wall_deadline = config.limits.start_wall_deadline();
        self.sandbox.step_counter = 0;
        self.sandbox.abort = None;
        if let Some(fuel) = config.limits.fuel {
            self.fuel = fuel;
            self.sandbox.fuel_limited = true;
        }
        if config.limits.heap_bytes.is_some() {
            let prev = self.heap.byte_limit();
            self.sandbox.saved_heap_limit = SavedHeapLimit::Restore(prev);
            self.heap.set_byte_limit(config.limits.heap_bytes);
        }
        self.update_sandbox_attention();
    }

    pub(super) fn restore_heap_limit(&mut self) {
        if let SavedHeapLimit::Restore(prev) = mem::replace(
            &mut self.sandbox.saved_heap_limit,
            SavedHeapLimit::Unchanged,
        ) {
            self.heap.set_byte_limit(prev);
        }
        self.update_sandbox_attention();
    }

    pub(super) fn take_sandbox_abort(&mut self) -> Option<SandboxAbort> {
        let abort = self.sandbox.abort.take();
        if abort.is_some() {
            self.update_sandbox_attention();
        }
        abort
    }

    pub(super) fn check_stack_depth(&self, added_frames: usize) -> Result<(), Error> {
        let Some(limit) = self.sandbox.max_stack_depth else {
            return Ok(());
        };
        let effective = if self.sandbox.abort.is_some() {
            limit.saturating_add(FINALIZER_GRACE_STACK)
        } else {
            limit
        };
        if self.frames.len().saturating_add(added_frames) > effective {
            return Err(Error::LimitExceeded(LimitKind::StackDepth));
        }
        Ok(())
    }

    pub(super) fn check_sandbox_pre_step(&mut self) -> Result<bool, Error> {
        if self.sandbox.abort.is_some() {
            return Ok(false);
        }
        if self.heap.is_byte_limit_exceeded() {
            self.begin_sandbox_unwind(SandboxAbort::Limit(LimitKind::HeapMemory))?;
            return Ok(true);
        }
        if let Some(deadline) = &self.sandbox.wall_deadline {
            let check_now = (self.sandbox.step_counter & WALL_TIME_CHECK_MASK) == 0;
            self.sandbox.step_counter = self.sandbox.step_counter.wrapping_add(1);
            if check_now && deadline.is_expired() {
                self.begin_sandbox_unwind(SandboxAbort::Limit(LimitKind::WallTime))?;
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn check_sandbox_post_step(&mut self) -> Result<(), Error> {
        if self.sandbox.abort.is_none() && self.heap.is_byte_limit_exceeded() {
            self.begin_sandbox_unwind(SandboxAbort::Limit(LimitKind::HeapMemory))?;
        }
        Ok(())
    }

    pub(super) fn handle_sandbox_step_result(
        &mut self,
        res: Result<(), Error>,
    ) -> Result<(), Error> {
        let Err(err) = res else {
            return self.check_sandbox_post_step();
        };
        if self.sandbox.abort.is_some() {
            return Err(self
                .take_sandbox_abort()
                .map_or(err, SandboxAbort::into_error));
        }
        match err {
            Error::LimitExceeded(kind) => self.begin_sandbox_unwind(SandboxAbort::Limit(kind)),
            Error::CapabilityDenied {
                capability,
                binding,
            } => self.begin_sandbox_unwind(SandboxAbort::CapabilityDenied {
                capability,
                binding,
            }),
            Error::OutOfFuel if self.sandbox.fuel_limited => {
                self.begin_sandbox_unwind(SandboxAbort::Limit(LimitKind::Fuel))
            }
            other => Err(other),
        }
    }

    pub(super) fn begin_sandbox_unwind(&mut self, abort: SandboxAbort) -> Result<(), Error> {
        if self.sandbox.abort.is_some() {
            return Err(abort.into_error());
        }
        self.sandbox.abort = Some(abort);
        if let Some(rec) = self.fiber_table.get_mut(&self.active_fiber) {
            rec.parked = None;
        }
        self.heap.clear_byte_limit_exceeded();
        self.heap.set_byte_limit(None);
        self.fuel = FINALIZER_GRACE_FUEL;
        self.release_operands()?;
        if let Some(pending) = self.pending.take() {
            self.drop_reg(pending)?;
        }
        if let Some(handler) = self.pending_handler.take() {
            self.drop_reg(handler)?;
        }
        let cause = self
            .heap
            .cause(&[Reason::Interrupt { fiber_id: None }], &mut self.fuel)?;
        if let Some(prev) = self.attn.replace_failure(cause) {
            self.heap.drop_cause(prev)?;
        }
        self.failure_elected = true;
        self.update_sandbox_attention();
        Ok(())
    }

    pub(super) fn handler_abort_unwind(&mut self, id: usize) -> Result<(), Error> {
        let activation = self.activations.remove(&id).expect("aborted handler");
        self.bump_handler_epoch();
        self.current_owner = activation.owner;
        let mut roots = Vec::new();
        Self::activation_roots(activation, &mut roots);
        self.heap.drop_values(roots)
    }
}
