//! Instrumented sandboxed execution entrypoints for the Engine and native code.
//!
//! Kept separate from [`super::machine_sandbox::execute_prepared_sandboxed`] so
//! the default timed execution path (`run_loop::<false>()`) remains completely
//! zero-overhead when `--stats-json` is not requested.

use std::mem;
use std::slice;

use flick_core::ir::memory::{Name, Program};

use crate::native::compiled::CompiledLoopTable;
use crate::native::region::CompiledRegionModule;
use crate::native::{BailoutHook, ExecutionCounters, RegionBailoutHook};
use crate::verify_bytecode;
use flick_vm_core::sandbox::{SandboxConfig, check_program_capabilities};
use flick_vm_core::{Error, ExecutionReport, Heap, ProgramOutcome, Value};
use flick_vm_stdlib::ConsoleSink;
use flick_vm_stdlib::HostMode;
use flick_vm_stdlib::session_types::SessionPersistentState;

use super::machine::{GlobalOrigin, LinkedPlugins, Machine};
use super::machine_native::NativeRuntime;
use super::machine_sandbox::sandbox_error_to_vm_error;
use super::opcode::{PrepareError, Prepared};
use super::prepare::{prepare, prepare_rooted};
use super::profile::Instrumentation;
use super::run_stats::RunStats;
use super::session::load_persistent_into_machine;

/// Prepares and executes `entry` (with optional `root` layer) using the `main`
/// protocol on the Engine under `sandbox`, streaming console writes to `console_sink`
/// and returning deterministic [`RunStats`].
#[expect(
    clippy::too_many_arguments,
    reason = "public sandboxed measured execution entrypoint"
)]
pub fn execute_sandboxed_main_program_outcome_with_sink_measured(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
    sandbox: &SandboxConfig,
) -> Result<(ExecutionReport, RunStats), PrepareError> {
    if let Err(err) =
        check_program_capabilities(program, Some(slice::from_ref(entry)), sandbox.capabilities)
    {
        return Ok((
            ExecutionReport {
                outcome: ProgramOutcome::Fault(sandbox_error_to_vm_error(err)),
                stdout: String::new(),
                stderr: String::new(),
            },
            RunStats::from_heap_only("engine", false, heap.stats()),
        ));
    }
    let image = match root {
        Some(root_name) => prepare_rooted(program, entry, root_name)?,
        None => prepare(program, entry)?,
    };
    Ok(execute_prepared_sandboxed_measured(
        heap,
        &image,
        None,
        Vec::new(),
        host_mode,
        program_args,
        true,
        Some(console_sink),
        sandbox,
        None,
    ))
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal native sandboxed measured execution entrypoint"
)]
pub fn execute_prepared_sandboxed_native_measured(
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
) -> (ExecutionReport, RunStats) {
    execute_prepared_sandboxed_measured(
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
    reason = "internal sandboxed measured execution entrypoint"
)]
fn execute_prepared_sandboxed_measured<'p>(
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
) -> (ExecutionReport, RunStats) {
    let with_native = native.is_some();
    if let Err(err) = verify_bytecode(image) {
        let _ = heap.drop_values(arguments);
        return (
            ExecutionReport {
                outcome: ProgramOutcome::Fault(Error::VerificationFailed(err.to_string())),
                stdout: String::new(),
                stderr: String::new(),
            },
            RunStats::from_heap_only("engine", with_native, heap.stats()),
        );
    }
    if let Err(error) = heap.ensure_owned(&arguments) {
        return (
            ExecutionReport {
                outcome: ProgramOutcome::Fault(error),
                stdout: String::new(),
                stderr: String::new(),
            },
            RunStats::from_heap_only("engine", with_native, heap.stats()),
        );
    }
    if let Err(error) = heap.admit_values(&arguments) {
        let _ = heap.drop_values(arguments);
        return (
            ExecutionReport {
                outcome: ProgramOutcome::Fault(error),
                stdout: String::new(),
                stderr: String::new(),
            },
            RunStats::from_heap_only("engine", with_native, heap.stats()),
        );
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
    machine.instrumentation = Some(Box::new(Instrumentation::new(None)));
    let start_res = machine.start_entry();
    let result = machine
        .handle_sandbox_step_result(start_res)
        .and_then(|()| {
            if let Some(inst) = machine.instrumentation.as_deref_mut() {
                inst.metrics.frames += u64::try_from(machine.frames.len()).unwrap_or(u64::MAX);
            }
            machine.run_instrumented()
        });
    let outcome = machine.finish(result);
    let mut vm_metrics = machine
        .instrumentation
        .take()
        .map_or_default(|inst| inst.metrics);
    machine.record_reads.snapshot(&mut vm_metrics);
    let t2_counters: ExecutionCounters = machine.native.take().map_or_default(|t2| t2.counters);
    let stats = RunStats::from_parts(with_native, machine.heap.stats(), vm_metrics, &t2_counters);
    (
        ExecutionReport {
            outcome,
            stdout: machine.stdout,
            stderr: machine.stderr,
        },
        stats,
    )
}

/// Instrumented variant of [`super::session::execute_prepared_main_with_persistent`]
/// used when `--stats-json` is requested on a standalone warm `.fvm` image.
#[expect(
    clippy::too_many_arguments,
    reason = "standalone warm-image measured execution inputs"
)]
pub fn execute_prepared_main_with_persistent_measured(
    heap: &mut Heap,
    image: &Prepared,
    native: Option<(&CompiledLoopTable, &CompiledRegionModule)>,
    execution: usize,
    persistent: &mut SessionPersistentState,
    is_warm: bool,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: Option<&SandboxConfig>,
) -> (ExecutionReport, RunStats) {
    let with_native = native.is_some();
    let effective_fuel = sandbox.and_then(|cfg| cfg.limits.fuel).unwrap_or(fuel);
    let mut machine = Machine::new(
        heap,
        image,
        Vec::new(),
        effective_fuel,
        host_mode,
        program_args,
        true,
    );
    machine.execution = execution;
    machine.console_sink = console_sink;
    machine.global_origin = if is_warm {
        GlobalOrigin::Warm
    } else {
        GlobalOrigin::Cold
    };
    machine.native = native.map(|(loops, regions)| {
        NativeRuntime::new(loops, regions, BailoutHook::None, RegionBailoutHook::None)
    });
    if let Some(cfg) = sandbox {
        machine.configure_sandbox(cfg);
    }
    load_persistent_into_machine(&mut machine, persistent);
    if !persistent.globals.is_empty() {
        let unused: Vec<Value> = mem::take(&mut persistent.globals).into_values().collect();
        if let Err(err) = machine.heap.drop_values(unused) {
            let outcome = machine.finish(Err(err));
            let stats = RunStats::from_heap_only("engine", with_native, machine.heap.stats());
            return (
                ExecutionReport {
                    outcome,
                    stdout: machine.stdout,
                    stderr: machine.stderr,
                },
                stats,
            );
        }
    }
    machine.instrumentation = Some(Box::new(Instrumentation::new(None)));
    let start_res = machine.start_entry();
    let result = machine
        .handle_sandbox_step_result(start_res)
        .and_then(|()| {
            if let Some(inst) = machine.instrumentation.as_deref_mut() {
                inst.metrics.frames += u64::try_from(machine.frames.len()).unwrap_or(u64::MAX);
            }
            machine.run_instrumented()
        });
    let outcome = machine.finish(result);
    let mut vm_metrics = machine
        .instrumentation
        .take()
        .map_or_default(|inst| inst.metrics);
    machine.record_reads.snapshot(&mut vm_metrics);
    let t2_counters: ExecutionCounters = machine.native.take().map_or_default(|t2| t2.counters);
    let stats = RunStats::from_parts(with_native, machine.heap.stats(), vm_metrics, &t2_counters);
    (
        ExecutionReport {
            outcome,
            stdout: machine.stdout,
            stderr: machine.stderr,
        },
        stats,
    )
}
