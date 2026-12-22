//! Engine sandboxed, measured, and plugin execution entrypoints delegating
//! core sandbox/plugin semantics to `flick_vm_kernel`.

use std::mem;
use std::slice;
#[cfg(feature = "vm-plugins")]
use std::sync::Arc;

use flick_core::ir::memory::{Name, Program};
#[cfg(not(target_arch = "wasm32"))]
use flick_vm_core::GpuRunStats;
use flick_vm_core::flat::{FlatCause, FlatHeap, FlatVal};
#[cfg(feature = "vm-plugins")]
use flick_vm_core::plugins_abi::PluginInvoker;
use flick_vm_core::sandbox::{SandboxConfig, check_program_capabilities};
use flick_vm_core::{Error, ExecutionReport, Heap, ProgramOutcome, Value};
#[cfg(feature = "vm-plugins")]
use flick_vm_kernel::plugins::denied_report;
use flick_vm_kernel::sandbox_error_to_vm_error;
use flick_vm_kernel::value::KernelOutcome;
use flick_vm_stdlib::ConsoleSink;
use flick_vm_stdlib::HostMode;
use flick_vm_stdlib::session_types::SessionPersistentState;

use crate::native::compiled::CompiledLoopTable;
use crate::native::region::CompiledRegionModule;
use crate::native::{BailoutHook, ExecutionCounters, RegionBailoutHook};
use crate::verify_bytecode;

use super::flat_cold_boundary::{
    export_outcome_preserving_error, import_persistent_consuming, import_values_consuming,
    new_flat_heap_like,
};
use super::machine::{GlobalOrigin, LinkedPlugins, Machine};
use super::machine_native::NativeRuntime;
#[cfg(feature = "vm-plugins")]
use super::opcode::PrepareOpts;
use super::opcode::{PrepareError, Prepared};
#[cfg(feature = "vm-plugins")]
use super::prepare::prepare_inner;
use super::prepare::{prepare, prepare_rooted};
use super::profile::Instrumentation;
use super::run_stats::RunStats;

/// Prepares `entry` (under the root layer `root`, if any) with plugin calls
/// permitted, before the facade runs plugin preparation passes.
#[cfg(feature = "vm-plugins")]
pub fn prepare_for_plugins(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
) -> Result<Prepared, PrepareError> {
    prepare_inner(program, entry, root, PrepareOpts::all(), true, true)
}

/// Checks the program's capabilities before preparation and returns a fault
/// report if denied.
#[cfg(feature = "vm-plugins")]
pub fn denied(program: &Program, entry: &Name, sandbox: &SandboxConfig) -> Option<ExecutionReport> {
    denied_report(program, entry, sandbox)
}

/// Runs an already-prepared `image` (after plugin preparation passes) on the
/// Engine under `sandbox` with `plugins`.
#[cfg(feature = "vm-plugins")]
pub fn execute_prepared_main_with_plugins(
    heap: &mut Heap,
    image: &Prepared,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
    plugins: &Arc<dyn PluginInvoker>,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
) -> ExecutionReport {
    execute_prepared_sandboxed(
        heap,
        image,
        None,
        Vec::new(),
        host_mode,
        program_args,
        true,
        console_sink,
        sandbox,
        Some(plugins),
    )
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

/// Prepares and executes `entry` using the `main` protocol on the Engine under
/// `sandbox`.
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
/// protocol on the Engine under `sandbox`, streaming console writes to
/// `console_sink`.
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
pub fn execute_prepared_sandboxed_native(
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

fn validate_sandbox_inputs(
    heap: &mut Heap,
    image: &Prepared,
    arguments: &[Value],
) -> Result<(), Box<ExecutionReport>> {
    if let Err(err) = verify_bytecode(image) {
        return Err(Box::new(ExecutionReport {
            outcome: ProgramOutcome::Fault(Error::VerificationFailed(err.to_string())),
            stdout: String::new(),
            stderr: String::new(),
        }));
    }
    if let Err(error) = heap.ensure_owned(arguments) {
        return Err(Box::new(ExecutionReport {
            outcome: ProgramOutcome::Fault(error),
            stdout: String::new(),
            stderr: String::new(),
        }));
    }
    if let Err(error) = heap.admit_values(arguments) {
        return Err(Box::new(ExecutionReport {
            outcome: ProgramOutcome::Fault(error),
            stdout: String::new(),
            stderr: String::new(),
        }));
    }
    Ok(())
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
    if let Err(report) = validate_sandbox_inputs(heap, image, &arguments) {
        let _ = heap.drop_values(arguments);
        return *report;
    }
    let mut flat = new_flat_heap_like(heap);
    let flat_args = match import_values_consuming(heap, &mut flat, arguments) {
        Ok(args) => args,
        Err(err) => {
            let _ = flat.finish();
            return ExecutionReport {
                outcome: ProgramOutcome::Fault(err),
                stdout: String::new(),
                stderr: String::new(),
            };
        }
    };
    let fuel = sandbox.limits.fuel.unwrap_or(u64::MAX);
    let (k_outcome, stdout, stderr) = {
        let mut machine = Machine::new(
            &mut flat,
            image,
            flat_args,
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
        (outcome, machine.stdout, machine.stderr)
    };
    let outcome = export_outcome_preserving_error(&mut flat, heap, k_outcome);
    if let Ok(stats) = flat.finish() {
        heap.merge_external_stats(&stats, flat.peak_live_bytes());
    }
    ExecutionReport {
        outcome,
        stdout,
        stderr,
    }
}

/// Prepares and executes `entry` (with optional `root` layer) using the `main`
/// protocol on the Engine under `sandbox`, streaming console writes to
/// `console_sink` and returning deterministic [`RunStats`].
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

struct MeasuredResult {
    outcome: KernelOutcome<FlatVal, FlatCause>,
    vm_metrics: super::profile::EngineMetrics,
    t2_counters: ExecutionCounters,
    stdout: String,
    stderr: String,
    #[cfg(not(target_arch = "wasm32"))]
    gpu: Option<GpuRunStats>,
}

fn finalize_measured(
    flat: &mut FlatHeap,
    heap: &mut Heap,
    with_native: bool,
    measured: MeasuredResult,
) -> (ExecutionReport, RunStats) {
    let outcome = export_outcome_preserving_error(flat, heap, measured.outcome);
    if let Ok(stats) = flat.finish() {
        heap.merge_external_stats(&stats, flat.peak_live_bytes());
    }
    let mut stats = RunStats::from_parts(
        with_native,
        heap.stats(),
        measured.vm_metrics,
        &measured.t2_counters,
    );
    stats.refresh_peak_bytes(heap.peak_live_bytes());
    #[cfg(not(target_arch = "wasm32"))]
    stats.set_gpu(measured.gpu);
    (
        ExecutionReport {
            outcome,
            stdout: measured.stdout,
            stderr: measured.stderr,
        },
        stats,
    )
}

fn finish_measured(machine: &mut Machine<'_, '_>) -> MeasuredResult {
    #[cfg(not(target_arch = "wasm32"))]
    machine.host_services.enable_gpu_timestamps();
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
    let t2_counters = machine.take_counters();
    #[cfg(not(target_arch = "wasm32"))]
    let gpu = machine.host_services.gpu_stats();
    MeasuredResult {
        outcome,
        vm_metrics,
        t2_counters,
        stdout: mem::take(&mut machine.stdout),
        stderr: mem::take(&mut machine.stderr),
        #[cfg(not(target_arch = "wasm32"))]
        gpu,
    }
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
    if let Err(report) = validate_sandbox_inputs(heap, image, &arguments) {
        let _ = heap.drop_values(arguments);
        let stats = RunStats::from_heap_only("engine", with_native, heap.stats());
        return (*report, stats);
    }
    let mut flat = new_flat_heap_like(heap);
    let flat_args = match import_values_consuming(heap, &mut flat, arguments) {
        Ok(args) => args,
        Err(err) => {
            let _ = flat.finish();
            let stats = RunStats::from_heap_only("engine", with_native, heap.stats());
            return (
                ExecutionReport {
                    outcome: ProgramOutcome::Fault(err),
                    stdout: String::new(),
                    stderr: String::new(),
                },
                stats,
            );
        }
    };
    let fuel = sandbox.limits.fuel.unwrap_or(u64::MAX);
    let measured = {
        let mut machine = Machine::new(
            &mut flat,
            image,
            flat_args,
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
        finish_measured(&mut machine)
    };
    finalize_measured(&mut flat, heap, with_native, measured)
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
    let mut flat = new_flat_heap_like(heap);
    let (flat_globals, flat_cells, flat_lazies) =
        match import_persistent_consuming(heap, &mut flat, image, persistent) {
            Ok(loaded) => loaded,
            Err(err) => {
                let _ = flat.finish();
                let stats = RunStats::from_heap_only("engine", with_native, heap.stats());
                return (
                    ExecutionReport {
                        outcome: ProgramOutcome::Fault(err),
                        stdout: String::new(),
                        stderr: String::new(),
                    },
                    stats,
                );
            }
        };
    let measured = {
        let mut machine = Machine::new(
            &mut flat,
            image,
            Vec::new(),
            effective_fuel,
            host_mode,
            program_args,
            true,
        );
        machine.set_execution(execution);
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
        machine.globals = flat_globals;
        machine.cells = flat_cells;
        machine.lazies = flat_lazies;
        machine.native_ffi = persistent.native_ffi.clone();
        if !persistent.globals.is_empty() {
            let unused: Vec<Value> = mem::take(&mut persistent.globals).into_values().collect();
            let _ = heap.drop_values(unused);
        }
        finish_measured(&mut machine)
    };
    finalize_measured(&mut flat, heap, with_native, measured)
}
