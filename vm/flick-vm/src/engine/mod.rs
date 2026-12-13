//! The Engine: the register bytecode VM for Flick's ownership IR (`flick-ir/src/memory/`).
//!
//! The Engine compiles reachable memory-IR functions to a flat register bytecode
//! with intra-block peephole fusion and executes them directly over
//! [`crate::reference::Heap`] and [`crate::stdlib`]. It supports sequences and
//! generators, tasks, cooperative single-threaded fibers, structured
//! concurrency, dynamic layers and contexts, arenas, and full C0-C6 scope
//! closing while reusing [`crate::stdlib::runtime`] and [`crate::reference::Heap`].
//!
//! Any reachable operation outside the Engine's subset (such as `ForeignCall`)
//! fails [`prepare`] with a structured [`PrepareError`] naming the operation
//! and its source span, with no silent fallback to Reference.

pub(crate) mod block_table;
mod disasm;
mod disasm_instr;
mod disasm_instr_opt;
mod disasm_view;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
mod http_certify;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
mod http_worker;
mod lean_cert;
mod lean_cert_instr;
mod lean_cert_instr_opt;
mod lean_cert_ir;
#[cfg(test)]
mod lean_cert_samples;
#[cfg(test)]
mod lean_cert_tests;
mod machine;
mod machine_arenas;
mod machine_async_ends;
mod machine_attention;
mod machine_c_ffi;
mod machine_call;
mod machine_cleanup;
mod machine_cli;
mod machine_closure_spec;
mod machine_concurrency;
mod machine_continuations;
mod machine_coords;
mod machine_coords_done;
mod machine_debug;
mod machine_deferred;
mod machine_dict;
mod machine_direct;
mod machine_drive;
mod machine_entry;
mod machine_fast_loop;
mod machine_fibers;
mod machine_fibers_wake;
mod machine_generators;
mod machine_groups;
mod machine_groups_stop;
mod machine_handlers;
mod machine_layers;
mod machine_layers_build;
mod machine_layers_merge;
mod machine_lazy;
mod machine_manual_scope;
mod machine_native;
#[cfg(feature = "wasm-region-emit")]
mod machine_native_region;
mod machine_ops;
mod machine_ops_cold;
mod machine_ops_data;
#[cfg(feature = "vm-plugins")]
mod machine_plugins;
mod machine_race;
mod machine_record_fields;
mod machine_recovery;
mod machine_regs;
mod machine_resources;
mod machine_sandbox;
mod machine_sandbox_measured;
pub(crate) mod machine_scalar_handlers;
mod machine_scheduler;
mod machine_scope_close;
mod machine_scopes;
pub(crate) mod machine_state;
mod machine_step_control;
mod machine_try_fuse;
mod machine_unwind;
mod machine_unwind_ends;
#[forbid(unsafe_code)]
pub mod native;
pub(crate) mod opcode;
pub(crate) mod opcode_meta;
#[cfg(test)]
mod opcode_meta_tests;
mod opcode_pc;
mod opcode_refs;
mod opcode_remap;
mod opcode_sample;
mod opcode_types;
mod opcode_visit;
mod opt_closed_dict;
mod opt_closure_body;
mod opt_closure_hoist;
mod opt_closure_spec;
mod opt_const_eval;
mod opt_direct_body;
mod opt_direct_call;
mod opt_direct_rec;
mod opt_owned_proj;
mod opt_pc;
mod opt_remap;
mod opt_retag;
mod opt_scalar_handlers;
mod opt_scalar_pass;
mod opt_scalarize_call;
mod opt_scalarize_match;
mod opt_scalarize_ret;
mod opt_scalarize_synth;
mod opt_short_apply;
mod opt_short_body;
mod opt_slots;
mod opt_tail_fwd;
mod opt_try_fuse;
mod opt_unit_memo;
mod prepare;
mod prepare_fuse;
mod prepare_ops;
mod prepare_ops_async;
mod prepare_ops_data;
mod prepare_ops_handlers;
pub(crate) mod profile;
mod run_stats;
pub(crate) mod session;
pub(crate) mod session_step;
mod session_step_loop;
pub(crate) mod stepper;
mod stepper_debug;
mod stepper_loop;
mod stepper_pins;
mod stepper_state;
mod test_runner;

use flick_core::ir::memory::{Name, Program};

pub use crate::reference::{
    DiscoveredTest, OnlyMode, TestCaseResult, TestRunOptions, TestRunOutcome, format_forbid_only,
};
pub use disasm::{DisasmScope, disassemble};
pub use disasm_view::{
    DisasmFunction, DisasmGlobal, DisasmInstr, DisasmOp, DisasmPools, DisasmStats, DisasmView,
    inspect_disassembly,
};
pub use lean_cert::{TranslationCertificate, render_lean_certificates, translation_certificate};
#[cfg(feature = "vm-plugins")]
pub(crate) use machine_plugins::denied;
#[cfg(feature = "vm-plugins")]
pub use machine_plugins::{execute_main_with_plugins, prepare_with_plugins};
pub use machine_sandbox::{
    execute_sandboxed_main_program_outcome, execute_sandboxed_main_program_outcome_with_sink,
    execute_sandboxed_program_outcome,
};
pub(crate) use machine_sandbox_measured::execute_prepared_main_with_persistent_measured;
pub use machine_sandbox_measured::execute_sandboxed_main_program_outcome_with_sink_measured;
pub use opcode::{PrepareError, PrepareOpts, Prepared, PreparedStats};
pub(crate) use opt_closure_spec::MAX_SPEC_FUNCTIONS;
pub use prepare::{prepare, prepare_rooted, prepare_with_opts};
pub use profile::{DEFAULT_SAMPLE_INTERVAL, EngineMetrics, ProfileData, ProfileFrame};
pub use run_stats::RunStats;
pub use test_runner::{
    discover_prepared_tests, discover_tests_program_with_host, execute_prepared_tests,
    execute_prepared_tests_with_options, execute_tests_program, execute_tests_program_with_host,
    execute_tests_program_with_options,
};

use crate::reference::{Error, Executed, ExecutionReport, Heap, HostMode, ProgramOutcome, Value};
use crate::sandbox::verify_bytecode;
use crate::stdlib::ConsoleSink;

/// Prepares `program` for `entry` and executes it with caller-supplied
/// `arguments` on `heap`, returning the full [`ExecutionReport`].
///
/// # Errors
/// Returns [`PrepareError`] if `program` is invalid, `entry` is unknown, or
/// any reachable operation is unsupported on the Engine.
pub fn execute_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
) -> Result<ExecutionReport, PrepareError> {
    let image = prepare(program, entry)?;
    Ok(execute_prepared_outcome(
        heap,
        &image,
        arguments,
        fuel,
        HostMode::Deterministic,
    ))
}

/// Prepares `program` for `entry`, executes it with `arguments`, and requires
/// a normal returned value.
///
/// # Errors
/// Returns [`PrepareError`] on preparation failure; runtime failures are
/// returned inside the inner `Result<Executed, Error>`.
pub fn execute_program(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
) -> Result<Result<Executed, Error>, PrepareError> {
    let report = execute_program_outcome(heap, program, entry, arguments, fuel)?;
    Ok(success_only(heap, report))
}

/// Prepares `program` for `entry` and runs the `main` protocol (initializing
/// `entry`, optionally applying a returned closure to `Unit`, then optionally
/// awaiting a returned task once) using [`HostMode::Deterministic`].
///
/// # Errors
/// Returns [`PrepareError`] if `program` fails Engine preparation.
pub fn execute_main_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
) -> Result<ExecutionReport, PrepareError> {
    execute_main_program_outcome_with_host(heap, program, entry, fuel, HostMode::Deterministic)
}

/// Prepares `program` for `entry` and runs the `main` protocol under `host_mode`.
///
/// # Errors
/// Returns [`PrepareError`] if `program` fails Engine preparation.
pub fn execute_main_program_outcome_with_host(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
) -> Result<ExecutionReport, PrepareError> {
    execute_main_program_outcome_with_args(heap, program, entry, fuel, host_mode, Vec::new())
}

/// Prepares `program` for `entry` and runs the `main` protocol under `host_mode`
/// with forwarded CLI `program_args`.
///
/// # Errors
/// Returns [`PrepareError`] if `program` fails Engine preparation.
pub fn execute_main_program_outcome_with_args(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
) -> Result<ExecutionReport, PrepareError> {
    let image = prepare(program, entry)?;
    Ok(execute_prepared(
        heap,
        &image,
        Vec::new(),
        fuel,
        host_mode,
        program_args,
        true,
        None,
        None,
    ))
}

/// Prepares `program` for `entry` and runs the `main` protocol under `host_mode`
/// with forwarded CLI `program_args`, streaming console writes directly to
/// `console_sink` in execution order.
///
/// # Errors
/// Returns [`PrepareError`] if `program` fails Engine preparation.
pub fn execute_main_program_outcome_with_sink(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
) -> Result<ExecutionReport, PrepareError> {
    let image = prepare(program, entry)?;
    Ok(execute_prepared(
        heap,
        &image,
        Vec::new(),
        fuel,
        host_mode,
        program_args,
        true,
        Some(console_sink),
        None,
    ))
}

/// Prepares `program` for `entry` with root service layer `root` (`Σ₀`) and
/// runs the `main` protocol using [`HostMode::Deterministic`].
///
/// # Errors
/// Returns [`PrepareError`] if `program` fails Engine preparation.
pub fn execute_rooted_main_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
) -> Result<ExecutionReport, PrepareError> {
    execute_rooted_main_program_outcome_with_args(
        heap,
        program,
        entry,
        root,
        fuel,
        HostMode::Deterministic,
        Vec::new(),
    )
}

/// Prepares `program` for `entry` with root service layer `root` (`Σ₀`) and
/// runs the `main` protocol under `host_mode` with forwarded `program_args`.
///
/// # Errors
/// Returns [`PrepareError`] if `program` fails Engine preparation.
pub fn execute_rooted_main_program_outcome_with_args(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
) -> Result<ExecutionReport, PrepareError> {
    let image = prepare_rooted(program, entry, root)?;
    Ok(execute_prepared(
        heap,
        &image,
        Vec::new(),
        fuel,
        host_mode,
        program_args,
        true,
        None,
        None,
    ))
}

/// Prepares `program` for `entry` with root service layer `root` (`Σ₀`) and
/// runs the `main` protocol under `host_mode` with forwarded `program_args`,
/// streaming console writes directly to `console_sink` in execution order.
///
/// # Errors
/// Returns [`PrepareError`] if `program` fails Engine preparation.
#[expect(clippy::too_many_arguments, reason = "public execution entrypoint")]
pub fn execute_rooted_main_program_outcome_with_sink(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
) -> Result<ExecutionReport, PrepareError> {
    let image = prepare_rooted(program, entry, root)?;
    Ok(execute_prepared(
        heap,
        &image,
        Vec::new(),
        fuel,
        host_mode,
        program_args,
        true,
        Some(console_sink),
        None,
    ))
}

/// Prepares `program` for `entry`, runs the `main` protocol under
/// [`HostMode::Deterministic`], and requires a normal returned value.
///
/// # Errors
/// Returns [`PrepareError`] on preparation failure.
pub fn execute_main_program(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
) -> Result<Result<Executed, Error>, PrepareError> {
    let report = execute_main_program_outcome(heap, program, entry, fuel)?;
    Ok(success_only(heap, report))
}

/// Executes an already prepared Engine [`Prepared`] image with `arguments`.
pub fn execute_prepared_outcome(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
) -> ExecutionReport {
    execute_verified(heap, image, arguments, fuel, host_mode, false, None)
}

/// Runs a prepared image with arguments and returns execution-local Engine counters.
pub fn execute_prepared_outcome_measured(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
) -> (ExecutionReport, EngineMetrics) {
    let mut metrics = EngineMetrics::default();
    let report = execute_verified(
        heap,
        image,
        arguments,
        fuel,
        host_mode,
        false,
        Some(&mut metrics),
    );
    (report, metrics)
}

/// Executes an already prepared Engine [`Prepared`] image using the `main`
/// apply/await protocol.
pub fn execute_prepared_main_outcome_with_host(
    heap: &mut Heap,
    image: &Prepared,
    fuel: u64,
    host_mode: HostMode,
) -> ExecutionReport {
    execute_verified(heap, image, Vec::new(), fuel, host_mode, true, None)
}

/// Runs a prepared main program and returns counters for the complete apply/await protocol.
pub fn execute_prepared_main_outcome_measured(
    heap: &mut Heap,
    image: &Prepared,
    fuel: u64,
    host_mode: HostMode,
) -> (ExecutionReport, EngineMetrics) {
    let mut metrics = EngineMetrics::default();
    let report = execute_verified(
        heap,
        image,
        Vec::new(),
        fuel,
        host_mode,
        true,
        Some(&mut metrics),
    );
    (report, metrics)
}

/// Runs a prepared image with all runtime fast-path guards forced to miss,
/// returning the execution report and the Engine counters (including `guard_fallbacks`).
pub fn execute_prepared_outcome_with_guard_fail(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
) -> (ExecutionReport, EngineMetrics) {
    let mut metrics = EngineMetrics::default();
    let report = execute_verified_ex(
        heap,
        image,
        arguments,
        fuel,
        host_mode,
        false,
        Some(&mut metrics),
        true,
    );
    (report, metrics)
}

fn execute_verified(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    main_protocol: bool,
    metrics: Option<&mut EngineMetrics>,
) -> ExecutionReport {
    execute_verified_ex(
        heap,
        image,
        arguments,
        fuel,
        host_mode,
        main_protocol,
        metrics,
        false,
    )
}

#[expect(clippy::too_many_arguments, reason = "internal execution entrypoint")]
fn execute_verified_ex(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    main_protocol: bool,
    metrics: Option<&mut EngineMetrics>,
    force_guard_fail: bool,
) -> ExecutionReport {
    if let Err(err) = verify_bytecode(image) {
        let _ = heap.drop_values(arguments);
        return ExecutionReport {
            outcome: ProgramOutcome::Fault(Error::VerificationFailed(err.to_string())),
            stdout: String::new(),
            stderr: String::new(),
        };
    }
    execute_prepared_inner(
        heap,
        image,
        arguments,
        fuel,
        host_mode,
        Vec::new(),
        main_protocol,
        None,
        metrics,
        force_guard_fail,
    )
}

#[expect(clippy::too_many_arguments, reason = "internal execution entrypoint")]
fn execute_prepared(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    main_protocol: bool,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    metrics: Option<&mut EngineMetrics>,
) -> ExecutionReport {
    execute_prepared_inner(
        heap,
        image,
        arguments,
        fuel,
        host_mode,
        program_args,
        main_protocol,
        console_sink,
        metrics,
        false,
    )
}

#[expect(clippy::too_many_arguments, reason = "internal execution entrypoint")]
fn execute_prepared_inner(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    main_protocol: bool,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    metrics: Option<&mut EngineMetrics>,
    force_guard_fail: bool,
) -> ExecutionReport {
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
    let mut machine = machine::Machine::new(
        heap,
        image,
        arguments,
        fuel,
        host_mode,
        program_args,
        main_protocol,
    );
    machine.console_sink = console_sink;
    if force_guard_fail {
        machine.guard_mode = machine::GuardMode::ForceFail;
    }
    let result = machine.start_entry().and_then(|()| {
        if let Some(metrics) = metrics {
            let mut inst = profile::Instrumentation::new(None);
            inst.metrics.frames = machine.frames.len() as u64;
            machine.instrumentation = Some(Box::new(inst));
            let result = machine.run_instrumented();
            let inst = machine.instrumentation.take().expect("instrumented run");
            *metrics = inst.metrics;
            machine.record_reads.snapshot(metrics);
            result
        } else {
            machine.run()
        }
    });
    let outcome = machine.finish(result);
    ExecutionReport {
        outcome,
        stdout: machine.stdout,
        stderr: machine.stderr,
    }
}

pub(crate) use machine_native::execute_prepared_native_with_hooks;
pub(crate) use machine_sandbox::execute_prepared_sandboxed_native;
pub(crate) use machine_sandbox_measured::execute_prepared_sandboxed_native_measured;
pub(crate) use session::execute_session_prepared_native;
pub(crate) use test_runner::{
    execute_prepared_tests_native, execute_prepared_tests_with_options_native,
};

fn success_only(heap: &mut Heap, report: ExecutionReport) -> Result<Executed, Error> {
    match report.outcome {
        ProgramOutcome::Returned(value) => Ok(Executed {
            value,
            stdout: report.stdout,
        }),
        ProgramOutcome::Raised(value) => {
            heap.drop_value(value)?;
            Err(Error::UnhandledFailure)
        }
        ProgramOutcome::Failed(cause) => {
            let error = heap.cause_error(&cause);
            heap.drop_cause(cause)?;
            Err(error?)
        }
        ProgramOutcome::Fault(error) => Err(error),
    }
}
