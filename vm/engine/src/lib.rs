//! Engine register bytecode VM (`flick-ir/src/memory/`). `#![forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

pub mod block_table;
mod bridge_arenas;
mod bridge_async_ends;
mod bridge_cleanup;
mod bridge_continuations;
mod bridge_coords;
mod bridge_ffi;
mod bridge_fibers;
mod bridge_generators;
mod bridge_groups;
mod bridge_handlers;
mod bridge_host_wait;
mod bridge_layers;
mod bridge_lazy;
mod bridge_recovery;
mod bridge_resources;
mod bridge_scheduler;
mod bridge_scopes;
mod bridge_unwind;
mod bridge_unwind_ends;
pub mod bytecode_fuzz;
mod disasm;
mod disasm_instr;
mod disasm_instr_opt;
mod disasm_view;
#[cfg(feature = "vm-plugins")]
mod entry_plugins;
mod entry_sandbox;
mod flat_cold_boundary;
mod flat_hamt;
mod flat_hamt_hash;
mod flat_hamt_nodes;
mod flat_hamt_tree;
mod flat_list;
mod flat_persist_sync;
mod flat_queue;
mod flat_queue_take;
mod flat_scalar;
mod flat_string;
pub mod flat_tables;
mod flat_transient_hamt;
mod flat_transient_ring;
mod flat_transient_trie;
mod flat_transient_trie_ops;
mod kernel_bridge;
mod lean_cert;
mod lean_cert_instr;
mod lean_cert_instr_opt;
mod lean_cert_ir;
#[cfg(test)]
mod lean_cert_samples;
#[cfg(test)]
mod lean_cert_tests;
mod machine;
mod machine_attention;
mod machine_call;
mod machine_callbacks;
mod machine_cli;
mod machine_closure_spec;
mod machine_concurrency;
mod machine_dict;
mod machine_direct;
mod machine_drive;
mod machine_entry;
mod machine_fast_loop;
mod machine_fast_match;
mod machine_frame;
mod machine_list_cb;
mod machine_list_sort;
mod machine_native;
#[cfg(feature = "wasm-region-emit")]
mod machine_native_region;
mod machine_ops;
mod machine_ops_cold;
mod machine_ops_data;
mod machine_record_fields;
#[cfg(feature = "wasm-region-emit")]
mod machine_region_backoff;
mod machine_regs;
pub use flick_vm_kernel::scalar_handlers as machine_scalar_handlers;
mod machine_state;
mod machine_step_control;
mod machine_try_fuse;
pub mod native;
mod no_alloc;
mod no_alloc_steps;
pub use no_alloc::confirm_no_alloc;
pub mod opcode;
pub mod opcode_meta;
#[cfg(test)]
mod opcode_meta_tests;
mod opcode_ops;
mod opcode_pc;
mod opcode_refs;
mod opcode_remap;
mod opcode_sample;
mod opcode_sample_opt;
mod opcode_types;
mod opcode_visit;
mod opt_adt_fuse;
mod opt_adt_fuse_clean;
mod opt_adt_fuse_filter;
mod opt_adt_fuse_splice;
mod opt_auto_arena;
mod opt_auto_arena_scan;
mod opt_closed_dict;
mod opt_closure_body;
mod opt_closure_hoist;
mod opt_closure_spec;
mod opt_const_eval;
mod opt_defunc;
mod opt_dict_spec;
mod opt_dict_spec_body;
mod opt_direct_binary;
mod opt_direct_body;
mod opt_direct_call;
mod opt_direct_pool;
mod opt_direct_rec;
mod opt_hamt_get;
mod opt_join_calls;
mod opt_list_get;
mod opt_list_get_inline;
mod opt_match_unpack;
mod opt_ord_branch;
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
mod opt_seq_next;
mod opt_short_apply;
mod opt_short_body;
mod opt_slots;
mod opt_suspension;
mod opt_switch_tag;
mod opt_synth;
mod opt_tagged_return;
mod opt_tagged_return_synth;
mod opt_tail_fwd;
mod opt_try_fuse;
mod opt_unit_memo;
mod prepare;
mod prepare_fuse;
mod prepare_ops;
mod prepare_ops_async;
mod prepare_ops_data;
mod prepare_ops_handlers;
pub mod profile;
mod run_stats;
pub mod session;
mod session_exec;
pub mod session_step;
mod session_step_loop;
pub mod stepper;
mod stepper_debug;
mod stepper_loop;
mod stepper_pins;
mod stepper_state;
mod test_runner;
pub mod verify_bytecode;
mod verify_bytecode_ctrl;
mod verify_bytecode_instr;
mod verify_bytecode_opt;
mod verify_bytecode_opt_tables;
pub mod worker_support;

use flick_core::ir::memory::{Name, Program};

pub use disasm::{DisasmScope, disassemble};
pub use disasm_view::{
    DisasmFunction, DisasmGlobal, DisasmInstr, DisasmOp, DisasmPools, DisasmStats, DisasmView,
    inspect_disassembly,
};
#[cfg(feature = "vm-plugins")]
pub use entry_plugins::{
    denied, execute_prepared_main_with_plugins, execute_prepared_main_with_plugins_and_services,
    prepare_for_plugins,
};
pub use entry_sandbox::{
    execute_prepared_main_with_persistent_measured, execute_sandboxed_main_program_outcome,
    execute_sandboxed_main_program_outcome_with_sink,
    execute_sandboxed_main_program_outcome_with_sink_measured, execute_sandboxed_program_outcome,
};
pub use flick_vm_core::TestCaseResult;
pub use flick_vm_stdlib::test_helpers::{
    DiscoveredTest, OnlyMode, TestRunOptions, TestRunOutcome, format_forbid_only,
};
pub use lean_cert::{TranslationCertificate, render_lean_certificates, translation_certificate};
pub use opcode::{PrepareError, PrepareOpts, Prepared, PreparedStats};
pub use opt_synth::{MAX_SPEC_FUNCTIONS, MAX_SYNTH_FUNCTIONS};
pub use prepare::{prepare, prepare_rooted, prepare_with_opts};
pub use profile::{DEFAULT_SAMPLE_INTERVAL, EngineMetrics, ProfileData, ProfileFrame};
pub use run_stats::RunStats;
pub use test_runner::{
    discover_prepared_tests, discover_tests_program_with_host, execute_prepared_tests,
    execute_prepared_tests_with_options, execute_tests_program, execute_tests_program_with_host,
    execute_tests_program_with_options,
};
#[cfg(feature = "vm-plugins")]
pub use test_runner::{discover_prepared_tests_with_plugins, execute_prepared_tests_with_plugins};
pub use verify_bytecode::{BytecodeVerifyError, verify_bytecode};
pub use worker_support::{
    HttpWorkerHook, WorkerSession, default_http_worker_hook, register_http_worker_hook,
};

use flick_vm_core::{
    Error, Executed, ExecutionReport, Heap, ProgramOutcome, Value, next_execution_id,
};
use flick_vm_stdlib::{ConsoleSink, HostMode};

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

/// Runs a prepared image with runtime fast-path guards forced to miss.
pub fn execute_prepared_outcome_with_guard_fail(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
) -> (ExecutionReport, EngineMetrics) {
    let mut m = EngineMetrics::default();
    let r = execute_verified_ex(
        heap,
        image,
        arguments,
        fuel,
        host_mode,
        false,
        Some(&mut m),
        true,
    );
    (r, m)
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
    mut metrics: Option<&mut EngineMetrics>,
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
    let mut flat = flat_cold_boundary::new_flat_heap_like(heap);
    let flat_args = match flat_cold_boundary::import_values_consuming(heap, &mut flat, arguments) {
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
    let (k_outcome, stdout, stderr) = {
        let mut machine = machine::Machine::new(
            &mut flat,
            image,
            next_execution_id(),
            flat_args,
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
            if let Some(m) = metrics.as_deref_mut() {
                let mut inst = profile::Instrumentation::new(None);
                inst.metrics.frames = machine.frames.len() as u64;
                machine.instrumentation = Some(Box::new(inst));
                let result = machine.run_instrumented();
                let inst = machine.instrumentation.take().expect("instrumented run");
                *m = inst.metrics;
                machine.record_reads.snapshot(m);
                result
            } else {
                machine.run()
            }
        });
        let outcome = machine.finish(result);
        if let Some(m) = metrics {
            profile::snapshot_heap_metrics(machine.heap, m);
        }
        (outcome, machine.stdout, machine.stderr)
    };
    let outcome = flat_cold_boundary::export_outcome_preserving_error(&mut flat, heap, k_outcome);
    if let Ok(stats) = flat.finish() {
        heap.merge_external_stats(&stats, flat.peak_live_bytes());
    }
    ExecutionReport {
        outcome,
        stdout,
        stderr,
    }
}

pub use entry_sandbox::{
    execute_prepared_sandboxed_native, execute_prepared_sandboxed_native_measured,
};
pub use machine_native::execute_prepared_native_with_hooks;
pub use session::execute_session_prepared_native;
pub use test_runner::{execute_prepared_tests_native, execute_prepared_tests_with_options_native};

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
