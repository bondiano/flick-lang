//! Persistent-session bytecode preparation, incremental hot-swap extension,
//! and session execution hooks for the Engine.

use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use flick_core::ir::memory::{self, CodeId, HostPrimitive, Intrinsic, Name, Program};

use crate::verify_bytecode;
use flick_vm_core::{DictLabelId, Error, ExecutionReport, Heap, ProgramOutcome, Value};
use flick_vm_kernel::value::KernelOutcome;
use flick_vm_stdlib::HostCallbacks;
use flick_vm_stdlib::HostMode;
use flick_vm_stdlib::session_types::SessionPersistentState;

use super::flat_cold_boundary::{
    export_outcome_with_seen, export_persistent_filtered, import_persistent_consuming,
    import_values_consuming, new_flat_heap_like,
};
use super::machine::Machine;
use super::machine_native::NativeRuntime;
use super::no_alloc::confirm_no_alloc;
use super::opcode::{PrepareError, PrepareOpts, Prepared, PreparedOp};
use super::prepare::{Interner, Lowering, Slots, apply_prepare_opts};
use crate::native::ExecutionCounters;
use crate::native::compiled::CompiledLoopTable;
use crate::native::region::CompiledRegionModule;
use crate::native::{BailoutHook, RegionBailoutHook};

pub use super::session_exec::execute_prepared_main_with_persistent;

fn make_prepared_ops(ops: Vec<(String, String)>) -> Vec<PreparedOp> {
    ops.into_iter()
        .map(|(effect, op)| {
            let console_fallback = if effect == "Host.Console" {
                match op.as_str() {
                    "stdout_line" => Some(Intrinsic::PrintLine),
                    "stdout_write" => Some(Intrinsic::Host(HostPrimitive::StdoutWrite)),
                    "stderr_line" => Some(Intrinsic::Host(HostPrimitive::StderrLine)),
                    _ => None,
                }
            } else {
                None
            };
            PreparedOp {
                effect,
                op,
                console_fallback,
            }
        })
        .collect()
}

fn interner_from_vec<T: Ord + Clone>(values: Vec<T>) -> Interner<T> {
    let entries = values
        .iter()
        .enumerate()
        .map(|(idx, v)| (v.clone(), idx))
        .collect();
    Interner { entries, values }
}

/// Validates `program` and prepares an Engine register bytecode image for
/// `entry`, optional `root`, and any `extra_codes` (such as live heap closures
/// created by earlier session phrases).
///
/// # Errors
/// Returns [`PrepareError`] if `program` is invalid, an entry is missing, or
/// any reachable operation is unsupported on the Engine.
pub fn prepare_session(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    extra_codes: &BTreeSet<CodeId>,
) -> Result<Prepared, PrepareError> {
    prepare_session_with_opts(program, entry, root, extra_codes, PrepareOpts::all())
}

/// Validates `program` and prepares a session/warm-image Engine register bytecode
/// image with explicit preparation optimization options `opts`.
///
/// # Errors
/// Returns [`PrepareError`] if `program` is invalid, an entry is missing, or
/// any reachable operation is unsupported on the Engine.
pub fn prepare_session_with_opts(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    extra_codes: &BTreeSet<CodeId>,
    opts: PrepareOpts,
) -> Result<Prepared, PrepareError> {
    prepare_session_inner(program, entry, root, extra_codes, opts, false)
}

/// Prepares a session entry with `plugin:<id>` foreign calls enabled so
/// `VmSession` can run plugin preparation passes before bytecode verification.
#[cfg(feature = "vm-plugins")]
pub fn prepare_session_for_plugins(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    extra_codes: &BTreeSet<CodeId>,
) -> Result<Prepared, PrepareError> {
    prepare_session_inner(program, entry, root, extra_codes, PrepareOpts::all(), true)
}

/// Like [`prepare_session_for_plugins`] with explicit preparation options.
#[cfg(feature = "vm-plugins")]
pub fn prepare_session_for_plugins_with_opts(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    extra_codes: &BTreeSet<CodeId>,
    opts: PrepareOpts,
) -> Result<Prepared, PrepareError> {
    prepare_session_inner(program, entry, root, extra_codes, opts, true)
}

fn prepare_session_inner(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    extra_codes: &BTreeSet<CodeId>,
    opts: PrepareOpts,
    plugins: bool,
) -> Result<Prepared, PrepareError> {
    memory::validate_program(program).map_err(PrepareError::Invalid)?;
    let initializers: BTreeMap<_, _> = program
        .globals
        .iter()
        .map(|global| (global.name.clone(), global.initializer))
        .collect();
    if !initializers.contains_key(entry) {
        return Err(PrepareError::UnknownEntry(entry.clone()));
    }
    if let Some(root_name) = root
        && !initializers.contains_key(root_name)
    {
        return Err(PrepareError::UnknownEntry(root_name.clone()));
    }
    let mut lowering = Lowering {
        record_read_sites: Slots::default(),
        program,
        initializers,
        codes: Interner::default(),
        globals: Interner::default(),
        tags: Interner::default(),
        dictionary_fields: Interner::default(),
        loops: Interner::default(),
        operations: Interner::default(),
        #[cfg(not(target_arch = "wasm32"))]
        native_calls: Vec::new(),
        fuse: opts.fuse,
        plugins,
        #[cfg(not(target_arch = "wasm32"))]
        native_ffi: true,
    };
    let entry_id = lowering.intern_global(entry);
    let root_id = root.map(|root_name| lowering.intern_global(root_name));
    for &code in extra_codes {
        if program.functions.contains_key(&code) {
            lowering.codes.intern(code);
        }
    }
    let mut functions = Vec::new();
    while let Some(&code) = lowering.codes.values.get(functions.len()) {
        functions.push(lowering.prepare_function(code, &program.functions[&code])?);
    }
    let globals: Vec<usize> = lowering
        .globals
        .values
        .iter()
        .map(|name| lowering.codes.entries[&lowering.initializers[name]])
        .collect();
    let dictionary_fields = lowering.dictionary_fields.values;
    let dictionary_label_ids = dictionary_fields
        .iter()
        .map(|s| DictLabelId::intern(s))
        .collect();
    let mut prepared = Prepared {
        functions,
        record_read_sites: lowering.record_read_sites.count,
        ir_codes: lowering.codes.values,
        code_indices: lowering.codes.entries,
        globals,
        global_names: lowering.globals.values,
        entry: entry_id,
        root: root_id,
        tags: lowering.tags.values,
        dictionary_fields,
        dictionary_label_ids,
        loops: lowering.loops.values,
        operations: make_prepared_ops(lowering.operations.values),
        #[cfg(not(target_arch = "wasm32"))]
        native_calls: lowering.native_calls,
        dict_pool: Vec::new(),
        spec_origins: BTreeMap::new(),
        spec_recipes: BTreeMap::new(),
        scalar_arms: BTreeMap::new(),
        scalar_try_callees: BTreeMap::new(),
        pure_unit_arms: BTreeMap::new(),
        binary_closures: BTreeMap::new(),
        c_structs: program.c_structs.clone(),
        flat_tables: super::flat_tables::FlatPreparedTables::default(),
    };
    apply_prepare_opts(&mut prepared, opts, true);
    confirm_no_alloc(program, &mut prepared)?;
    Ok(prepared)
}

/// Extends an already-prepared Engine image in place after a hot swap while
/// preserving every existing function index, instruction offset, and table
/// index so suspended frames continue executing old code untouched.
///
/// Newly swapped globals have their initializer code indices updated and all
/// newly reachable replacement functions are compiled, fused, appended, and
/// verified through [`verify_bytecode`].
#[expect(
    clippy::too_many_lines,
    reason = "incremental hot-swap bytecode image extension"
)]
pub fn extend_prepared(
    prepared: &mut Prepared,
    program: &Program,
    target_globals: &[Name],
    extra_codes: &BTreeSet<CodeId>,
) -> Result<(), PrepareError> {
    memory::validate_program(program).map_err(PrepareError::Invalid)?;
    let initializers: BTreeMap<_, _> = program
        .globals
        .iter()
        .map(|global| (global.name.clone(), global.initializer))
        .collect();
    for name in &prepared.global_names {
        if !initializers.contains_key(name) {
            return Err(PrepareError::UnknownEntry(name.clone()));
        }
    }
    for name in target_globals {
        if !initializers.contains_key(name) {
            return Err(PrepareError::UnknownEntry(name.clone()));
        }
    }

    let op_pairs: Vec<(String, String)> = prepared
        .operations
        .iter()
        .map(|op| (op.effect.clone(), op.op.clone()))
        .collect();
    let mut lowering = Lowering {
        record_read_sites: Slots {
            count: prepared.record_read_sites,
            ..Slots::default()
        },
        program,
        initializers,
        codes: interner_from_vec(prepared.ir_codes.clone()),
        globals: interner_from_vec(prepared.global_names.clone()),
        tags: interner_from_vec(prepared.tags.clone()),
        dictionary_fields: interner_from_vec(prepared.dictionary_fields.clone()),
        loops: interner_from_vec(prepared.loops.clone()),
        operations: interner_from_vec(op_pairs),
        #[cfg(not(target_arch = "wasm32"))]
        native_calls: prepared.native_calls.clone(),
        fuse: true,
        plugins: false,
        #[cfg(not(target_arch = "wasm32"))]
        native_ffi: true,
    };

    for name in &prepared.global_names {
        lowering.codes.intern(lowering.initializers[name]);
    }
    for name in target_globals {
        lowering.intern_global(name);
    }
    for &code in extra_codes {
        if program.functions.contains_key(&code) {
            lowering.codes.intern(code);
        }
    }

    let mut functions = prepared.functions.clone();
    while let Some(&code) = lowering.codes.values.get(functions.len()) {
        functions.push(lowering.prepare_function(code, &program.functions[&code])?);
    }
    let globals: Vec<usize> = lowering
        .globals
        .values
        .iter()
        .map(|name| lowering.codes.entries[&lowering.initializers[name]])
        .collect();

    let dictionary_fields = lowering.dictionary_fields.values;
    let dictionary_label_ids = dictionary_fields
        .iter()
        .map(|s| DictLabelId::intern(s))
        .collect();
    let mut candidate = Prepared {
        functions,
        record_read_sites: lowering.record_read_sites.count,
        ir_codes: lowering.codes.values,
        code_indices: lowering.codes.entries,
        globals,
        global_names: lowering.globals.values,
        entry: prepared.entry,
        root: prepared.root,
        tags: lowering.tags.values,
        dictionary_fields,
        dictionary_label_ids,
        loops: lowering.loops.values,
        operations: make_prepared_ops(lowering.operations.values),
        #[cfg(not(target_arch = "wasm32"))]
        native_calls: lowering.native_calls,
        dict_pool: prepared.dict_pool.clone(),
        spec_origins: prepared.spec_origins.clone(),
        spec_recipes: prepared.spec_recipes.clone(),
        scalar_arms: prepared.scalar_arms.clone(),
        scalar_try_callees: prepared.scalar_try_callees.clone(),
        pure_unit_arms: prepared.pure_unit_arms.clone(),
        binary_closures: prepared.binary_closures.clone(),
        c_structs: program.c_structs.clone(),
        flat_tables: super::flat_tables::FlatPreparedTables::default(),
    };
    confirm_no_alloc(program, &mut candidate)?;
    if let Err(err) = verify_bytecode(&candidate) {
        return Err(PrepareError::Unsupported {
            code: 0,
            operation: format!("bytecode verification failed: {err}"),
            span: None,
        });
    }
    *prepared = candidate;
    prepared.rebuild_flat_tables();
    Ok(())
}

/// Executes a verified Engine [`Prepared`] image against persistent session
/// globals, cells, and lazies, with optional unary `arguments`.
#[allow(clippy::too_many_arguments)]
pub fn execute_session_prepared<'h>(
    heap: &'h mut Heap,
    image: &Prepared,
    execution: usize,
    persistent: &mut SessionPersistentState,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    host_callbacks: Option<&'h mut (dyn HostCallbacks + 'static)>,
) -> ExecutionReport {
    execute_session_prepared_inner(
        heap,
        image,
        None,
        execution,
        persistent,
        entry,
        arguments,
        fuel,
        host_mode,
        host_callbacks,
    )
    .0
}

/// Executes a verified native session image (compiled loops + pure regions)
/// against persistent session state and returns deterministic execution counters.
#[allow(clippy::too_many_arguments)]
pub fn execute_session_prepared_native<'h>(
    heap: &'h mut Heap,
    image: &Prepared,
    loops: &CompiledLoopTable,
    regions: &CompiledRegionModule,
    execution: usize,
    persistent: &mut SessionPersistentState,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    host_callbacks: Option<&'h mut (dyn HostCallbacks + 'static)>,
    hook: BailoutHook,
    region_hook: RegionBailoutHook,
) -> (ExecutionReport, ExecutionCounters) {
    execute_session_prepared_inner(
        heap,
        image,
        Some(NativeRuntime::new(loops, regions, hook, region_hook)),
        execution,
        persistent,
        entry,
        arguments,
        fuel,
        host_mode,
        host_callbacks,
    )
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn execute_session_prepared_inner<'p, 'h>(
    heap: &'h mut Heap,
    image: &'p Prepared,
    native: Option<NativeRuntime<'p>>,
    execution: usize,
    persistent: &mut SessionPersistentState,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    host_callbacks: Option<&'h mut (dyn HostCallbacks + 'static)>,
) -> (ExecutionReport, ExecutionCounters) {
    if let Err(err) = verify_bytecode(image) {
        let _ = heap.drop_values(arguments);
        return (
            ExecutionReport {
                outcome: ProgramOutcome::Fault(Error::VerificationFailed(err.to_string())),
                stdout: String::new(),
                stderr: String::new(),
            },
            ExecutionCounters::default(),
        );
    }
    let Some(entry_id) = image.global_names.iter().position(|n| n == entry) else {
        let _ = heap.drop_values(arguments);
        return (
            ExecutionReport {
                outcome: ProgramOutcome::Fault(Error::UnknownGlobal(entry.clone())),
                stdout: String::new(),
                stderr: String::new(),
            },
            ExecutionCounters::default(),
        );
    };
    if let Err(err) = heap.ensure_owned(&arguments) {
        return (
            ExecutionReport {
                outcome: ProgramOutcome::Fault(err),
                stdout: String::new(),
                stderr: String::new(),
            },
            ExecutionCounters::default(),
        );
    }
    if let Err(err) = heap.admit_values(&arguments) {
        let _ = heap.drop_values(arguments);
        return (
            ExecutionReport {
                outcome: ProgramOutcome::Fault(err),
                stdout: String::new(),
                stderr: String::new(),
            },
            ExecutionCounters::default(),
        );
    }
    let mut flat = new_flat_heap_like(heap);
    let flat_args = match import_values_consuming(heap, &mut flat, arguments) {
        Ok(args) => args,
        Err(err) => {
            let _ = flat.finish();
            return (
                ExecutionReport {
                    outcome: ProgramOutcome::Fault(err),
                    stdout: String::new(),
                    stderr: String::new(),
                },
                ExecutionCounters::default(),
            );
        }
    };
    let (flat_globals, flat_cells, flat_lazies) =
        match import_persistent_consuming(heap, &mut flat, image, persistent) {
            Ok(loaded) => loaded,
            Err(err) => {
                let _ = flat.drop_values(flat_args);
                let _ = flat.finish();
                return (
                    ExecutionReport {
                        outcome: ProgramOutcome::Fault(err),
                        stdout: String::new(),
                        stderr: String::new(),
                    },
                    ExecutionCounters::default(),
                );
            }
        };
    let (k_outcome, counters, out_st, stdout, stderr) = {
        let mut machine = Machine::new(
            &mut flat,
            image,
            flat_args,
            fuel,
            host_mode,
            Vec::new(),
            false,
        );
        machine.set_execution(execution);
        machine.host_callbacks = host_callbacks;
        machine.native = native;
        machine.globals = flat_globals;
        machine.cells = flat_cells;
        machine.lazies = flat_lazies;
        machine.native_ffi = persistent.native_ffi.clone();
        #[cfg(feature = "vm-plugins")]
        {
            machine.plugins = persistent.plugins.clone();
        }
        let result = machine
            .start_global_top(entry_id)
            .and_then(|()| machine.run());
        let outcome = match result.and_then(|exit| machine.report_exit(exit)) {
            Ok(outcome) => outcome,
            Err(error) => KernelOutcome::Fault(error),
        };
        let norm_res = machine.normalize_session_closures();
        let g = mem::take(&mut machine.globals);
        let c = mem::take(&mut machine.cells);
        let l = mem::take(&mut machine.lazies);
        persistent.native_ffi.extend(&machine.native_ffi);
        let (rg, rc, rl, out_st) = export_persistent_filtered(
            machine.heap,
            heap,
            machine.image,
            g,
            c,
            l,
            None,
            None,
            None,
            persistent,
        );
        machine.globals = rg;
        machine.cells = rc;
        machine.lazies = rl;
        let counters = machine.take_counters();
        let outcome = if let Err(error) = norm_res.and_then(|()| machine.cleanup()) {
            match outcome {
                KernelOutcome::Returned(v) | KernelOutcome::Raised(v) => {
                    let _ = machine.heap.drop_val(v);
                }
                KernelOutcome::Failed(c) => {
                    let _ = machine.heap.drop_cause(c);
                }
                KernelOutcome::Fault(_) => {}
            }
            KernelOutcome::Fault(error)
        } else {
            outcome
        };
        (outcome, counters, out_st, machine.stdout, machine.stderr)
    };
    let outcome = export_outcome_with_seen(&mut flat, heap, k_outcome, out_st);
    if let Ok(stats) = flat.finish() {
        heap.merge_external_stats(&stats, flat.peak_live_bytes());
    }
    (
        ExecutionReport {
            outcome,
            stdout,
            stderr,
        },
        counters,
    )
}
