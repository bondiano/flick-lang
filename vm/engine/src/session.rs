//! Persistent-session bytecode preparation, incremental hot-swap extension,
//! and session execution hooks for the Engine.

use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use flick_core::ir::memory::{self, CodeId, HostPrimitive, Intrinsic, Name, Program};

use crate::verify_bytecode;
use flick_vm_core::sandbox::SandboxConfig;
use flick_vm_core::{DictLabelId, Error, ExecutionReport, Heap, ProgramOutcome, Value};
use flick_vm_stdlib::HostMode;
use flick_vm_stdlib::session_types::SessionPersistentState;
use flick_vm_stdlib::{ConsoleSink, HostCallbacks};

use super::machine::{GlobalOrigin, GlobalState, Machine, RegVal};
use super::machine_native::NativeRuntime;
use super::opcode::{PrepareError, PrepareOpts, Prepared, PreparedOp};
use super::prepare::{Interner, Lowering, Slots, apply_prepare_opts};
use crate::native::ExecutionCounters;
use crate::native::compiled::CompiledLoopTable;
use crate::native::region::CompiledRegionModule;
use crate::native::{BailoutHook, RegionBailoutHook};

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
        plugins: false,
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
    };
    apply_prepare_opts(&mut prepared, opts, true);
    Ok(prepared)
}

/// Extends an already-prepared Engine image in place after a hot swap while
/// preserving every existing function index, instruction offset, and table
/// index so suspended frames continue executing old code untouched.
///
/// Newly swapped globals have their initializer code indices updated and all
/// newly reachable replacement functions are compiled, fused, appended, and
/// verified through [`verify_bytecode`].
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
    let candidate = Prepared {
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
    };
    if let Err(err) = verify_bytecode(&candidate) {
        return Err(PrepareError::Unsupported {
            code: 0,
            operation: format!("bytecode verification failed: {err}"),
            span: None,
        });
    }
    *prepared = candidate;
    Ok(())
}

pub(super) fn load_persistent_into_machine(
    machine: &mut Machine<'_, '_>,
    persistent: &mut SessionPersistentState,
) {
    let image = machine.image;
    machine
        .globals
        .resize_with(image.globals.len(), || GlobalState::Empty);
    for (idx, name) in image.global_names.iter().enumerate() {
        if let Some(val) = persistent.globals.remove(name) {
            machine.globals[idx] = GlobalState::Ready(RegVal::from_value(val));
        } else {
            machine.globals[idx] = GlobalState::Empty;
        }
    }
    machine.cells = mem::take(&mut persistent.cells);
    machine.lazies = mem::take(&mut persistent.lazies);
    machine.native_ffi = persistent.native_ffi.clone();
}

pub(super) fn save_persistent_from_machine(
    machine: &mut Machine<'_, '_>,
    persistent: &mut SessionPersistentState,
) {
    let globals = mem::take(&mut machine.globals);
    for (idx, state) in globals.into_iter().enumerate() {
        if let GlobalState::Ready(reg) = state {
            let val = machine.materialize_reg(reg);
            let name = machine.image.global_names[idx].clone();
            persistent.globals.insert(name, val);
        }
    }
    persistent.cells = mem::take(&mut machine.cells);
    persistent.lazies = mem::take(&mut machine.lazies);
    persistent.native_ffi.extend(&machine.native_ffi);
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

#[allow(clippy::too_many_arguments)]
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
    let mut machine = Machine::new(heap, image, arguments, fuel, host_mode, Vec::new(), false);
    machine.execution = execution;
    machine.host_callbacks = host_callbacks;
    machine.native = native;
    load_persistent_into_machine(&mut machine, persistent);
    let result = machine
        .start_global_top(entry_id)
        .and_then(|()| machine.run());
    let outcome = match result.and_then(|exit| machine.report_exit(exit)) {
        Ok(outcome) => outcome,
        Err(error) => ProgramOutcome::Fault(error),
    };
    save_persistent_from_machine(&mut machine, persistent);
    let counters = machine.native.take().map_or_default(|t2| t2.counters);
    let norm_res = machine.normalize_session_closures();
    let outcome = if let Err(error) = norm_res.and_then(|()| machine.cleanup()) {
        let _ = outcome.release(machine.heap);
        ProgramOutcome::Fault(error)
    } else {
        outcome
    };
    (
        ExecutionReport {
            outcome,
            stdout: machine.stdout,
            stderr: machine.stderr,
        },
        counters,
    )
}

/// Executes a prepared standalone `main` program on the Engine (or native code when
/// `native` is supplied), seeding any pre-initialized globals, cells, and
/// lazies restored from a warm [`crate::image::VmImage`] and releasing every
/// restored root cleanly on shutdown.
#[expect(
    clippy::too_many_arguments,
    reason = "standalone warm-image execution inputs"
)]
pub fn execute_prepared_main_with_persistent(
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
) -> ExecutionReport {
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
            return ExecutionReport {
                outcome,
                stdout: machine.stdout,
                stderr: machine.stderr,
            };
        }
    }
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
