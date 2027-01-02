//! Collection-size observation helpers and execution drivers for opt-in VM
//! profile recording (`#2565`).

use std::collections::{BTreeMap, VecDeque};

use flick_core::ir::memory::{Name, Program};
use flick_core::ir::vm_profile::VmProfile;
use flick_vm_core::flat::cold::ColdObject;
use flick_vm_core::flat::{
    FlatHeap, FlatVal, OBJ_BYTES, OBJ_FLAT_LIST, OBJ_LIST, OBJ_LIST_SLICE, OBJ_LOCAL_ARRAY,
    OBJ_STRING, OBJ_UTF16, word0_kind, word1_aux_id,
};
use flick_vm_core::{ExecutionReport, Heap, StringRef, next_execution_id};
use flick_vm_stdlib::{ConsoleSink, HostMode};

use super::super::flat_cold_boundary::{export_outcome_preserving_error, new_flat_heap_like};
use super::super::machine::Machine;
use super::super::machine_native::NativeRuntime;
use super::super::native::{self, BailoutHook, RegionBailoutHook, compile_prepared};
use super::super::opcode::{Instr, PoolNodeKind, PoolVal, PrepareError, PrepareOpts, Prepared};
use super::super::prepare::prepare_inner;
use super::super::profile::{Instrumentation, for_each_child_code_ref};
use super::super::verify_bytecode::verify_bytecode;
use super::{NativeAccel, ProfileRecordConfig, VmProfileRecorder};

/// Resolves every bytecode function index in `prepared` to its owning logical
/// `(module, name)` pair without lossy string splitting on dotted names.
pub(super) fn resolve_code_owners(prepared: &Prepared) -> Vec<(String, String)> {
    let mut global_owners: BTreeMap<usize, (String, String)> = BTreeMap::new();
    for (g_idx, &code_idx) in prepared.globals.iter().enumerate() {
        if let Some(name) = prepared.global_names.get(g_idx) {
            global_owners
                .entry(code_idx)
                .or_insert_with(|| (name.module.clone(), name.name.clone()));
        }
    }

    let mut attributed: BTreeMap<usize, (String, String)> = BTreeMap::new();
    let mut queue = VecDeque::new();
    for (&code_idx, owner) in &global_owners {
        attributed.insert(code_idx, owner.clone());
        queue.push_back(code_idx);
    }

    for func in &prepared.functions {
        for instr in &func.instructions {
            let (Instr::CallDirect(op) | Instr::TailCallDirect(op)) = instr else {
                continue;
            };
            if let Some(&(g_idx, _)) = op.guard_globals.first()
                && !attributed.contains_key(&op.code)
                && let Some(name) = prepared.global_names.get(g_idx)
            {
                attributed.insert(op.code, (name.module.clone(), name.name.clone()));
                queue.push_back(op.code);
            }
        }
    }

    while let Some(code_idx) = queue.pop_front() {
        let Some(parent_owner) = attributed.get(&code_idx).cloned() else {
            continue;
        };
        let Some(func) = prepared.functions.get(code_idx) else {
            continue;
        };
        for instr in &func.instructions {
            for_each_child_code_ref(instr, |child| {
                if !global_owners.contains_key(&child) && !attributed.contains_key(&child) {
                    attributed.insert(child, parent_owner.clone());
                    queue.push_back(child);
                }
            });
            if let Instr::LoadPool { pool_id, .. } = instr {
                visit_pool_codes(prepared, *pool_id, &mut |child| {
                    if !global_owners.contains_key(&child) && !attributed.contains_key(&child) {
                        attributed.insert(child, parent_owner.clone());
                        queue.push_back(child);
                    }
                });
            }
        }
    }

    (0..prepared.functions.len())
        .map(|code| {
            attributed
                .get(&code)
                .cloned()
                .unwrap_or_else(|| (String::new(), format!("f{code}")))
        })
        .collect()
}

fn visit_pool_codes(prepared: &Prepared, pool_id: usize, visit: &mut impl FnMut(usize)) {
    let Some(entry) = prepared.dict_pool.get(pool_id) else {
        return;
    };
    match &entry.kind {
        PoolNodeKind::Closure { code, captures } => {
            visit(*code);
            for val in captures {
                visit_pool_val(prepared, val, visit);
            }
        }
        PoolNodeKind::Dictionary { entries } => {
            for (_, _, val) in entries {
                visit_pool_val(prepared, val, visit);
            }
        }
        PoolNodeKind::Tagged { fields, .. } => {
            for val in fields {
                visit_pool_val(prepared, val, visit);
            }
        }
        PoolNodeKind::Record { fields, .. } => {
            for (_, val) in fields {
                visit_pool_val(prepared, val, visit);
            }
        }
    }
}

fn visit_pool_val(prepared: &Prepared, val: &PoolVal, visit: &mut impl FnMut(usize)) {
    match val {
        PoolVal::StaticClosure(code) => visit(*code),
        PoolVal::Node(sub_id) => visit_pool_codes(prepared, *sub_id, visit),
        PoolVal::Immediate(_) | PoolVal::String(_) => {}
    }
}

pub(super) const fn is_branch_instr(instr: &Instr) -> bool {
    matches!(
        instr,
        Instr::Branch { .. }
            | Instr::CompareBranch { .. }
            | Instr::ListGetBranch { .. }
            | Instr::StringCharCodeAtBranch { .. }
            | Instr::SeqNextBranch { .. }
            | Instr::HamtGetBranch { .. }
    )
}

pub(super) const fn branch_targets(instr: &Instr) -> Option<(usize, usize)> {
    match instr {
        Instr::Branch {
            then_pc, else_pc, ..
        }
        | Instr::CompareBranch {
            then_pc, else_pc, ..
        } => Some((*then_pc, *else_pc)),
        Instr::ListGetBranch {
            some_pc, none_pc, ..
        }
        | Instr::StringCharCodeAtBranch {
            some_pc, none_pc, ..
        }
        | Instr::SeqNextBranch {
            some_pc, none_pc, ..
        }
        | Instr::HamtGetBranch {
            some_pc, none_pc, ..
        } => Some((*some_pc, *none_pc)),
        _ => None,
    }
}

pub(super) fn is_alloc_instr(instr: &Instr) -> bool {
    match instr {
        Instr::Construct { .. }
        | Instr::Record { .. }
        | Instr::Update { .. }
        | Instr::Reuse { .. }
        | Instr::ReuseRecord { .. }
        | Instr::ClosureSpec(_)
        | Instr::Dictionary { .. }
        | Instr::VarMake { .. }
        | Instr::RefMake { .. }
        | Instr::ArenaAlloc { .. }
        | Instr::Task { .. }
        | Instr::GenerateStrict { .. }
        | Instr::GenerateLazy { .. }
        | Instr::BoxAggregate { .. } => true,
        Instr::Closure { captures, .. } => !captures.is_empty(),
        _ => false,
    }
}

pub(super) const fn is_suspend_instr(instr: &Instr) -> bool {
    matches!(
        instr,
        Instr::Perform { .. }
            | Instr::PerformScalar { .. }
            | Instr::PerformUnitMemo { .. }
            | Instr::Await { .. }
            | Instr::Yield { .. }
            | Instr::AsyncOp { .. }
    )
}

pub(super) fn observe_collection_len(
    instr: &Instr,
    base: usize,
    registers: &[FlatVal],
    heap: &FlatHeap,
) -> Option<usize> {
    let slot = match instr {
        Instr::ListGetBranch { list, .. }
        | Instr::ListSortBy { list, .. }
        | Instr::SeqOfList { list, .. } => Some(*list),
        Instr::StringCharCodeAtBranch { string, .. } => Some(*string),
        Instr::StringPredicate { subject, .. } => Some(*subject),
        Instr::HostIntrinsic { src, .. } => Some(*src),
        Instr::SeqOpen { source, .. } => Some(*source),
        Instr::ListCb { args, .. }
        | Instr::Primitive { args, .. }
        | Instr::LocalArray { args, .. } => args.iter().copied().find(|&s| {
            registers
                .get(base + s)
                .is_some_and(|&v| flat_collection_len(heap, v).is_some())
        }),
        _ => None,
    }?;
    let val = *registers.get(base + slot)?;
    flat_collection_len(heap, val)
}

fn flat_collection_len(heap: &FlatHeap, val: FlatVal) -> Option<usize> {
    if !val.is_ptr() {
        return None;
    }
    let ptr = heap.check_ptr(val).ok()?;
    let w0 = heap.word0(ptr);
    let w1 = heap.word1(ptr);
    match word0_kind(w0) {
        OBJ_LIST | OBJ_FLAT_LIST | OBJ_LIST_SLICE => {
            heap.list_view(val).ok().map(|(_, _, len)| len)
        }
        OBJ_BYTES => heap.bytes_len(val).ok(),
        OBJ_STRING | OBJ_UTF16 => heap.string_ref(val).ok().map(|s| match s {
            StringRef::Utf8(text, _) => text.len(),
            StringRef::Utf16(units) => units.len(),
        }),
        OBJ_LOCAL_ARRAY => heap.cold_get(word1_aux_id(w1)).and_then(|obj| match obj {
            ColdObject::LocalArray { fields, .. } => Some(fields.len()),
            _ => None,
        }),
        _ => None,
    }
}

enum PreparedImage {
    Bytecode(Box<Prepared>),
    Native(native::Prepared),
}

impl PreparedImage {
    fn bytecode(&self) -> &Prepared {
        match self {
            Self::Bytecode(image) => image,
            Self::Native(compiled) => &compiled.bytecode,
        }
    }

    const fn native(&self) -> Option<&native::Prepared> {
        match self {
            Self::Bytecode(_) => None,
            Self::Native(compiled) => Some(compiled),
        }
    }
}

/// Preparation options for opt-in VM profile recording: disables VM-specific
/// closure defunctionalization and short-apply rewriting so indirect closure
/// call sites remain observable to [`VmProfileRecorder`] while keeping all
/// verified bytecode and native-region invariants intact.
fn profile_prepare_opts() -> PrepareOpts {
    PrepareOpts {
        defunc_closures: false,
        short_apply: false,
        shared_tail_resume: false,
        ..PrepareOpts::default()
    }
}

/// Prepares and runs `entry` with opt-in VM profile recording enabled, returning
/// both the normal [`ExecutionReport`] and a canonical [`VmProfile`].
///
/// # Errors
/// Returns [`PrepareError`] if `program` fails Engine validation or preparation.
#[expect(
    clippy::too_many_arguments,
    reason = "public profile recording entrypoint"
)]
pub fn execute_main_program_recording_profile(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    native_accel: NativeAccel,
    config: &ProfileRecordConfig,
) -> Result<(ExecutionReport, VmProfile), PrepareError> {
    let image = prepare_inner(program, entry, None, profile_prepare_opts(), false, true)?;
    execute_prepared_recording_profile(
        heap,
        program,
        image,
        fuel,
        host_mode,
        program_args,
        console_sink,
        native_accel,
        config,
    )
}

/// Prepares and runs `entry` with root service layer `root` and opt-in VM
/// profile recording enabled, returning both [`ExecutionReport`] and [`VmProfile`].
///
/// # Errors
/// Returns [`PrepareError`] if `program` fails Engine validation or preparation.
#[expect(
    clippy::too_many_arguments,
    reason = "public rooted profile recording entrypoint"
)]
pub fn execute_rooted_main_program_recording_profile(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    native_accel: NativeAccel,
    config: &ProfileRecordConfig,
) -> Result<(ExecutionReport, VmProfile), PrepareError> {
    let image = prepare_inner(
        program,
        entry,
        Some(root),
        profile_prepare_opts(),
        false,
        true,
    )?;
    execute_prepared_recording_profile(
        heap,
        program,
        image,
        fuel,
        host_mode,
        program_args,
        console_sink,
        native_accel,
        config,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal profile recording driver"
)]
fn execute_prepared_recording_profile(
    heap: &mut Heap,
    program: &Program,
    image: Prepared,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    native_accel: NativeAccel,
    config: &ProfileRecordConfig,
) -> Result<(ExecutionReport, VmProfile), PrepareError> {
    let prepared = match native_accel {
        NativeAccel::Disabled => {
            verify_bytecode(&image).map_err(|err| PrepareError::Unsupported {
                code: 0,
                operation: format!("bytecode verification failed: {err}"),
                span: None,
            })?;
            PreparedImage::Bytecode(Box::new(image))
        }
        NativeAccel::Enabled => PreparedImage::Native(compile_prepared(image)?),
    };
    let bytecode = prepared.bytecode();
    let mut flat = new_flat_heap_like(heap);
    let (k_outcome, profile, stdout, stderr) = {
        let mut machine = Machine::new(
            &mut flat,
            bytecode,
            next_execution_id(),
            Vec::new(),
            fuel,
            host_mode,
            program_args,
            true,
        );
        machine.console_sink = console_sink;
        if let Some(compiled) = prepared.native() {
            machine.native = Some(NativeRuntime::new(
                &compiled.loops,
                &compiled.regions,
                BailoutHook::None,
                RegionBailoutHook::None,
            ));
        }
        let recorder = VmProfileRecorder::new(bytecode, &config.ir_sites);
        machine.instrumentation = Some(Box::new(Instrumentation::with_vm_recorder(recorder)));
        let result = machine.start_entry().and_then(|()| {
            if let Some(inst) = machine.instrumentation.as_deref_mut()
                && let Some(top) = machine.frames.last()
            {
                inst.on_enter(top.code);
            }
            machine.run_instrumented()
        });
        let inst = machine
            .instrumentation
            .take()
            .expect("recording machine carries instrumentation");
        let outcome = machine.finish(result);
        let profile = inst
            .into_vm_recorder()
            .expect("recording instrumentation carries recorder")
            .finish(config, bytecode, program, native_accel);
        (outcome, profile, machine.stdout, machine.stderr)
    };
    let outcome = export_outcome_preserving_error(&mut flat, heap, k_outcome);
    heap.merge_flat_heap(&flat);
    Ok((
        ExecutionReport {
            outcome,
            stdout,
            stderr,
        },
        profile,
    ))
}
