//! Zero-cost-when-off Engine execution counters and deterministic instruction-interval
//! stack profiler for REPL `:time` and `:profile` (`#1020`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::{CodeId, MemorySpan, Name};

use crate::verify_bytecode::verify_bytecode;
use flick_vm_core::flat::cold::ColdObject;
use flick_vm_core::flat::{
    FlatHeap, FlatVal, MarshalInState, OBJ_COLD, import_value, word0_kind, word1_aux_id,
};
use flick_vm_core::{Data, Error, ExecutionReport, Heap, ProgramOutcome, Value};
use flick_vm_kernel::value::{KernelLanguageExit, KernelOutcome};
use flick_vm_stdlib::HostMode;
use flick_vm_stdlib::session_types::SessionPersistentState;

use super::flat_cold_boundary::{export_outcome_with_seen, new_flat_heap_like};
use super::flat_persist_sync::{PersistSync, drop_flat_outcome};
use super::machine::{End, Frame, Machine, MemoRestore, Provider};
use super::opcode::{Instr, Prepared};
use super::profile_record::VmProfileRecorder;

/// Default instruction-dispatch sampling interval for `:profile`.
pub const DEFAULT_SAMPLE_INTERVAL: u64 = 64;

/// VM dispatch, frame, record-cache, heap, and scratch-arena counters (`:time`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EngineMetrics {
    pub dispatches: u64,
    pub frames: u64,
    pub native_region_entries: u64,
    pub record_slot_reads: u64,
    pub record_slot_fallbacks: u64,
    pub record_name_reads: u64,
    pub record_label_comparisons: u64,
    pub record_cache_hits: u64,
    pub record_cache_misses: u64,
    pub record_cache_entries: u64,
    pub record_cache_bytes: u64,
    pub record_cache_allocations: u64,
    pub guard_fallbacks: u64,
    pub indirect_applies: u64,
    pub heap_allocations: u64,
    pub heap_dups: u64,
    pub heap_drops: u64,
    pub heap_peak_live_bytes: u64,
    /// Bounded scratch-arena counters (`#2564`).
    pub scratch_scopes_opened: u64,
    pub scratch_scope_resets: u64,
    pub scratch_allocs: u64,
    pub scratch_rc_ops_skipped: u64,
    pub scratch_finalizers_run: u64,
    pub scratch_spike_slabs_freed: u64,
    pub scratch_peak_bytes: u64,
}

pub(super) fn snapshot_heap_metrics(flat: &FlatHeap, metrics: &mut EngineMetrics) {
    let st = flat.stats();
    let sc = flat.scratch_stats();
    metrics.heap_allocations = st.allocations as u64;
    metrics.heap_dups = st.dups as u64;
    metrics.heap_drops = st.drops as u64;
    metrics.heap_peak_live_bytes = flat.peak_live_bytes() as u64;
    metrics.scratch_scopes_opened = sc.scopes_opened;
    metrics.scratch_scope_resets = sc.scope_resets;
    metrics.scratch_allocs = sc.scratch_allocs;
    metrics.scratch_rc_ops_skipped = sc.rc_ops_skipped;
    metrics.scratch_finalizers_run = sc.finalizers_run;
    metrics.scratch_spike_slabs_freed = sc.spike_slabs_freed;
    metrics.scratch_peak_bytes = sc.peak_scratch_bytes;
}

/// Source-mapped identity of one profiled Engine bytecode function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProfileFrame {
    pub code: usize,
    pub ir_code: CodeId,
    pub name: String,
    pub span: Option<MemorySpan>,
}

/// Deterministic stack-sampling profile collected at a fixed instruction interval.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProfileData {
    pub interval: u64,
    pub total_dispatches: u64,
    pub total_samples: u64,
    /// `code -> (self_samples, total_samples)`.
    pub by_code: BTreeMap<usize, (u64, u64)>,
    /// Bottom-to-top frame `code` stacks mapped to sample counts (for folded output).
    pub stacks: BTreeMap<Vec<usize>, u64>,
    /// Resolved symbol name and representative source span for each sampled `code`.
    pub frames: BTreeMap<usize, ProfileFrame>,
}

/// Active instrumentation state attached to [`Machine`] ONLY during
/// `run_instrumented()` (`run_loop::<true>()`). Normal execution (`run_loop::<false>()`)
/// never touches this struct.
pub(super) struct Instrumentation {
    pub(super) metrics: EngineMetrics,
    sample_interval: Option<u64>,
    next_sample: u64,
    total_samples: u64,
    by_code: BTreeMap<usize, (u64, u64)>,
    stacks: BTreeMap<Vec<usize>, u64>,
    vm_recorder: Option<VmProfileRecorder>,
}

impl Instrumentation {
    pub(super) fn new(sample_interval: Option<u64>) -> Self {
        let interval = sample_interval.map(|n| n.max(1));
        Self {
            metrics: EngineMetrics::default(),
            sample_interval: interval,
            // Sample at dispatch 1, 1 + interval, 1 + 2*interval, ... so even short
            // expressions record at least one deterministic sample while long runs
            // sample evenly at the exact fixed interval.
            next_sample: 1,
            total_samples: 0,
            by_code: BTreeMap::new(),
            stacks: BTreeMap::new(),
            vm_recorder: None,
        }
    }

    pub(super) fn with_vm_recorder(recorder: VmProfileRecorder) -> Self {
        let mut inst = Self::new(None);
        inst.vm_recorder = Some(recorder);
        inst
    }

    pub(super) fn into_vm_recorder(self) -> Option<VmProfileRecorder> {
        self.vm_recorder
    }

    pub(super) fn on_enter(&mut self, code: usize) {
        if let Some(rec) = self.vm_recorder.as_mut() {
            rec.on_enter(code);
        }
    }

    #[cfg(feature = "wasm-region-emit")]
    pub(super) fn on_native_bypass(&mut self, code: usize, reason: &'static str) {
        if let Some(rec) = self.vm_recorder.as_mut() {
            rec.on_native_bypass(code, reason);
        }
    }

    pub(super) fn on_before_step(
        &mut self,
        code: usize,
        instr: &Instr,
        base: usize,
        frames: &[Frame],
        registers: &[FlatVal],
        heap: &FlatHeap,
    ) {
        if let Some(rec) = self.vm_recorder.as_mut() {
            rec.on_before_step(code, instr, base, frames, registers, heap);
        }
    }

    pub(super) fn on_dispatch(&mut self, frames: &[Frame], instr: &Instr) {
        self.metrics.dispatches += 1;
        if matches!(instr, Instr::FieldSlot { .. }) {
            self.metrics.record_slot_reads += 1;
        }
        if let Some(interval) = self.sample_interval
            && self.metrics.dispatches >= self.next_sample
        {
            self.next_sample = self.next_sample.saturating_add(interval);
            self.record_sample(frames);
        }
    }

    pub(super) fn on_after_step_at(
        &mut self,
        prev_depth: usize,
        code: usize,
        pc: usize,
        frames: &[Frame],
        instr: &Instr,
    ) {
        let curr_depth = frames.len();
        if curr_depth > prev_depth {
            self.metrics.frames += (curr_depth - prev_depth) as u64;
        }
        if let Some(rec) = self.vm_recorder.as_mut() {
            rec.on_after_step(prev_depth, code, pc, frames, instr);
        }
    }

    fn record_sample(&mut self, frames: &[Frame]) {
        if frames.is_empty() {
            return;
        }
        self.total_samples += 1;
        let stack: Vec<usize> = frames.iter().map(|f| f.code).collect();
        if let Some(&top) = stack.last() {
            self.by_code.entry(top).or_insert((0, 0)).0 += 1;
        }
        let mut seen = BTreeSet::new();
        for &code in &stack {
            if seen.insert(code) {
                self.by_code.entry(code).or_insert((0, 0)).1 += 1;
            }
        }
        *self.stacks.entry(stack).or_insert(0) += 1;
    }

    pub(super) fn into_profile(self, prepared: &Prepared) -> ProfileData {
        let metadata = resolve_code_metadata(prepared);
        let mut frames = BTreeMap::new();
        for &code in self.by_code.keys() {
            let frame = metadata
                .get(&code)
                .cloned()
                .unwrap_or_else(|| ProfileFrame {
                    code,
                    ir_code: prepared.ir_codes.get(code).copied().unwrap_or(0),
                    name: format!("f{code}"),
                    span: first_span(prepared, code),
                });
            frames.insert(code, frame);
        }
        ProfileData {
            interval: self.sample_interval.unwrap_or(DEFAULT_SAMPLE_INTERVAL),
            total_dispatches: self.metrics.dispatches,
            total_samples: self.total_samples,
            by_code: self.by_code,
            stacks: self.stacks,
            frames,
        }
    }
}

fn first_span(prepared: &Prepared, code: usize) -> Option<MemorySpan> {
    prepared
        .functions
        .get(code)
        .and_then(|f| f.spans.iter().copied().flatten().next())
}

pub(super) fn for_each_child_code_ref(instr: &Instr, mut visit: impl FnMut(usize)) {
    match instr {
        Instr::ClosureSpec(op) => {
            visit(op.base_code);
            visit(op.spec_code);
        }
        Instr::CallDirect(op) | Instr::TailCallDirect(op) if op.guard_globals.is_empty() => {
            visit(op.code);
        }
        Instr::TryCall(op) => {
            visit(op.body_code);
            visit(op.sel_code);
        }
        Instr::Closure { code, .. }
        | Instr::Call { code, .. }
        | Instr::TailCall { code, .. }
        | Instr::Loop { code, .. }
        | Instr::FunctionBoundary { code, .. }
        | Instr::Task { code, .. }
        | Instr::Within { code, .. }
        | Instr::WithOwnerEvidence { code, .. }
        | Instr::GenerateStrict { code, .. }
        | Instr::GenerateLazy { code, .. } => visit(*code),
        _ => {}
    }
}

fn resolve_code_metadata(prepared: &Prepared) -> BTreeMap<usize, ProfileFrame> {
    let mut global_owners: BTreeMap<usize, (&Name, Option<MemorySpan>)> = BTreeMap::new();
    for (g_idx, &code_idx) in prepared.globals.iter().enumerate() {
        if let Some(name) = prepared.global_names.get(g_idx) {
            global_owners
                .entry(code_idx)
                .or_insert_with(|| (name, first_span(prepared, code_idx)));
        }
    }

    let mut attributed: BTreeMap<usize, (String, Option<MemorySpan>)> = BTreeMap::new();
    let mut queue = VecDeque::new();
    for (&code_idx, &(name, span)) in &global_owners {
        let label = format!("{}.{}", name.module, name.name);
        attributed.insert(code_idx, (label, span));
        queue.push_back(code_idx);
    }

    // Attribute synthesized direct/scalarized entry points to their guarded
    // global owner rather than the caller that invokes them.
    for func in &prepared.functions {
        for instr in &func.instructions {
            let (Instr::CallDirect(op) | Instr::TailCallDirect(op)) = instr else {
                continue;
            };
            if let Some(&(g_idx, _)) = op.guard_globals.first()
                && !attributed.contains_key(&op.code)
                && let Some(name) = prepared.global_names.get(g_idx)
            {
                let label = format!("{}.{}", name.module, name.name);
                let span = first_span(prepared, op.code).or_else(|| {
                    prepared
                        .globals
                        .get(g_idx)
                        .and_then(|&c| first_span(prepared, c))
                });
                attributed.insert(op.code, (label, span));
                queue.push_back(op.code);
            }
        }
    }

    while let Some(code_idx) = queue.pop_front() {
        let Some((parent_name, parent_span)) = attributed.get(&code_idx).cloned() else {
            continue;
        };
        let Some(func) = prepared.functions.get(code_idx) else {
            continue;
        };
        for instr in &func.instructions {
            for_each_child_code_ref(instr, |child| {
                if !global_owners.contains_key(&child) && !attributed.contains_key(&child) {
                    let child_span = first_span(prepared, child).or(parent_span);
                    attributed.insert(child, (parent_name.clone(), child_span));
                    queue.push_back(child);
                }
            });
        }
    }

    let mut out = BTreeMap::new();
    for code in 0..prepared.functions.len() {
        let ir_code = prepared.ir_codes.get(code).copied().unwrap_or(0);
        let (name, span) = attributed
            .get(&code)
            .cloned()
            .unwrap_or_else(|| (format!("f{code}"), first_span(prepared, code)));
        out.insert(
            code,
            ProfileFrame {
                code,
                ir_code,
                name,
                span,
            },
        );
    }
    out
}

/// Executes a verified Engine [`Prepared`] image ephemerally with instruction
/// and frame counters enabled (and optional fixed-interval stack sampling).
///
/// Pre-existing persistent globals, cells, and lazies are read and preserved;
/// any globals/cells/lazies created only during measurement are cleaned up.
#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
pub fn execute_session_prepared_measured(
    heap: &mut Heap,
    image: &Prepared,
    execution: usize,
    persistent: &mut SessionPersistentState,
    entry: &Name,
    root_layer: Option<&Value>,
    provided_layers: &[Value],
    await_task: bool,
    fuel: u64,
    host_mode: HostMode,
    external_interrupt: Option<Arc<AtomicBool>>,
    sample_interval: Option<u64>,
) -> (ExecutionReport, EngineMetrics, Option<ProfileData>) {
    if let Err(err) = verify_bytecode(image) {
        return (
            ExecutionReport {
                outcome: ProgramOutcome::Fault(Error::VerificationFailed(err.to_string())),
                stdout: String::new(),
                stderr: String::new(),
            },
            EngineMetrics::default(),
            None,
        );
    }
    let Some(entry_id) = image.global_names.iter().position(|n| n == entry) else {
        return (
            ExecutionReport {
                outcome: ProgramOutcome::Fault(Error::UnknownGlobal(entry.clone())),
                stdout: String::new(),
                stderr: String::new(),
            },
            EngineMetrics::default(),
            None,
        );
    };

    let mut flat = new_flat_heap_like(heap);
    let mut sync = PersistSync::default();
    let (k_outcome, metrics, profile, out_st, stdout, stderr) = {
        let mut machine = Machine::new(
            &mut flat,
            image,
            execution,
            Vec::new(),
            fuel,
            host_mode,
            Vec::new(),
            false,
        );
        machine.attn.set_external_interrupt(external_interrupt);
        machine.instrumentation = Some(Box::new(Instrumentation::new(sample_interval)));
        machine.native_ffi = persistent.native_ffi.clone();

        let imported = sync.sync_in_machine(heap, &mut machine, persistent);
        let loaded = imported.is_ok();
        let setup_res = imported.and_then(|()| {
            install_engine_session_context(heap, &mut machine, root_layer, provided_layers)
        });
        let result = setup_res.and_then(|()| {
            let before_depth = machine.frames.len();
            machine.start_global_top(entry_id)?;
            if let Some(inst) = machine.instrumentation.as_deref_mut()
                && machine.frames.len() > before_depth
            {
                inst.metrics.frames += (machine.frames.len() - before_depth) as u64;
            }
            let exit = machine.run_instrumented()?;
            if !await_task {
                return Ok(exit);
            }
            match exit {
                KernelLanguageExit::Success(val) => {
                    if is_engine_awaitable_task(machine.heap, val) {
                        let before = machine.frames.len();
                        machine.await_task_reg(val, End::Top)?;
                        if let Some(inst) = machine.instrumentation.as_deref_mut()
                            && machine.frames.len() > before
                        {
                            inst.metrics.frames += (machine.frames.len() - before) as u64;
                        }
                        machine.run_instrumented()
                    } else {
                        Ok(KernelLanguageExit::Success(val))
                    }
                }
                KernelLanguageExit::Failure(cause) => Ok(KernelLanguageExit::Failure(cause)),
            }
        });

        let outcome = match result.and_then(|exit| machine.report_exit(exit)) {
            Ok(outcome) => outcome,
            Err(error) => KernelOutcome::Fault(error),
        };

        // A profile run updates previously imported mutable slots only.
        // Leave new globals, cells and lazies to the machine's cleanup.
        let saved = machine.normalize_session_closures().and_then(|()| {
            if loaded {
                sync.sync_out(machine.heap, heap, machine.image, &[], &[], &[], persistent)?;
            }
            Ok(())
        });
        let out_st = sync.build_out_state(heap);
        let outcome = if let Err(error) = saved.and(machine.cleanup()) {
            drop_flat_outcome(machine.heap, outcome);
            KernelOutcome::Fault(error)
        } else {
            outcome
        };

        let mut inst = machine
            .instrumentation
            .take()
            .expect("instrumented machine carries instrumentation");
        machine.record_reads.snapshot(&mut inst.metrics);
        snapshot_heap_metrics(machine.heap, &mut inst.metrics);
        let metrics = inst.metrics;
        let profile = sample_interval.map(|_| inst.into_profile(image));
        (
            outcome,
            metrics,
            profile,
            out_st,
            machine.stdout,
            machine.stderr,
        )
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
        metrics,
        profile,
    )
}

fn install_engine_session_context(
    cold: &Heap,
    machine: &mut Machine<'_, '_>,
    root_layer: Option<&Value>,
    provided_layers: &[Value],
) -> Result<(), Error> {
    let mut in_st = MarshalInState::default();
    if let Some(root) = root_layer {
        let dup = import_value(cold, machine.heap, root, &mut in_st)?;
        let id = machine.handler_identity()?;
        let owner = machine.current_owner;
        machine.providers.insert(
            id,
            Provider {
                layer: dup,
                owner,
                previous: owner,
                restore_memo: MemoRestore::Unchanged,
            },
        );
        machine.root = Some(id);
    }
    for layer in provided_layers.iter().rev() {
        let dup = import_value(cold, machine.heap, layer, &mut in_st)?;
        machine.inherited_services.push(dup);
    }
    Ok(())
}

pub(super) fn is_engine_awaitable_task(heap: &FlatHeap, val: FlatVal) -> bool {
    if !val.is_ptr() {
        return false;
    }
    let Ok(ptr) = heap.check_ptr(val) else {
        return false;
    };
    if word0_kind(heap.word0(ptr)) != OBJ_COLD {
        return false;
    }
    match heap.cold_get(word1_aux_id(heap.word1(ptr))) {
        Some(ColdObject::Task { .. } | ColdObject::MaskedTask { .. } | ColdObject::ExitTask(_)) => {
            true
        }
        Some(ColdObject::Leaf(b)) => matches!(
            **b,
            Data::CachedRunTask { .. } | Data::CachedInvalidateTask { .. }
        ),
        _ => false,
    }
}
