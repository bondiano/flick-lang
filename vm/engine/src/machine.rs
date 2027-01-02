//! Engine register bytecode virtual machine core state and constructor.

use std::collections::{BTreeMap, HashMap, VecDeque};
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::time::Instant;

use flick_core::ir::memory::MemorySpan;

use flick_vm_core::flat::{FlatCause, FlatHeap, FlatId, FlatVal};
#[cfg(feature = "vm-plugins")]
use flick_vm_core::plugins_abi::PluginInvoker;
use flick_vm_core::{Heap, ObjectId, Value};
use flick_vm_stdlib::ffi_abi::LinkedFfi;
use flick_vm_stdlib::primitives::IsaacRng;
use flick_vm_stdlib::runtime::interrupt;
use flick_vm_stdlib::{
    ConsoleSink, DEFAULT_VIRTUAL_NOW_NS, FIBER_QUANTUM, HostCallbacks, HostMode, HostServices,
};

use super::flat_tables::FlatPreparedTables;
use super::machine_attention::AttentionState;
use super::machine_native::NativeRuntime;
use super::machine_record_fields::ReadCaches;
pub(super) use super::machine_state::{
    Activation, AllMode, BracketOutcome, CachedCellState, CachedEntry, CachedHandlerHit,
    CapturedContinuation, CapturedFrames, CapturedSlot, ClosingScopeState, ColdEnd, CoordState,
    DeferredState, Discard, End, FiberContext, FiberGroupState, FiberOutcome, FiberRecord,
    FiberWaitKind, FiberWaiter, Finalizer, Frame, GeneratorRun, GeneratorSlot, GlobalState,
    InstalledOperation, Invocation, InvocationEnd, LayerBuildTarget, LoopState, MainStage,
    MemoMapState, MemoRestore, OwnerEvidence, OwnerState, ParkReason, PendingProvide,
    PendingProvideResult, Provider, RecoveryState, RegVal, ScopeOutcome, Segment, SupervisorHook,
    TestClockAdvance, TimerAction, TimerEntry, TransferNext,
};
use super::native::ExecutionCounters;
use super::opcode::Prepared;
use super::profile::Instrumentation;
use flick_vm_kernel::{InheritedFrom, PendingHostTask, SandboxRuntime};

#[cfg(feature = "vm-plugins")]
pub type LinkedPlugins = Arc<dyn PluginInvoker>;
/// A build without VM plugins links none to a run.
#[cfg(not(feature = "vm-plugins"))]
pub type LinkedPlugins = ();

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(super) enum GuardMode {
    #[default]
    Normal,
    ForceFail,
}

/// Cooperative fuel-slice tracking for `Machine::run_slice`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(super) enum SliceBudget {
    #[default]
    Unbounded,
    Active {
        remaining: u64,
        yielded: bool,
    },
}

/// Whether this machine started from cold static initializers or restored warm globals.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum GlobalOrigin {
    #[default]
    Cold,
    Warm,
}

pub(super) struct Machine<'p, 'h> {
    pub(super) heap: &'h mut FlatHeap,
    pub(super) host_cold_heap: Option<Box<Heap>>,
    pub(super) host_cold_owned: Vec<Value>,
    pub(super) host_cold_reverse: HashMap<ObjectId, (u8, FlatVal)>,
    pub(super) image: &'p Prepared,
    pub(super) fallback_flat_tables: Option<FlatPreparedTables>,
    pub(super) execution: usize,
    pub(super) frames: Vec<Frame>,
    pub(super) registers: Vec<FlatVal>,
    pub(super) globals: Vec<GlobalState>,
    pub(super) cells: Vec<FlatVal>,
    /// Shared with a cold session or reserved for ephemeral rollback.
    pub(super) shared_cells: usize,
    pub(super) lazies: Vec<FlatVal>,
    pub(super) owners: Vec<OwnerState>,
    pub(super) current_owner: usize,
    pub(super) current_evidence: Option<OwnerEvidence>,
    pub(super) mask_depth: usize,
    pub(super) activations: flick_vm_core::IdMap<Activation>,
    pub(super) providers: flick_vm_core::IdMap<Provider>,
    pub(super) generators: flick_vm_core::IdMap<GeneratorSlot>,
    pub(super) root: Option<usize>,
    pub(super) segments: flick_vm_core::IdMap<Segment>,
    pub(super) continuations: flick_vm_core::IdMap<CapturedSlot>,
    pub(super) invocations: flick_vm_core::IdMap<Invocation>,
    pub(super) attn: AttentionState,
    pub(super) next_handler: usize,
    pub(super) next_handler_epoch: u64,
    pub(super) handler_epoch: u64,
    pub(super) handler_cache_epoch: u64,
    pub(super) handler_cache: flick_vm_core::IdMap<Option<CachedHandlerHit>>,
    #[cfg(test)]
    pub(super) handler_cache_hits: u64,
    #[cfg(test)]
    pub(super) handler_cache_misses: u64,
    pub(super) last_defect_span: Option<MemorySpan>,
    pub(super) scratch: Vec<FlatVal>,
    pub(super) pending: Option<FlatVal>,
    pub(super) failure_elected: bool,
    pub(super) recoveries: flick_vm_core::IdMap<RecoveryState>,
    pub(super) next_recovery: usize,
    pub(super) pending_handler: Option<FlatVal>,
    pub(super) arguments: VecDeque<FlatVal>,
    pub(super) main_stage: MainStage,
    pub(super) stdout: String,
    pub(super) stderr: String,
    pub(super) program_args: Vec<String>,
    pub(super) host_services: HostServices,
    pub(super) console_sink: Option<&'h mut (dyn ConsoleSink + 'static)>,
    pub(super) host_callbacks: Option<&'h mut (dyn HostCallbacks + 'static)>,
    pub(super) fuel: u64,
    /// Cooperative fuel-slice tracking for `Machine::run_slice`.
    pub(super) slice_budget: SliceBudget,
    pub(super) host_mode: HostMode,
    // Cooperative single-threaded scheduler & async state.
    pub(super) active_fiber: usize,
    pub(super) next_fiber: usize,
    pub(super) quantum: u32,
    pub(super) parked_fibers: flick_vm_core::IdMap<FiberContext>,
    pub(super) fiber_table: flick_vm_core::IdMap<FiberRecord>,
    pub(super) run_queue: VecDeque<usize>,
    pub(super) virtual_now_ns: u64,
    pub(super) test_clock_mode: bool,
    pub(super) test_clock_waiter: Option<TestClockAdvance>,
    pub(super) timers: flick_vm_core::KeyedSlab<(u64, usize), TimerEntry>,
    pub(super) next_timer: usize,
    pub(super) pending_host_tasks: BTreeMap<u64, PendingHostTask<usize, FlatVal>>,
    pub(super) deferreds: flick_vm_core::IdMap<DeferredState>,
    pub(super) next_deferred: usize,
    pub(super) coords: flick_vm_core::IdMap<CoordState>,
    pub(super) next_coord: usize,
    pub(super) fiber_groups: flick_vm_core::IdMap<FiberGroupState>,
    pub(super) next_group: usize,
    pub(super) memo_maps: flick_vm_core::IdMap<MemoMapState>,
    pub(super) next_memo: usize,
    pub(super) cached_cells: flick_vm_core::IdMap<CachedCellState>,
    pub(super) next_cached: usize,
    pub(super) isaac_rngs: flick_vm_core::IdMap<IsaacRng>,
    pub(super) next_rng: usize,
    pub(super) closing_scopes: flick_vm_core::IdMap<Box<ClosingScopeState>>,
    pub(super) pending_provides: flick_vm_core::IdMap<PendingProvide>,
    pub(super) next_provide: usize,
    pub(super) inherited_services: Vec<FlatVal>,
    pub(super) inherited_tail_ops: Vec<InstalledOperation>,
    pub(super) inherited_from: InheritedFrom,
    pub(super) lazy_waiters: flick_vm_core::KeyedSlab<FlatId, Vec<(usize, usize)>>,
    pub(super) fiber_refs: flick_vm_core::StringMap<FlatVal>,
    pub(super) seeded_random: Option<usize>,
    pub(super) root_defects: Vec<FlatCause>,
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub(super) test_wall_deadline: Option<Instant>,
    pub(super) runtime_fibers_started: u64,
    /// Raised by the embedder to interrupt the main fiber once per raise.
    pub(super) host_interrupt: Option<Arc<AtomicBool>>,
    pub(super) yield_on_idle: bool,
    pub(super) instrumentation: Option<Box<Instrumentation>>,
    pub(super) record_reads: ReadCaches,
    pub(super) pool_cache: Vec<FlatVal>,
    pub(super) guard_mode: GuardMode,
    pub(super) native: Option<NativeRuntime<'p>>,
    pub(super) sandbox: SandboxRuntime,
    /// Set when the machine was seeded with pre-initialized warm-image globals.
    pub(super) global_origin: GlobalOrigin,
    #[cfg_attr(
        not(feature = "vm-plugins"),
        allow(dead_code, reason = "a build without VM plugins links none")
    )]
    pub(super) plugins: Option<LinkedPlugins>,
    pub(super) native_ffi: LinkedFfi,
    /// `ExecutionCounters::ffi_calls` and `ffi_copies` of this run.
    pub(super) ffi_calls: u64,
    pub(super) ffi_copies: u64,
    #[cfg(not(target_arch = "wasm32"))]
    pub(super) native_cb_result: Option<(u64, Result<FlatVal, FlatCause>)>,
}

impl<'p, 'h> Machine<'p, 'h> {
    #[allow(clippy::too_many_lines, clippy::too_many_arguments)]
    pub(super) fn new(
        heap: &'h mut FlatHeap,
        image: &'p Prepared,
        execution: usize,
        arguments: Vec<FlatVal>,
        fuel: u64,
        host_mode: HostMode,
        program_args: Vec<String>,
        main_protocol: bool,
    ) -> Self {
        heap.set_ir_codes(&image.ir_codes);
        heap.set_execution(execution);
        let fallback_flat_tables =
            (!image.flat_tables.matches(image)).then(|| FlatPreparedTables::build(image));
        let tables = fallback_flat_tables.as_ref().unwrap_or(&image.flat_tables);
        heap.set_sole_tags(tables.sole_tags.clone());
        let main_stage = if !main_protocol {
            MainStage::Done
        } else if image.root.is_some() {
            MainStage::Root { main: image.entry }
        } else {
            MainStage::Function
        };
        let mut fiber_table = flick_vm_core::IdMap::new();
        fiber_table.insert(1, FiberRecord::root());
        let mut attn = AttentionState::default();
        if heap.byte_limit().is_some() || heap.byte_limit_hit() {
            attn.set_sandbox_limits(true);
        }
        Self {
            record_reads: ReadCaches::new(heap.record_shape_config().read_cache()),
            heap,
            host_cold_heap: None,
            host_cold_owned: Vec::new(),
            host_cold_reverse: HashMap::new(),
            image,
            fallback_flat_tables,
            execution,
            frames: Vec::new(),
            registers: Vec::new(),
            globals: (0..image.globals.len())
                .map(|_| GlobalState::Empty)
                .collect(),
            cells: Vec::new(),
            shared_cells: 0,
            lazies: Vec::new(),
            owners: vec![OwnerState::default()],
            current_owner: 0,
            current_evidence: None,
            mask_depth: 0,
            activations: flick_vm_core::IdMap::new(),
            providers: flick_vm_core::IdMap::new(),
            generators: flick_vm_core::IdMap::new(),
            root: None,
            segments: flick_vm_core::IdMap::new(),
            continuations: flick_vm_core::IdMap::new(),
            invocations: flick_vm_core::IdMap::new(),
            attn,
            next_handler: 0,
            next_handler_epoch: 1,
            handler_epoch: 0,
            handler_cache_epoch: 0,
            handler_cache: flick_vm_core::IdMap::new(),
            #[cfg(test)]
            handler_cache_hits: 0,
            #[cfg(test)]
            handler_cache_misses: 0,
            last_defect_span: None,
            scratch: Vec::new(),
            pending: None,
            failure_elected: false,
            recoveries: flick_vm_core::IdMap::new(),
            next_recovery: 0,
            pending_handler: None,
            arguments: arguments.into(),
            main_stage,
            stdout: String::new(),
            stderr: String::new(),
            program_args,
            host_services: HostServices::new(),
            console_sink: None,
            host_callbacks: None,
            fuel,
            slice_budget: SliceBudget::Unbounded,
            host_mode,
            active_fiber: 1,
            next_fiber: 2,
            quantum: FIBER_QUANTUM,
            parked_fibers: flick_vm_core::IdMap::new(),
            fiber_table,
            run_queue: VecDeque::new(),
            virtual_now_ns: DEFAULT_VIRTUAL_NOW_NS,
            test_clock_mode: false,
            test_clock_waiter: None,
            timers: flick_vm_core::KeyedSlab::new(),
            next_timer: 1,
            pending_host_tasks: BTreeMap::new(),
            deferreds: flick_vm_core::IdMap::new(),
            next_deferred: 1,
            coords: flick_vm_core::IdMap::new(),
            next_coord: 1,
            fiber_groups: flick_vm_core::IdMap::new(),
            next_group: 1,
            memo_maps: flick_vm_core::IdMap::new(),
            next_memo: 1,
            cached_cells: flick_vm_core::IdMap::new(),
            next_cached: 1,
            isaac_rngs: flick_vm_core::IdMap::new(),
            next_rng: 1,
            closing_scopes: flick_vm_core::IdMap::new(),
            pending_provides: flick_vm_core::IdMap::new(),
            next_provide: 1,
            inherited_services: Vec::new(),
            inherited_tail_ops: Vec::new(),
            inherited_from: InheritedFrom::default(),
            lazy_waiters: flick_vm_core::KeyedSlab::new(),
            fiber_refs: flick_vm_core::StringMap::new(),
            seeded_random: None,
            root_defects: Vec::new(),
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            test_wall_deadline: None,
            runtime_fibers_started: 0,
            host_interrupt: interrupt::host_interrupt(),
            yield_on_idle: false,
            instrumentation: None,
            pool_cache: Vec::new(),
            guard_mode: GuardMode::Normal,
            native: None,
            sandbox: SandboxRuntime::default(),
            global_origin: GlobalOrigin::Cold,
            plugins: None,
            native_ffi: LinkedFfi::empty(),
            ffi_calls: 0,
            ffi_copies: 0,
            #[cfg(not(target_arch = "wasm32"))]
            native_cb_result: None,
        }
    }

    /// The run's counters: the native runtime's, and the native C calls made.
    pub(super) fn take_counters(&mut self) -> ExecutionCounters {
        let mut counters = self.native.take().map_or_default(|t2| t2.counters);
        counters.heap_words = self.heap.size_in_words();
        counters.ffi_calls = self.ffi_calls;
        counters.ffi_copies = self.ffi_copies;
        counters
    }

    #[inline]
    pub(super) fn flat_tables(&self) -> &FlatPreparedTables {
        self.fallback_flat_tables
            .as_ref()
            .unwrap_or(&self.image.flat_tables)
    }

    #[inline]
    pub(super) fn sandbox_limits_active(&self) -> bool {
        self.sandbox.wall_deadline.is_some()
            || self.sandbox.abort.is_some()
            || self.heap.byte_limit().is_some()
            || self.heap.byte_limit_hit()
    }

    #[inline]
    pub(super) fn update_sandbox_attention(&mut self) {
        let active = self.sandbox_limits_active();
        self.attn.set_sandbox_limits(active);
    }

    #[inline]
    pub(super) fn refresh_attention(&mut self) {
        let sandbox_limits = self.sandbox_limits_active();
        self.attn.refresh(sandbox_limits);
    }

    #[inline]
    pub(super) fn debug_assert_attention(&self) {
        debug_assert_eq!(
            self.attn.mask(),
            self.attn.compute_mask(self.sandbox_limits_active()),
            "Machine::attn mask drifted from live state"
        );
    }

    #[inline]
    pub(super) fn record_guard_fallback(&mut self) {
        if let Some(inst) = self.instrumentation.as_deref_mut() {
            inst.metrics.guard_fallbacks += 1;
        }
    }
}
