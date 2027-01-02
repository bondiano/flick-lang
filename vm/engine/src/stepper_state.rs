//! Owned `'static` state container for [`super::stepper::SuspendedEngine`].

use std::collections::{BTreeMap, HashMap, VecDeque};
use std::mem;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::MemorySpan;

use flick_vm_core::flat::{FlatCause, FlatId, FlatVal};
use flick_vm_core::{Heap, ObjectId, Value};
use flick_vm_kernel::{InheritedFrom, PendingHostTask};
use flick_vm_stdlib::HostMode;
use flick_vm_stdlib::ffi_abi::LinkedFfi;
use flick_vm_stdlib::primitives::IsaacRng;
use flick_vm_stdlib::{DEFAULT_VIRTUAL_NOW_NS, FIBER_QUANTUM, HostServices};

use super::machine::{
    Activation, CachedCellState, CachedHandlerHit, CapturedSlot, ClosingScopeState, CoordState,
    DeferredState, Discard, FiberContext, FiberGroupState, FiberRecord, Frame, GeneratorSlot,
    GlobalOrigin, GlobalState, InstalledOperation, Invocation, Machine, MainStage, MemoMapState,
    OwnerEvidence, OwnerState, PendingProvide, PendingProvideResult, Provider, RecoveryState,
    RegVal, Segment, TestClockAdvance, TimerEntry,
};

pub(super) struct EngineState {
    pub(super) frames: Vec<Frame>,
    pub(super) registers: Vec<RegVal>,
    pub(super) pool_cache: Vec<RegVal>,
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
    pub(super) discard: Option<Discard>,
    pub(super) ready: Option<usize>,
    pub(super) next_handler: usize,
    pub(super) next_handler_epoch: u64,
    pub(super) handler_epoch: u64,
    pub(super) handler_cache_epoch: u64,
    pub(super) handler_cache: flick_vm_core::IdMap<Option<CachedHandlerHit>>,
    pub(super) last_defect_span: Option<MemorySpan>,
    pub(super) globals: Vec<GlobalState>,
    pub(super) cells: Vec<FlatVal>,
    pub(super) lazies: Vec<FlatVal>,
    pub(super) scratch: Vec<FlatVal>,
    pub(super) pending: Option<RegVal>,
    pub(super) failure: Option<FlatCause>,
    pub(super) failure_elected: bool,
    pub(super) recoveries: flick_vm_core::IdMap<RecoveryState>,
    pub(super) next_recovery: usize,
    pub(super) pending_handler: Option<RegVal>,
    pub(super) arguments: VecDeque<FlatVal>,
    pub(super) top: Option<RegVal>,
    pub(super) main_stage: MainStage,
    pub(super) stdout: String,
    pub(super) stderr: String,
    pub(super) program_args: Vec<String>,
    pub(super) host_services: HostServices,
    pub(super) host_cold_heap: Option<Box<Heap>>,
    pub(super) host_cold_owned: Vec<Value>,
    pub(super) host_cold_reverse: HashMap<ObjectId, (u8, FlatVal)>,
    pub(super) fuel: u64,
    pub(super) host_mode: HostMode,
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
    pub(super) pending_resume_close: Option<usize>,
    pub(super) pending_provide_result: Option<PendingProvideResult>,
    pub(super) pending_layer_build: Option<(FlatVal, usize, usize)>,
    pub(super) inherited_services: Vec<FlatVal>,
    pub(super) inherited_tail_ops: Vec<InstalledOperation>,
    pub(super) inherited_from: InheritedFrom,
    pub(super) lazy_waiters: flick_vm_core::KeyedSlab<FlatId, Vec<(usize, usize)>>,
    pub(super) fiber_refs: flick_vm_core::StringMap<FlatVal>,
    pub(super) interrupt_requested: Option<u64>,
    pub(super) seeded_random: Option<usize>,
    pub(super) root_defects: Vec<FlatCause>,
    pub(super) runtime_fibers_started: u64,
    pub(super) external_interrupt: Option<Arc<AtomicBool>>,
    pub(super) yield_on_idle: bool,
    pub(super) idle_yield: Option<bool>,
    pub(super) global_origin: GlobalOrigin,
    pub(super) native_ffi: LinkedFfi,
    pub(super) plugins: Option<super::machine::LinkedPlugins>,
}

impl EngineState {
    pub(super) fn from_machine(m: &mut Machine<'_, '_>) -> Self {
        let mut state = Self {
            globals: Vec::new(),
            cells: Vec::new(),
            lazies: Vec::new(),
            frames: Vec::new(),
            registers: Vec::new(),
            pool_cache: Vec::new(),
            owners: Vec::new(),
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
            discard: None,
            ready: None,
            next_handler: 0,
            next_handler_epoch: 1,
            handler_epoch: 0,
            handler_cache_epoch: 0,
            handler_cache: flick_vm_core::IdMap::new(),
            last_defect_span: None,
            scratch: Vec::new(),
            pending: None,
            failure: None,
            failure_elected: false,
            recoveries: flick_vm_core::IdMap::new(),
            next_recovery: 0,
            pending_handler: None,
            arguments: VecDeque::new(),
            top: None,
            main_stage: MainStage::Done,
            stdout: String::new(),
            stderr: String::new(),
            program_args: Vec::new(),
            host_services: HostServices::new(),
            host_cold_heap: None,
            host_cold_owned: Vec::new(),
            host_cold_reverse: HashMap::new(),
            fuel: 0,
            host_mode: HostMode::Deterministic,
            active_fiber: 1,
            next_fiber: 2,
            quantum: FIBER_QUANTUM,
            parked_fibers: flick_vm_core::IdMap::new(),
            fiber_table: flick_vm_core::IdMap::new(),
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
            pending_resume_close: None,
            pending_provide_result: None,
            pending_layer_build: None,
            inherited_services: Vec::new(),
            inherited_tail_ops: Vec::new(),
            inherited_from: InheritedFrom::default(),
            lazy_waiters: flick_vm_core::KeyedSlab::new(),
            fiber_refs: flick_vm_core::StringMap::new(),
            interrupt_requested: None,
            seeded_random: None,
            root_defects: Vec::new(),
            runtime_fibers_started: 0,
            external_interrupt: None,
            yield_on_idle: false,
            idle_yield: None,
            global_origin: m.global_origin,
            native_ffi: LinkedFfi::empty(),
            plugins: None,
        };
        state.capture(m);
        state
    }

    pub(super) fn restore(&mut self, m: &mut Machine<'_, '_>) {
        m.globals = mem::take(&mut self.globals);
        m.cells = mem::take(&mut self.cells);
        m.lazies = mem::take(&mut self.lazies);
        m.frames = mem::take(&mut self.frames);
        m.registers = mem::take(&mut self.registers);
        m.pool_cache = mem::take(&mut self.pool_cache);
        m.owners = mem::take(&mut self.owners);
        m.current_owner = self.current_owner;
        m.current_evidence = self.current_evidence;
        m.mask_depth = self.mask_depth;
        m.activations = mem::take(&mut self.activations);
        m.providers = mem::take(&mut self.providers);
        m.generators = mem::take(&mut self.generators);
        m.root = self.root;
        m.segments = mem::take(&mut self.segments);
        m.continuations = mem::take(&mut self.continuations);
        m.invocations = mem::take(&mut self.invocations);
        m.attn.set_discard_opt(self.discard.take());
        m.attn.set_ready_opt(self.ready);
        m.next_handler = self.next_handler;
        m.next_handler_epoch = self.next_handler_epoch;
        m.handler_epoch = self.handler_epoch;
        m.handler_cache_epoch = self.handler_cache_epoch;
        m.handler_cache = mem::take(&mut self.handler_cache);
        m.last_defect_span = self.last_defect_span;
        m.scratch = mem::take(&mut self.scratch);
        m.pending = self.pending.take();
        m.attn.set_failure_opt(self.failure.take());
        m.failure_elected = self.failure_elected;
        m.recoveries = mem::take(&mut self.recoveries);
        m.next_recovery = self.next_recovery;
        m.pending_handler = self.pending_handler.take();
        m.arguments = mem::take(&mut self.arguments);
        m.attn.set_top_opt(self.top.take());
        m.main_stage = self.main_stage;
        m.stdout = mem::take(&mut self.stdout);
        m.stderr = mem::take(&mut self.stderr);
        m.program_args = mem::take(&mut self.program_args);
        m.host_services = mem::take(&mut self.host_services);
        m.host_cold_heap = self.host_cold_heap.take();
        m.host_cold_owned = mem::take(&mut self.host_cold_owned);
        m.host_cold_reverse = mem::take(&mut self.host_cold_reverse);
        m.fuel = self.fuel;
        m.host_mode = self.host_mode;
        m.active_fiber = self.active_fiber;
        m.next_fiber = self.next_fiber;
        m.quantum = self.quantum;
        m.parked_fibers = mem::take(&mut self.parked_fibers);
        m.fiber_table = mem::take(&mut self.fiber_table);
        m.run_queue = mem::take(&mut self.run_queue);
        m.virtual_now_ns = self.virtual_now_ns;
        m.test_clock_mode = self.test_clock_mode;
        m.test_clock_waiter = self.test_clock_waiter.take();
        m.timers = mem::take(&mut self.timers);
        m.next_timer = self.next_timer;
        m.pending_host_tasks = mem::take(&mut self.pending_host_tasks);
        m.deferreds = mem::take(&mut self.deferreds);
        m.next_deferred = self.next_deferred;
        m.coords = mem::take(&mut self.coords);
        m.next_coord = self.next_coord;
        m.fiber_groups = mem::take(&mut self.fiber_groups);
        m.next_group = self.next_group;
        m.memo_maps = mem::take(&mut self.memo_maps);
        m.next_memo = self.next_memo;
        m.cached_cells = mem::take(&mut self.cached_cells);
        m.next_cached = self.next_cached;
        m.isaac_rngs = mem::take(&mut self.isaac_rngs);
        m.next_rng = self.next_rng;
        m.closing_scopes = mem::take(&mut self.closing_scopes);
        m.pending_provides = mem::take(&mut self.pending_provides);
        m.next_provide = self.next_provide;
        m.attn.set_pending_resume_close(self.pending_resume_close);
        m.attn
            .set_pending_provide_result(self.pending_provide_result.take());
        m.attn
            .set_pending_layer_build(self.pending_layer_build.take());
        m.inherited_services = mem::take(&mut self.inherited_services);
        m.inherited_tail_ops = mem::take(&mut self.inherited_tail_ops);
        m.inherited_from = self.inherited_from;
        m.lazy_waiters = mem::take(&mut self.lazy_waiters);
        m.fiber_refs = mem::take(&mut self.fiber_refs);
        m.attn.set_interrupt_requested(self.interrupt_requested);
        m.seeded_random = self.seeded_random;
        m.root_defects = mem::take(&mut self.root_defects);
        m.runtime_fibers_started = self.runtime_fibers_started;
        m.attn
            .set_external_interrupt(self.external_interrupt.clone());
        m.yield_on_idle = self.yield_on_idle;
        m.attn.set_idle_yield(self.idle_yield);
        m.global_origin = self.global_origin;
        m.native_ffi = self.native_ffi.clone();
        m.plugins.clone_from(&self.plugins);
        m.refresh_attention();
    }

    pub(super) fn capture(&mut self, m: &mut Machine<'_, '_>) {
        self.globals = mem::take(&mut m.globals);
        self.cells = mem::take(&mut m.cells);
        self.lazies = mem::take(&mut m.lazies);
        self.frames = mem::take(&mut m.frames);
        self.registers = mem::take(&mut m.registers);
        self.pool_cache = mem::take(&mut m.pool_cache);
        self.owners = mem::take(&mut m.owners);
        self.current_owner = m.current_owner;
        self.current_evidence = m.current_evidence;
        self.mask_depth = m.mask_depth;
        self.activations = mem::take(&mut m.activations);
        self.providers = mem::take(&mut m.providers);
        self.generators = mem::take(&mut m.generators);
        self.root = m.root;
        self.segments = mem::take(&mut m.segments);
        self.continuations = mem::take(&mut m.continuations);
        self.invocations = mem::take(&mut m.invocations);
        self.discard = m.attn.take_discard();
        self.ready = m.attn.ready();
        self.next_handler = m.next_handler;
        self.next_handler_epoch = m.next_handler_epoch;
        self.handler_epoch = m.handler_epoch;
        self.handler_cache_epoch = m.handler_cache_epoch;
        self.handler_cache = mem::take(&mut m.handler_cache);
        self.last_defect_span = m.last_defect_span;
        self.scratch = mem::take(&mut m.scratch);
        self.pending = m.pending.take();
        self.failure = m.attn.take_failure();
        self.failure_elected = m.failure_elected;
        self.recoveries = mem::take(&mut m.recoveries);
        self.next_recovery = m.next_recovery;
        self.pending_handler = m.pending_handler.take();
        self.arguments = mem::take(&mut m.arguments);
        self.top = m.attn.take_top();
        self.main_stage = m.main_stage;
        self.stdout = mem::take(&mut m.stdout);
        self.stderr = mem::take(&mut m.stderr);
        self.program_args = mem::take(&mut m.program_args);
        self.host_services = mem::take(&mut m.host_services);
        self.host_cold_heap = m.host_cold_heap.take();
        self.host_cold_owned = mem::take(&mut m.host_cold_owned);
        self.host_cold_reverse = mem::take(&mut m.host_cold_reverse);
        self.fuel = m.fuel;
        self.host_mode = m.host_mode;
        self.active_fiber = m.active_fiber;
        self.next_fiber = m.next_fiber;
        self.quantum = m.quantum;
        self.parked_fibers = mem::take(&mut m.parked_fibers);
        self.fiber_table = mem::take(&mut m.fiber_table);
        self.run_queue = mem::take(&mut m.run_queue);
        self.virtual_now_ns = m.virtual_now_ns;
        self.test_clock_mode = m.test_clock_mode;
        self.test_clock_waiter = m.test_clock_waiter.take();
        self.timers = mem::take(&mut m.timers);
        self.next_timer = m.next_timer;
        self.pending_host_tasks = mem::take(&mut m.pending_host_tasks);
        self.deferreds = mem::take(&mut m.deferreds);
        self.next_deferred = m.next_deferred;
        self.coords = mem::take(&mut m.coords);
        self.next_coord = m.next_coord;
        self.fiber_groups = mem::take(&mut m.fiber_groups);
        self.next_group = m.next_group;
        self.memo_maps = mem::take(&mut m.memo_maps);
        self.next_memo = m.next_memo;
        self.cached_cells = mem::take(&mut m.cached_cells);
        self.next_cached = m.next_cached;
        self.isaac_rngs = mem::take(&mut m.isaac_rngs);
        self.next_rng = m.next_rng;
        self.closing_scopes = mem::take(&mut m.closing_scopes);
        self.pending_provides = mem::take(&mut m.pending_provides);
        self.next_provide = m.next_provide;
        self.pending_resume_close = m.attn.pending_resume_close();
        self.pending_provide_result = m.attn.take_pending_provide_result();
        self.pending_layer_build = m.attn.take_pending_layer_build();
        self.inherited_services = mem::take(&mut m.inherited_services);
        self.inherited_tail_ops = mem::take(&mut m.inherited_tail_ops);
        self.inherited_from = m.inherited_from;
        self.lazy_waiters = mem::take(&mut m.lazy_waiters);
        self.fiber_refs = mem::take(&mut m.fiber_refs);
        self.interrupt_requested = m.attn.interrupt_requested();
        self.seeded_random = m.seeded_random;
        self.root_defects = mem::take(&mut m.root_defects);
        self.runtime_fibers_started = m.runtime_fibers_started;
        self.external_interrupt = m.attn.take_external_interrupt();
        self.yield_on_idle = m.yield_on_idle;
        self.idle_yield = m.attn.idle_yield();
        self.global_origin = m.global_origin;
        self.native_ffi = m.native_ffi.clone();
        self.plugins.clone_from(&m.plugins);
    }
}
