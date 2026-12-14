//! One counted execution: explicit frames, global roots and error unwinding.
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::time::{Duration, Instant};
use std::{iter, mem};

use flick_core::ir::{BinOp, Lit, Pat};
use flick_core::types::OpClass;

use flick_core::ir::memory::{
    self, Block, CellLayout, CliIntrinsic, CodeId, DebugIntrinsic, DebugSite, Exit, HostPrimitive,
    HostServiceIntrinsic, Instruction, Intrinsic, LayerIntrinsic, Local, Name, Operation, Program,
    ValueRep,
};
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_vm_core::ClosureParts;
use flick_vm_core::causes::StepFailure;
#[cfg(test)]
use flick_vm_core::charge_fuel_u64 as charge;
use flick_vm_core::debug::{
    DebugContinuation, DebugFrame, DebugHandler, DebugRun, DebugSnapshot, DebugValue, FrameNames,
    Site, StopReason, preview,
};
#[cfg(feature = "vm-plugins")]
use flick_vm_core::plugins_abi::PluginInvoker;
#[cfg(test)]
use flick_vm_core::{ArenaHandle, ArenaView};
use flick_vm_core::{
    CauseToken, CellHandle, Data, DefectSpec, Error, Executed, ExecutionReport, ExitData,
    FuelCounter, Heap, IteratorHandle, LanguageExit, LazyHandle, LazyState, ObjectId, OwnerHandle,
    ProgramOutcome, Reason, SeqData, TestCaseResult, Value, VarHandle, next_execution_id, patterns,
};
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use flick_vm_core::{LayerData, ObjectToken};
use flick_vm_stdlib::cli::{self as std_cli, CliRunState, CliStep};
use flick_vm_stdlib::ffi_abi::LinkedFfi;
#[cfg(not(target_arch = "wasm32"))]
use flick_vm_stdlib::ffi_abi::{
    CallbackInvoker, CallbackOutcome, FfiCallOutcome, FfiLinkError, link_program_with,
};
#[cfg(all(
    any(feature = "ffi", feature = "native-host"),
    not(target_arch = "wasm32")
))]
use flick_vm_stdlib::foreign_bridge::ForeignBridge;
#[cfg(not(target_arch = "wasm32"))]
use flick_vm_stdlib::foreign_bridge::default_host_runtime;
use flick_vm_stdlib::format::render_value;
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use flick_vm_stdlib::runtime::coop::{HOST_CTX_KEY, MEMO_REF_KEY};
use flick_vm_stdlib::runtime::{coop as std_coop, layers as std_layers};
use flick_vm_stdlib::session_types::{
    SessionHandlerKind, SessionPersistentState, SessionRunSpec, SessionStepStatus,
    SessionSyntheticCodes,
};
use flick_vm_stdlib::test_helpers::{self, DiscoveredTest, TestRunOptions, TestRunOutcome};
use flick_vm_stdlib::{
    self as stdlib, ConsoleSink, DEFAULT_VIRTUAL_NOW_NS, FIBER_QUANTUM, HostCallbacks, HostContext,
    HostMode, HostServices, ListSortState, ListSortStep, primitives,
};

use crate::standalone::{Locals, peek, take};
use flick_vm_kernel::async_ends::{self as kernel_async_ends, AsyncEndHost};
use flick_vm_kernel::cleanup::{self as kernel_cleanup, CleanupGeneratorMap, CleanupHost};
use flick_vm_kernel::continuations::drain_dropped_continuations;
use flick_vm_kernel::coords::{self, CoordHost};
use flick_vm_kernel::deferred::{self, DeferredHost};
use flick_vm_kernel::fiber_groups::{self, FiberGroupHost};
use flick_vm_kernel::fibers::{self, FiberContext as KernelFiberContext};
use flick_vm_kernel::fibers_wake::{self, FiberWakeHost};
use flick_vm_kernel::generators::{self, SeqNextStep, SeqSourceKind};
use flick_vm_kernel::handlers::{
    Activation as KActivation, CapturedContinuation as KCapturedContinuation,
    CapturedSlot as KCapturedSlot, InstalledOperation as KInstalledOperation,
    Invocation as KInvocation, InvocationEnd as KInvocationEnd, RefOpKey, Segment as KSegment,
};
use flick_vm_kernel::layers::LayerBuildFinishArgs;
use flick_vm_kernel::lazy::{self as kernel_lazy, LazyHost};
use flick_vm_kernel::resources::{self as kernel_resources, ResourceHost};
use flick_vm_kernel::scheduler::{self as kernel_scheduler, SchedulerHost};
use flick_vm_kernel::scope_close::{self, ScopeCloseHost};
use flick_vm_kernel::unwind::{
    self as kernel_unwind, Discard as KDiscard, TransferNext as KTransferNext,
    classify_option_value,
};
use flick_vm_kernel::{
    AllMode as KAllMode, BracketOutcome as KBracketOutcome, CachedCellState as KCachedCellState,
    CachedEntry as KCachedEntry, ClosingScopeState as KClosingScopeState,
    CoordState as KCoordState, DeferredState as KDeferredState,
    FiberGroupState as KFiberGroupState, FiberOutcome as KFiberOutcome,
    FiberRecord as KFiberRecord, FiberWaitKind as KFiberWaitKind, FiberWaiter as KFiberWaiter,
    Finalizer as KFinalizer, GeneratorRun as KGeneratorRun, GeneratorSlot as KGeneratorSlot,
    LayerBuildTarget as KLayerBuildTarget, MemoMapState as KMemoMapState, MemoRestore,
    OwnerEvidence, OwnerState as KOwnerState, ParkReason as KParkReason,
    PendingProvide as KPendingProvide, PendingProvideResult, Provider,
    RecoveryState as KRecoveryState, ScopeOutcome as KScopeOutcome,
    SupervisorHook as KSupervisorHook, TestClockAdvance as KTestClockAdvance,
    TimerAction as KTimerAction, TimerEntry as KTimerEntry,
};
use flick_vm_kernel::{
    arenas, coords_done, evidence as kernel_evidence, fiber_groups_stop, manual_scope, race,
    recovery as kernel_recovery, scheduler_fibers, scope_finalizers, scopes,
};

#[cfg(test)]
use flick_vm_kernel::OwnerPhase;

type Finalizer = KFinalizer<Value>;
type OwnerState = KOwnerState<Value>;
type BracketOutcome = KBracketOutcome<Value>;
type ScopeOutcome = KScopeOutcome<Value, Local, Discard>;
type ClosingScopeState = KClosingScopeState<Value, Local, Discard>;
type RecoveryState = KRecoveryState<Local>;
type LayerBuildTarget = KLayerBuildTarget<Local>;
type FiberContext = KernelFiberContext<Value, Frame, Discard, InstalledOperation, ()>;
type FiberOutcome = KFiberOutcome;
type FiberWaitKind = KFiberWaitKind<Local>;
type FiberWaiter = KFiberWaiter<Local>;
type SupervisorHook = KSupervisorHook;
type ParkReason = KParkReason<Local>;
type FiberRecord = KFiberRecord<Local>;
type TimerAction = KTimerAction<Local>;
type TimerEntry = KTimerEntry<Local>;
type TestClockAdvance = KTestClockAdvance<Local>;
type FiberGroupState = KFiberGroupState<Local>;
type DeferredState = KDeferredState<Local>;
type CachedEntry = KCachedEntry;
type CachedCellState = KCachedCellState;
type AllMode = KAllMode;
type CoordState = KCoordState<Local>;
type GeneratorRun = KGeneratorRun<Vec<Frame>, CodeId, Local>;
type GeneratorSlot = KGeneratorSlot<Vec<Frame>, CodeId, Local>;
type PendingProvide = KPendingProvide<Local>;
type MemoMapState = KMemoMapState<Local>;
type InstalledOperation = KInstalledOperation<RefOpKey, Value, (), ()>;
type Activation = KActivation<InstalledOperation, Value>;
type Segment = KSegment<Vec<Frame>, Local>;
type CapturedContinuation = KCapturedContinuation<Vec<Frame>, Local>;
type CapturedSlot = KCapturedSlot<Vec<Frame>, Local>;
type InvocationEnd = KInvocationEnd<Local>;
type Invocation = KInvocation<Value, Local>;
type TransferNext = KTransferNext<Vec<Frame>, Value, Local, LoopContinueState>;
type Discard = KDiscard<Vec<Frame>, Value, Local, LoopContinueState>;

struct LoopContinueState {
    id: String,
    code: CodeId,
    args: Vec<Value>,
    binding: Local,
}

#[path = "dictionaries.rs"]
mod dictionaries;
#[path = "evidence.rs"]
mod evidence;
#[path = "handlers.rs"]
mod handlers;
#[path = "layers.rs"]
mod layers;
#[path = "recovery.rs"]
mod recovery;

include!("program/entrypoints.rs");

enum Destination {
    RecoverySelection {
        id: usize,
    },
    RecoveryHelper {
        id: usize,
        binding: Local,
    },
    RecoveryBody {
        binding: Local,
        owner: usize,
        evidence: Option<OwnerEvidence>,
    },
    LayerRun {
        provider: usize,
        binding: Local,
    },
    Handle {
        activation: usize,
        binding: Local,
    },
    Discontinue {
        cont_id: usize,
        binding: Local,
    },
    Invocation(usize),
    Catch {
        handler: Value,
        binding: Local,
    },
    CaptureExit {
        binding: Local,
    },
    CatchDefect {
        handler: Value,
        binding: Local,
    },
    Top,
    Bind(Local),
    Initialize {
        name: Name,
        binding: Option<Local>,
    },
    Modify {
        cell: CellHandle,
        binding: Local,
    },
    CloseScope {
        owner: usize,
        previous: usize,
        binding: Option<Local>,
    },
    ClosingScope {
        state: Box<ClosingScopeState>,
    },
    RestoreOwner {
        previous: usize,
        binding: Local,
    },
    Loop {
        id: String,
        code: CodeId,
        args: Vec<Value>,
        binding: Local,
    },
    FunctionBoundary {
        binding: Local,
    },
    GenerateStrict {
        items: Vec<Value>,
        remaining: Option<usize>,
        binding: Local,
    },
    GeneratorStep {
        gen_id: usize,
        binding: Local,
    },
    LazyComplete {
        lazy: LazyHandle,
        binding: Local,
    },
    AcquireRegister {
        owner: usize,
        release: Value,
        binding: Local,
    },
    BracketUse {
        use_fn: Value,
        release_fn: Value,
        binding: Local,
    },
    BracketRelease {
        resource: Value,
        release_fn: Value,
        binding: Local,
    },
    BracketFinish {
        outcome: BracketOutcome,
        saved_mask: usize,
        binding: Local,
    },
    DiscardCleanupDone {
        saved_mask: usize,
        masked: bool,
        paused: Box<Discard>,
    },
    OnExitDiscardRunFin {
        saved_mask: usize,
        masked: bool,
        paused: Box<Discard>,
    },
    RestoreMask {
        saved_mask: usize,
        check_on_exit: bool,
        next: Box<Destination>,
    },
    EnsuringFinish {
        finalizer: Value,
        binding: Local,
    },
    EnsuringDone {
        outcome: BracketOutcome,
        saved_mask: usize,
        binding: Local,
    },
    OnExitDecide {
        interruptible: bool,
        decide: Value,
        binding: Local,
    },
    OnExitRunFin {
        outcome: BracketOutcome,
        saved_mask: usize,
        binding: Local,
    },
    OnExitFinish {
        outcome: BracketOutcome,
        saved_mask: usize,
        binding: Local,
    },
    CatchCause {
        handler: Value,
        binding: Local,
    },
    OrDie {
        binding: Local,
    },
    TimedFinish {
        start_ns: u64,
        binding: Local,
    },
    CachedComplete {
        cell_id: usize,
        next: Box<Destination>,
    },
    ProvideContext {
        context: Value,
        binding: Local,
    },
    WithServices {
        services: Vec<Value>,
        next: Box<Destination>,
    },
    RestoreFiberRef {
        key: String,
        previous: Option<Value>,
        binding: Local,
    },
    RestoreOwnerEvidence {
        previous: usize,
        evidence: Option<OwnerEvidence>,
        binding: Local,
    },
    RestoreEnvRefs {
        previous: BTreeMap<String, Value>,
        binding: Local,
    },
    RestoreRandom {
        previous: Option<usize>,
        rng_id: usize,
        binding: Local,
    },
    LayerBuildFinish {
        inner_owner: usize,
        parent_scope: usize,
        prev_owner: usize,
        prev_ev: Option<OwnerEvidence>,
        prev_memo: Option<Value>,
        memo_entry: Option<(usize, ObjectId)>,
        or_die: bool,
        target: LayerBuildTarget,
    },
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    RaiseFromCatch,
    CliStep {
        state: Box<CliRunState>,
        binding: Local,
    },
    ListSort {
        state: Box<ListSortState>,
        binding: Local,
    },
    #[cfg_attr(
        not(all(feature = "ffi", not(target_arch = "wasm32"))),
        allow(dead_code)
    )]
    HostSyncCallback {
        req_id: u64,
        remaining_args: VecDeque<Value>,
    },
    #[cfg_attr(
        not(all(feature = "ffi", not(target_arch = "wasm32"))),
        allow(dead_code)
    )]
    HostApplyChain {
        remaining_args: VecDeque<Value>,
    },
    #[cfg_attr(
        not(all(feature = "ffi", not(target_arch = "wasm32"))),
        allow(dead_code)
    )]
    ForeignLayerBuildFinish {
        or_die: bool,
        target: LayerBuildTarget,
    },
    DiscardFinalizer,
}

#[derive(Clone, PartialEq, Eq)]
enum MainStage {
    /// The root layer is evaluated; `eager_inits` and `main`, named here, come next.
    Root {
        main: Name,
        eager_inits: VecDeque<Name>,
    },
    /// Entry-module top-level value bindings evaluated before `main`.
    EagerInit {
        pending: VecDeque<Name>,
        main: Name,
    },
    Function,
    Task,
    Done,
}

struct Frame {
    recovery_id: Option<usize>,
    block: BlockLoc,
    at: usize,
    locals: Locals,
    vars: Vec<Value>,
    iterators: Vec<Value>,
    destination: Destination,
    evidence: Option<OwnerEvidence>,
}

struct Machine<'p, 'h> {
    heap: &'h mut Heap,
    program: &'p Program,
    execution: usize,
    /// None marks an initializer currently on the frame stack.
    globals: BTreeMap<Name, Option<Value>>,
    /// The sole strong owners of actual cell allocations.
    cells: Vec<Value>,
    /// The sole strong owners of root-owned single-flight `Lazy` cells.
    lazies: Vec<Value>,
    owners: Vec<OwnerState>,
    current_owner: usize,
    current_evidence: Option<OwnerEvidence>,
    frames: Vec<Frame>,
    activations: BTreeMap<usize, Activation>,
    providers: BTreeMap<usize, Provider>,
    segments: BTreeMap<usize, Segment>,
    continuations: BTreeMap<usize, CapturedSlot>,
    generators: BTreeMap<usize, GeneratorSlot>,
    invocations: BTreeMap<usize, Invocation>,
    discard: Option<Discard>,
    ready: Option<usize>,
    next_handler: usize,
    arguments: VecDeque<Value>,
    /// Consuming operands remain explicit roots until transferred/dropped.
    scratch: Vec<Value>,
    /// A computed result stays rooted while its operands are released.
    pending: Option<Value>,
    failure: Option<CauseToken>,
    failure_elected: bool,
    recoveries: BTreeMap<usize, RecoveryState>,
    next_recovery: usize,
    /// Owns a handler while fallible application has not installed its frame.
    pending_handler: Option<Value>,
    top: Option<Value>,
    stdout: String,
    stderr: String,
    program_args: Vec<String>,
    host_services: HostServices,
    fuel: u64,
    main_stage: MainStage,
    /// The provider of `Σ₀`, which no frame holds.
    root: Option<usize>,
    // Stage 4A cooperative concurrency, virtual clock, and dynamic layers.
    active_fiber: usize,
    next_fiber: usize,
    quantum: u32,
    parked_fibers: BTreeMap<usize, FiberContext>,
    fiber_table: BTreeMap<usize, FiberRecord>,
    run_queue: VecDeque<usize>,
    virtual_now_ns: u64,
    test_clock_mode: bool,
    test_clock_waiter: Option<TestClockAdvance>,
    timers: BTreeMap<(u64, usize), TimerEntry>,
    next_timer: usize,
    deferreds: BTreeMap<usize, DeferredState>,
    next_deferred: usize,
    coords: BTreeMap<usize, CoordState>,
    next_coord: usize,
    fiber_groups: BTreeMap<usize, FiberGroupState>,
    next_group: usize,
    memo_maps: BTreeMap<usize, MemoMapState>,
    next_memo: usize,
    cached_cells: BTreeMap<usize, CachedCellState>,
    next_cached: usize,
    isaac_rngs: BTreeMap<usize, primitives::IsaacRng>,
    next_rng: usize,
    closing_scopes: BTreeMap<usize, Box<ClosingScopeState>>,
    pending_provides: BTreeMap<usize, PendingProvide>,
    next_provide: usize,
    pending_resume_close: Option<usize>,
    pending_provide_result: Option<PendingProvideResult>,
    pending_layer_build: Option<(Value, usize, usize)>,
    inherited_services: Vec<Value>,
    inherited_tail_ops: Vec<InstalledOperation>,
    lazy_waiters: BTreeMap<ObjectId, Vec<(usize, Local)>>,
    fiber_refs: BTreeMap<String, Value>,
    mask_depth: usize,
    interrupt_requested: Option<u64>,
    seeded_random: Option<usize>,
    root_defects: Vec<CauseToken>,
    runtime_fibers_started: u64,
    host_mode: HostMode,
    #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
    bridge: Option<&'h mut (dyn ForeignBridge + 'static)>,
    host_callbacks: Option<&'h mut (dyn HostCallbacks + 'static)>,
    console_sink: Option<&'h mut (dyn ConsoleSink + 'static)>,
    foreign: ForeignState,
    external_interrupt: Option<Arc<AtomicBool>>,
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    test_wall_deadline: Option<Instant>,
    yield_on_idle: bool,
    idle_yield: Option<bool>,
    sandbox: SandboxRuntime,
    trace: Option<TraceRecorder>,
    /// The debugger of a stepped run, consulted only by its slice loop.
    debug: Option<Box<DebugRun>>,
    #[cfg_attr(
        not(feature = "vm-plugins"),
        allow(dead_code, reason = "a build without VM plugins links none")
    )]
    plugins: Option<LinkedPlugins>,
    native_ffi: LinkedFfi,
    #[cfg(not(target_arch = "wasm32"))]
    embed_host: Option<&'h mut dyn EmbedHostBridge>,
    #[cfg(not(target_arch = "wasm32"))]
    embed_pending_tasks: BTreeMap<u64, PendingEmbedHostTask>,
}

#[cfg(feature = "vm-plugins")]
pub(crate) type LinkedPlugins = Arc<dyn PluginInvoker>;
/// A build without VM plugins links none to a run.
#[cfg(not(feature = "vm-plugins"))]
pub(crate) type LinkedPlugins = ();

include!("program/async_state.rs");
include!("program/debugger.rs");
include!("program/tracing.rs");
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
include!("program/foreign.rs");
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
include!("program/foreign_calls.rs");
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
include!("program/foreign_cb.rs");
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
include!("program/foreign_poll.rs");
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
include!("program/foreign_layers.rs");
#[cfg(not(all(feature = "ffi", not(target_arch = "wasm32"))))]
include!("program/foreign_stub.rs");
include!("program/block_loc.rs");
include!("program/stepper.rs");
include!("program/driving.rs");
include!("program/driving_unwind.rs");
include!("program/returns.rs");
include!("program/calls.rs");
include!("program/values.rs");
include!("program/contexts.rs");
include!("program/scoped_values.rs");
include!("program/control_flow.rs");
include!("program/generators.rs");
include!("program/scope_finalizers.rs");
include!("program/owner_close.rs");
include!("program/frame_roots.rs");
include!("program/cleanup.rs");
include!("program/fibers.rs");
include!("program/fibers_wake.rs");
include!("program/scheduler.rs");
include!("program/scheduler_cleanup.rs");
include!("program/coords.rs");
include!("program/coords_race.rs");
include!("program/concurrency.rs");
include!("program/concurrency_par.rs");
include!("program/concurrency_race.rs");
include!("program/concurrency_def.rs");
include!("program/async_dests.rs");
include!("program/async_dests_unwind.rs");
include!("program/fiber_groups.rs");
include!("program/fiber_groups_stop.rs");
include!("program/manual_scope.rs");
include!("program/test_runner.rs");
include!("program/session_hooks.rs");
include!("program/hotswap_step.rs");
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
include!("program/attach_step.rs");
include!("program/image_hooks.rs");
include!("program/sandbox_hooks.rs");
include!("program/c_ffi.rs");
#[cfg(not(target_arch = "wasm32"))]
include!("program/embed_step.rs");
#[cfg(feature = "vm-plugins")]
include!("program/plugin_calls.rs");

#[cfg(test)]
mod tests {
    use super::*;
    use flick_core::ir::Lit;
    use flick_core::opt::perceus;
    use flick_vm_core::{DefectCode, ObjectId, ObjectToken};

    include!("program/tests/scope_modify.rs");
    include!("program/tests/boundary_roots.rs");
    include!("program/tests/unwind_defects.rs");
    include!("program/tests/arena_protocol.rs");
    include!("program/tests/compound_recovery.rs");
    include!("program/tests/recovery_integrity.rs");
}
