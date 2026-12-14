//! Shared fiber, group, coordinator, deferred, cached-cell, generator, and
//! layer state types shared between Reference and Engine VMs.

use std::collections::{BTreeMap, VecDeque};

use flick_vm_core::{CauseToken, ExitData, ObjectId, Value};

use crate::evidence::OwnerEvidence;

/// Scheduled timer action parameterized by wakeup binding type `B`
/// (`Local` in Reference vs `usize` register index in Engine).
pub enum TimerAction<B> {
    WakeSleep { fiber: usize, binding: B },
    FireTimeout { coord_id: usize },
}

/// Active virtual or live-wall timer queue entry.
pub struct TimerEntry<B> {
    pub id: usize,
    pub deadline_ns: u64,
    pub action: TimerAction<B>,
}

/// Pending `TestClock` advance transition triggered when `TestClock` advances
/// virtual time across queued timers.
#[derive(Clone, Copy, Debug)]
pub struct TestClockAdvance<B> {
    pub caller_fiber: usize,
    pub binding: B,
    pub target_ns: u64,
}

/// Completion outcome recorded on every spawned fiber in `fiber_table`.
pub enum FiberOutcome {
    Running,
    Success(Value),
    Failure(CauseToken),
}

/// Waiter kind registered on a running target fiber.
#[derive(Clone, Copy)]
pub enum FiberWaitKind<B> {
    Join(B),
    Await(B),
    Interrupt(B),
    CoordDone { coord_id: usize, index: usize },
}

/// Waiter waiting for a fiber to finish or react to an interrupt request.
#[derive(Clone, Copy)]
pub struct FiberWaiter<B> {
    pub fiber: usize,
    pub kind: FiberWaitKind<B>,
}

/// Owner-scoped supervisor hook installed on structured/supervised child fibers.
pub struct SupervisorHook {
    pub owner: usize,
    pub callback: Value,
    pub services: Vec<Value>,
}

/// Destination for a dynamic layer build or coordinator completion.
#[derive(Clone, Copy, Debug)]
pub enum LayerBuildTarget<B> {
    Local(B),
    Top,
    Provide(usize),
}

/// Reason a non-active fiber is parked out of `run_queue`.
#[derive(Clone, Copy, Debug)]
pub enum ParkReason<B> {
    Deferred { id: usize },
    Fiber { target: usize },
    Sleep { timer_id: usize },
    Never,
    Coord { coord_id: usize },
    MemoWait { target: LayerBuildTarget<B> },
    OwnerChildren { owner: usize },
    OwnerHook { owner: usize },
    FiberGroupJoin,
    FiberGroupEmpty,
    TestClock,
    Lazy { lazy_id: ObjectId },
    ForeignAsync { call_id: u64 },
    HostTask { id: u64 },
}

/// Scheduler bookkeeping record for one fiber ID.
pub struct FiberRecord<B> {
    pub owner: Option<usize>,
    pub outcome: FiberOutcome,
    pub parked: Option<ParkReason<B>>,
    pub waiters: Vec<FiberWaiter<B>>,
    pub supervisor: Option<SupervisorHook>,
    pub coord_parent: Option<(usize, usize)>,
    pub group_watchers: Vec<(usize, usize)>,
    pub is_supervisor_of: Option<usize>,
}

impl<B> FiberRecord<B> {
    /// Creates an empty running root fiber record with no parent or watchers.
    pub const fn root() -> Self {
        Self {
            owner: None,
            outcome: FiberOutcome::Running,
            parked: None,
            waiters: Vec::new(),
            supervisor: None,
            coord_parent: None,
            group_watchers: Vec::new(),
            is_supervisor_of: None,
        }
    }
}

/// Structured fiber collection kind (`FiberSet`, `FiberMap`, `FiberHandle`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FiberGroupKind {
    Set,
    Map,
    Handle,
}

/// One membership slot inside a [`FiberGroupState`].
pub struct FiberGroupEntry {
    pub fiber_id: usize,
    pub key: Option<Value>,
    pub propagate_interruption: bool,
}

/// Shared state for `FiberSet`, `FiberMap`, and `FiberHandle`.
pub struct FiberGroupState<B> {
    pub kind: FiberGroupKind,
    pub owner: usize,
    pub closed: bool,
    pub entries: BTreeMap<usize, FiberGroupEntry>,
    pub next_entry: usize,
    pub first_failure: Option<CauseToken>,
    pub join_waiters: Vec<(usize, B)>,
    pub empty_waiters: Vec<(usize, B)>,
}

/// Settled result stored in a [`DeferredState`].
pub enum DeferredOutcome {
    Exit(ExitData),
    Task(Value),
}

/// One-shot single-consumer/multi-waiter synchronization cell (`Deferred`).
pub struct DeferredState<B> {
    pub outcome: Option<DeferredOutcome>,
    pub waiters: Vec<(usize, B)>,
}

/// Cached entry stored inside [`CachedCellState`].
pub enum CachedEntry {
    Empty,
    Ready {
        value: Value,
        expires_ns: Option<u64>,
    },
}

/// State backing `Effect.cached` / `Effect.cached_with_ttl`.
pub struct CachedCellState {
    pub task: Value,
    pub ttl_ns: Option<u64>,
    pub entry: CachedEntry,
}

/// Combination mode for `CoordKind::All` structured concurrency coordinators.
pub enum AllMode {
    Pair,
    List,
    Results,
    Exits,
    MergeLayers {
        scopes: Vec<usize>,
        parent_owner: usize,
        or_die: bool,
    },
    JoinAll,
    AwaitAll,
}

/// Timeout completion behavior (`Timeout`, `TimeoutOption`, `TimeoutOrElse`).
pub enum TimeoutKind {
    ThrowError,
    Option,
    OrElse(Value),
}

/// Kind-specific coordinator state machine (`All`, `Race`, `Timeout`,
/// `WaitAll`, `OwnerHookWait`).
pub enum CoordKind {
    All {
        mode: AllMode,
        queued: VecDeque<(usize, Value)>,
        children: Vec<usize>,
        results: Vec<Option<Value>>,
        first_failure: Option<CauseToken>,
        stopping: bool,
        pending: usize,
        owner: usize,
    },
    Race {
        success_only: bool,
        children: Vec<usize>,
        pending: usize,
        winner: Option<FiberOutcome>,
        failures: Option<CauseToken>,
        stopping: bool,
    },
    Timeout {
        child: usize,
        timer_id: usize,
        kind: TimeoutKind,
        timed_out: bool,
        interrupted_by: Option<u64>,
    },
    WaitAll {
        pending: usize,
        done_value: Value,
    },
    OwnerHookWait {
        owner: usize,
        pending: usize,
    },
}

/// Active structured-concurrency coordinator entry.
pub struct CoordState<B> {
    pub parent_fiber: usize,
    pub target: LayerBuildTarget<B>,
    pub kind: CoordKind,
}

/// Execution state for a single lazy sequence/generator instance.
pub enum GeneratorRun<CF, Code, B> {
    Fresh {
        seq: Value,
        code: Code,
    },
    Suspended {
        frames: CF,
        owner: usize,
        yield_binding: B,
    },
    Running,
    Done,
}

/// Metadata + active state for one generator slot.
pub struct GeneratorSlot<CF, Code, B> {
    pub run: GeneratorRun<CF, Code, B>,
    pub remaining: Option<usize>,
}

/// Saved previous `MEMO_REF_KEY` entry for restoration when leaving a layer
/// provider scope.
pub enum MemoRestore {
    Unchanged,
    Restore(Option<Value>),
}

/// Active service layer provider scope installed on a fiber.
pub struct Provider {
    pub layer: Value,
    pub owner: usize,
    pub previous: usize,
    pub restore_memo: MemoRestore,
}

/// Pending `Layer.provide` build state awaiting child-layer build completion.
pub struct PendingProvide<B> {
    pub owner: usize,
    pub previous: usize,
    pub body_thunk: Value,
    pub saved_evidence: Option<OwnerEvidence>,
    pub prev_memo: Option<Value>,
    pub binding: B,
}

/// Notification delivered to a suspended `Layer.provide` parent when a memo
/// or dynamic layer build completes.
pub enum PendingProvideResult {
    Ready(usize, Value),
    Failed(usize, CauseToken),
}

/// Memoization state for a single shared layer within a `MemoMap`.
pub enum MemoEntryState<B> {
    Building {
        waiters: Vec<(usize, bool, LayerBuildTarget<B>)>,
    },
    Ready(Value),
    Failed(CauseToken),
}

/// One memoized dynamic layer entry with reference-counted scope observers.
pub struct MemoEntry<B> {
    pub observers: usize,
    pub scope_owner: usize,
    pub state: MemoEntryState<B>,
}

/// Hierarchical layer memoization map scoped to a `Layer.run` or `Layer.fresh`.
pub struct MemoMapState<B> {
    pub parent: Option<usize>,
    pub entries: BTreeMap<ObjectId, MemoEntry<B>>,
}
