//! Shared fiber, group, coordinator, deferred, cached-cell, generator, and
//! layer state types shared between Reference and Engine VMs.

use std::collections::VecDeque;

use flick_vm_core::IdMap;

use flick_vm_core::{CauseToken, ObjectId, Value};

use crate::evidence::OwnerEvidence;
use crate::value::KernelExitData;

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
pub enum FiberOutcome<V = Value, C = CauseToken> {
    Running,
    Success(V),
    Failure(C),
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
pub struct SupervisorHook<V = Value> {
    pub owner: usize,
    pub callback: V,
    pub services: Vec<V>,
}

/// Destination for a dynamic layer build or coordinator completion.
#[derive(Clone, Copy, Debug)]
pub enum LayerBuildTarget<B> {
    Local(B),
    Top,
    Provide(usize),
}

/// Identifies a suspended VM plugin host call waiting on a `HostWakeHub`
/// registration so the scheduler can poll or cancel it cleanly.
#[derive(Clone, Debug)]
pub struct PendingPluginWait {
    pub plugin: String,
    pub name: String,
}

/// Parked fiber state waiting on an external, native, or plugin host async task
/// (`ParkReason::HostTask { id }`). Shared between Reference and Engine.
pub struct PendingHostTask<B, V = Value> {
    pub fiber: usize,
    pub binding: B,
    pub catch_fn: Option<V>,
    pub plugin_wait: Option<PendingPluginWait>,
}

/// Reason a non-active fiber is parked out of `run_queue`.
#[derive(Clone, Copy, Debug)]
pub enum ParkReason<B, Id = ObjectId> {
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
    Lazy { lazy_id: Id },
    ForeignAsync { call_id: u64 },
    HostTask { id: u64 },
}

/// Scheduler bookkeeping record for one fiber ID.
pub struct FiberRecord<B, V = Value, C = CauseToken, Id = ObjectId> {
    pub owner: Option<usize>,
    pub outcome: FiberOutcome<V, C>,
    pub parked: Option<ParkReason<B, Id>>,
    pub waiters: Vec<FiberWaiter<B>>,
    pub supervisor: Option<SupervisorHook<V>>,
    pub coord_parent: Option<(usize, usize)>,
    pub group_watchers: Vec<(usize, usize)>,
    pub is_supervisor_of: Option<usize>,
    pub first_turn: Option<FirstTurn>,
}

/// A child from its start to its first wait. An interruption is held until
/// then, so that the child gets to register the cleanup of what it was given.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FirstTurn {
    /// The steps after which the turn ends without a wait.
    pub steps_left: u32,
    /// The fiber that asked for the interruption held.
    pub held: Option<u64>,
}

impl FirstTurn {
    /// The first turn of a child about to start.
    pub const NEW: Self = Self {
        steps_left: 16 * 1024,
        held: None,
    };
}

impl<B, V, C, Id> FiberRecord<B, V, C, Id> {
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
            first_turn: None,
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
pub struct FiberGroupEntry<V = Value> {
    pub fiber_id: usize,
    pub key: Option<V>,
    pub propagate_interruption: bool,
}

/// Shared state for `FiberSet`, `FiberMap`, and `FiberHandle`.
pub struct FiberGroupState<B, V = Value, C = CauseToken> {
    pub kind: FiberGroupKind,
    pub owner: usize,
    pub closed: bool,
    pub entries: IdMap<FiberGroupEntry<V>>,
    pub next_entry: usize,
    pub first_failure: Option<C>,
    pub join_waiters: Vec<(usize, B)>,
    pub empty_waiters: Vec<(usize, B)>,
}

/// Settled result stored in a [`DeferredState`].
pub enum DeferredOutcome<V = Value> {
    Exit(KernelExitData<V>),
    Task(V),
}

/// One-shot single-consumer/multi-waiter synchronization cell (`Deferred`).
pub struct DeferredState<B, V = Value> {
    pub outcome: Option<DeferredOutcome<V>>,
    pub waiters: Vec<(usize, B)>,
}

/// Cached entry stored inside [`CachedCellState`].
pub enum CachedEntry<V = Value> {
    Empty,
    Ready { value: V, expires_ns: Option<u64> },
}

/// State backing `Effect.cached` / `Effect.cached_with_ttl`.
pub struct CachedCellState<V = Value> {
    pub task: V,
    pub ttl_ns: Option<u64>,
    pub entry: CachedEntry<V>,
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
pub enum TimeoutKind<V = Value> {
    ThrowError,
    Option,
    OrElse(V),
}

/// Kind-specific coordinator state machine (`All`, `Race`, `Timeout`,
/// `WaitAll`, `OwnerHookWait`).
pub enum CoordKind<V = Value, C = CauseToken> {
    All {
        mode: AllMode,
        queued: VecDeque<(usize, V)>,
        children: Vec<usize>,
        results: Vec<Option<V>>,
        first_failure: Option<C>,
        stopping: bool,
        pending: usize,
        owner: usize,
    },
    Race {
        success_only: bool,
        children: Vec<usize>,
        pending: usize,
        winner: Option<FiberOutcome<V, C>>,
        failures: Option<C>,
        stopping: bool,
    },
    Timeout {
        child: usize,
        timer_id: usize,
        kind: TimeoutKind<V>,
        timed_out: bool,
        interrupted_by: Option<u64>,
    },
    WaitAll {
        pending: usize,
        done_value: V,
    },
    OwnerHookWait {
        owner: usize,
        pending: usize,
    },
}

/// Active structured-concurrency coordinator entry.
pub struct CoordState<B, V = Value, C = CauseToken> {
    pub parent_fiber: usize,
    pub target: LayerBuildTarget<B>,
    pub kind: CoordKind<V, C>,
}

/// Execution state for a single lazy sequence/generator instance.
pub enum GeneratorRun<CF, Code, B, V = Value> {
    Fresh {
        seq: V,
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
pub struct GeneratorSlot<CF, Code, B, V = Value> {
    pub run: GeneratorRun<CF, Code, B, V>,
    pub remaining: Option<usize>,
}

/// Saved previous `MEMO_REF_KEY` entry for restoration when leaving a layer
/// provider scope.
pub enum MemoRestore<V = Value> {
    Unchanged,
    Restore(Option<V>),
}

/// Active service layer provider scope installed on a fiber.
pub struct Provider<V = Value> {
    pub layer: V,
    pub owner: usize,
    pub previous: usize,
    pub restore_memo: MemoRestore<V>,
}

/// Pending `Layer.provide` build state awaiting child-layer build completion.
pub struct PendingProvide<B, V = Value> {
    pub owner: usize,
    pub previous: usize,
    pub body_thunk: V,
    pub saved_evidence: Option<OwnerEvidence>,
    pub prev_memo: Option<V>,
    pub binding: B,
}

/// Notification delivered to a suspended `Layer.provide` parent when a memo
/// or dynamic layer build completes.
pub enum PendingProvideResult<V = Value, C = CauseToken> {
    Ready(usize, V),
    Failed(usize, C),
}

/// Memoization state for a single shared layer within a `MemoMap`.
pub enum MemoEntryState<B, V = Value, C = CauseToken> {
    Building {
        waiters: Vec<(usize, bool, LayerBuildTarget<B>)>,
    },
    Ready(V),
    Failed(C),
}

/// One memoized dynamic layer entry with reference-counted scope observers.
pub struct MemoEntry<B, V = Value, C = CauseToken> {
    pub observers: usize,
    pub scope_owner: usize,
    pub state: MemoEntryState<B, V, C>,
}

/// Hierarchical layer memoization map scoped to a `Layer.run` or `Layer.fresh`.
pub struct MemoMapState<B, V = Value, C = CauseToken, Id = ObjectId> {
    pub parent: Option<usize>,
    pub entries: flick_vm_core::KeyedSlab<Id, MemoEntry<B, V, C>>,
}
