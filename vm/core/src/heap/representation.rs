#[derive(Debug)]
pub enum LayerData {
    Succeed { tag: Value, implementation: Value },
    // Strong graph edges: duplicate roots retain their independent tokens.
    Merge { left: Value, right: Value },
    /// Constant empty layer (`Layer.empty`).
    Empty,
    /// Constant layer built from an existing `Data::Context` (`Layer.succeed_context`).
    Context(Value),
    /// Dynamic layer built by calling `build(memo_map)` in a fresh/memoized scope.
    Dynamic { memo: bool, build: Value },
    /// Builds `inner` with a fresh unshared `MemoMap` (`Layer.fresh`).
    Fresh(Value),
    /// Builds every layer concurrently, later services replacing earlier ones.
    MergeAll(Vec<Value>),
    /// Builds `inner`, turning typed build failures into defects (`Layer.or_die`).
    OrDie(Value),
}

#[derive(Debug)]
pub enum DictionaryValue {
    Value(Value),
    Getter(Value),
}

impl DictionaryValue {
    pub fn value(&self) -> &Value {
        match self {
            Self::Value(value) | Self::Getter(value) => value,
        }
    }

    pub fn into_value(self) -> Value {
        match self {
            Self::Value(value) | Self::Getter(value) => value,
        }
    }
}

#[derive(Debug)]
pub enum LazyState {
    Pending(Value),
    /// Retains the original task and owning fiber until completion so a
    /// defect/abort/signal restores Pending or hands off to waiters cleanly (`#626`).
    Running {
        task: Value,
        owner: usize,
    },
    /// Unsynchronized fiber-local cell (`LazyMakeLocal`, O3): no waiters or
    /// cross-fiber ownership. `task` is `None` when no enclosing abort or
    /// interrupt catcher can observe a reset, so Perceus frees the task and its
    /// captures on `Pending -> Running`; `Some(task)` when a handler/catcher on
    /// the stack may catch an abort/interrupt and force the cell again.
    RunningLocal {
        task: Option<Value>,
    },
    DoneOk(Value),
    DoneCause(CauseToken),
}

#[derive(Debug)]
pub enum SeqData {
    FromList(Value),
    Generator {
        execution: usize,
        code: memory::CodeId,
        captures: Vec<Value>,
        limit: Option<usize>,
    },
}

#[derive(Debug)]
pub enum IteratorState {
    List {
        backing: Value,
        next: usize,
        end: usize,
    },
    Generator {
        id: usize,
    },
    Exhausted,
}

#[derive(Debug)]
pub enum ExitData {
    Success(Value),
    Failure(Value),
}

#[derive(Clone, Debug)]
pub enum DurationData {
    Millis(f64),
    Nanos(num_bigint::BigInt),
    Infinite,
    NegativeInfinite,
}

#[derive(Clone, Debug)]
pub enum TimeZoneData {
    Offset(f64),
    Named {
        id: String,
        fixed_seconds: Option<i32>,
        is_local: bool,
    },
}

#[derive(Clone, Debug)]
pub struct DateTimeData {
    pub ms: f64,
    pub zone: Option<TimeZoneData>,
}

#[derive(Clone, Debug)]
pub struct CronData {
    pub tz: TimeZoneData,
    pub fields: [Vec<i32>; 6],
    pub and: bool,
    pub first: [i32; 6],
    pub last: [i32; 6],
    pub next: [Vec<i32>; 6],
    pub prev: [Vec<i32>; 6],
}

#[derive(Debug)]
pub struct GraphNode {
    pub index: i32,
    pub data: Value,
}

#[derive(Debug)]
pub struct GraphEdge {
    pub index: i32,
    pub source: i32,
    pub target: i32,
    pub data: Value,
}

#[derive(Debug)]
pub struct GraphData {
    pub directed: bool,
    pub nodes: Vec<GraphNode>,
    pub edges: Vec<GraphEdge>,
    pub adj: BTreeMap<i32, Vec<i32>>,
    pub radj: BTreeMap<i32, Vec<i32>>,
    pub next_node: i32,
    pub next_edge: i32,
}

#[derive(Debug)]
pub struct GraphWalkerData {
    pub indices: Vec<Value>,
    pub values: Vec<Value>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReuseKind {
    Tagged,
    Record,
}

#[derive(Debug)]
pub enum Data {
    /// Detached 0-child slot held by a frame-limited reuse token between
    /// `DropReuse` and a matching `Reuse`/`ReuseWithDicts`/`ReuseRecord` or `Drop`.
    ReuseToken {
        kind: ReuseKind,
        capacity: usize,
        layout: Option<memory::CellLayout>,
    },
    /// Counted fallback cell owning an unboxed aggregate value across
    /// polymorphic or uniform-representation boundaries.
    BoxedAggregate {
        layout: Option<memory::CellLayout>,
        value: Box<Value>,
    },
    RecoveryResult {
        execution: usize,
        recovery_id: usize,
        selected: Option<Value>,
    },
    Cause(causes::CauseData),
    /// The failure of a `tail` arm on its way to `handler` (see `handler_signals`).
    HandlerSignal {
        handler: usize,
        cause: Value,
    },
    CauseReason(causes::StoredReason),
    Duration(DurationData),
    Defect(DefectSpec),
    ServiceTag {
        key: String,
    },
    Layer(LayerData),
    String(String),
    /// Exact UTF-16 code units for strings containing lone surrogates.
    Utf16(Vec<u16>),
    /// Immutable packed byte buffer (`packages/std/src/Bytes.fl`).
    Bytes(SharedBytes),
    /// JSON `null` leaf value shared by `Json`, `JsonPatch`, `Schema`, and `Codec`.
    JsonNull,
    /// Exact decimal `value * 10^-scale` (`packages/std/src/BigDecimal.fl`).
    BigDecimal {
        value: num_bigint::BigInt,
        scale: i64,
    },
    /// Compiled immutable regular expression (`packages/std/src/RegExp.fl`).
    RegExp {
        pattern: String,
        flags: String,
        global: bool,
        compiled: Regex,
    },
    BigInt(String),
    Tagged {
        tag: String,
        /// Physical storage owns ordinary prefix AND evidence suffix.
        ordinary_fields: usize,
        fields: Vec<Value>,
        /// Optional target-independent cell layout for reuse compatibility.
        layout: Option<memory::CellLayout>,
    },
    /// O(1) counted view over a flat `$list` `Data::Tagged` backing array.
    ListSlice {
        backing: Value,
        offset: usize,
        len: usize,
    },
    Record(RecordFields),
    Dictionary(Vec<(DictLabelId, DictionaryValue)>),
    Closure {
        execution: usize,
        code: memory::CodeId,
        captures: Vec<Value>,
    },
    Task {
        execution: usize,
        code: memory::CodeId,
        captures: Vec<Value>,
    },
    Continuation {
        execution: usize,
        id: usize,
    },
    /// A fixed-size contiguous backing. Like a Ref, this is a root, not an
    /// owning edge in a possibly cyclic graph of mutable local values.
    LocalArray {
        execution: usize,
        fields: Vec<Value>,
    },
    Cell {
        execution: usize,
        contents: Option<Value>,
    },
    Var {
        execution: usize,
        contents: Option<Value>,
    },
    Lazy {
        execution: usize,
        /// `Some(fiber)` for an O3 local cell (`LazyMakeLocal`), `None` for shared `LazyMake`.
        local_owner: Option<usize>,
        state: Option<LazyState>,
    },
    Arena {
        execution: usize,
        contents: Vec<Value>,
        /// The reservation of a budgeted arena, released with its slots.
        block: Option<Box<ArenaBlock>>,
    },
    Seq(SeqData),
    Iterator {
        execution: usize,
        state: IteratorState,
    },
    Label(String),
    Exit(ExitData),
    DateTime(DateTimeData),
    TimeZone(TimeZoneData),
    Cron(Box<CronData>),
    Graph(Box<GraphData>),
    GraphWalker(GraphWalkerData),
    /// Immutable built service context (`Context r`).
    Context(crate::StringMap<Value>),
    /// Fiber-local reference definition (`Context.Reference a`).
    ContextRef {
        key: String,
        default_fn: Value,
    },
    /// Execution-scoped handle to a cooperative fiber (`Fiber e a`).
    FiberHandle {
        execution: usize,
        id: usize,
    },
    /// Execution-scoped handle to a one-shot `Deferred e a`.
    Deferred {
        execution: usize,
        id: usize,
    },
    /// Execution-scoped handle to a `Layer.MemoMap`.
    MemoMap {
        execution: usize,
        id: usize,
    },
    /// Execution-scoped handle to a `FiberSet` / `FiberMap` / `FiberHandle`.
    FiberGroup {
        execution: usize,
        id: usize,
    },
    /// Callable `restore : Eff -> Eff` passed to `uninterruptible_mask`/`interruptible_mask`.
    MaskRestore {
        execution: usize,
        outer_mask: usize,
    },
    /// Task returned by `MaskRestore(task)` running at `target_mask`.
    MaskedTask {
        target_mask: usize,
        task: Value,
    },
    /// Task returned by `Effect.cached*` that reads or runs `CachedCell(id)`.
    CachedRunTask {
        execution: usize,
        id: usize,
    },
    /// Task returned by `Effect.cached_invalidate_with_ttl` clearing `CachedCell(id)`.
    CachedInvalidateTask {
        execution: usize,
        id: usize,
    },
    /// Task returned by `Deferred.poll` yielding or failing with `ExitData`.
    ExitTask(ExitData),
    /// Captured services and fiber-local refs for running acquired resources later.
    CapturedEnv {
        services: Vec<Value>,
        refs: crate::StringMap<Value>,
    },
    /// Counted handle to a host object/function/Effect owned by the Node `HostBridge`.
    ForeignHandle {
        execution: usize,
        host_id: u64,
    },
    /// Counted handle marking a cycle back-edge in an untrusted host value.
    ForeignCycle {
        execution: usize,
        host_id: u64,
    },
    /// Counted handle to a native C pointer or external resource with optional C finalizer.
    NativeHandle(NativeHandle),
    /// Immutable CLI command specification owning parameter dictionaries and handler.
    CliSpec(Box<CliSpec>),
    /// CLI parameter multiplicity token (`Cli.required`, `Cli.optional`, `Cli.many`).
    CliMulti(CliMultiplicity),
    /// Mutable O(1) amortized ring-buffer queue (`packages/std/src/Queue.fl`).
    Queue(Box<QueueState>),
    /// Immutable HAMT collision leaf holding `(key, value)` entries in insertion order.
    /// `edit_token == 0` marks a persistent node; a non-zero token identifies the
    /// bounded transient session that allocated or copied this node.
    HamtLeaf {
        hash: u32,
        edit_token: u64,
        entries: Vec<(Value, Value)>,
    },
    /// Immutable 32-way compressed HAMT branch (5-bit LSB-first fragments).
    HamtBranch {
        bitmap: u32,
        edit_token: u64,
        children: Vec<Value>,
    },
    /// Bounded edit-token transient collection session (`#2563`).
    TransientSession(Box<TransientSessionData>),
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum AsciiState {
    #[default]
    Unknown,
    Ascii,
    NonAscii,
}

#[derive(Debug)]
pub struct Object {
    pub(crate) references: usize,
    ref_handles: Option<Arc<()>>,
    owner_module: Option<u32>,
    pub ascii_state: AsciiState,
    bytes: usize,
    pub data: Data,
}

impl Object {
    /// Overrides the raw reference count for internal overflow-recovery fixtures.
    #[doc(hidden)]
    pub const fn set_references(&mut self, references: usize) {
        self.references = references;
    }
}

#[derive(Debug)]
struct Slot {
    generation: usize,
    object: Option<Object>,
}

#[derive(Debug)]
pub struct Heap {
    pub identity: usize,
    objects: Vec<Slot>,
    free_list: Vec<usize>,
    stats: Stats,
    live_bytes: usize,
    peak_live_bytes: usize,
    byte_limit: Option<usize>,
    byte_limit_exceeded: bool,
    reuse_enabled: bool,
    record_shape_config: RecordShapeConfig,
    shape_pool: Option<Box<shape_pool::ShapePool>>,
    pub shape_transitions: Option<Box<ShapeTransitions>>,
    // Weak metadata: only live tag identities, never owned language tokens.
    service_tags: BTreeMap<String, ObjectId>,
    // Freed unresumed continuations queued for deterministic VM unwind/finalization.
    dropped_continuations: Vec<(usize, usize)>,
    // Freed foreign handles queued for deterministic release on the Node HostBridge.
    released_foreign_handles: Vec<(usize, u64)>,
    // Lazy UTF-16 code-unit side-cache for non-ASCII `Data::String` slots,
    // keyed by backing slot index and evicted on slot release or replacement.
    utf16_cache: HashMap<usize, Box<[u16]>>,
    utf16_cache_bytes: usize,
    // Optional module attribution for live heap inventory and module unloading.
    active_module: Option<u32>,
    module_names: Vec<String>,
    module_indices: BTreeMap<String, u32>,
    pending_drops: Vec<PendingDrop>,
    pending_drop_items: usize,
    drop_budget: Option<usize>,
    live_eager_finalizers: usize,
    ref_schedule: RefSchedule,
    // Blocks of closed arenas, until the last host operation on them ends.
    closed_blocks: Vec<(ObjectId, Box<ArenaBlock>)>,
    // What the blocks of arenas take.
    reserved: Count,
    // The most that this heap took with those of finished runs beside it.
    storage: StorageBytes,
    // Monotonic generator for non-zero transient session edit tokens.
    edit_token_gen: u64,
}

static NEXT_HEAP: AtomicUsize = AtomicUsize::new(0);

impl Default for Heap {
    fn default() -> Self {
        Self::new()
    }
}
