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
        previous: flick_vm_core::StringMap<Value>,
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
    ListCb {
        state: Box<ListCbState>,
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
