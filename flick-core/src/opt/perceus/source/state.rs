/// What the lowering of every definition reads.
#[expect(
    clippy::struct_excessive_bools,
    reason = "internal lowering mode flags"
)]
struct Context<'a> {
    declarations: Option<scalar_context::ScalarContext<'a>>,
    #[cfg(not(target_arch = "wasm32"))]
    c_catalog: c_abi::CTypeCatalog<'a>,
    allow_foreign_bridge: bool,
    stdlib_foreign_only: bool,
    #[cfg(not(target_arch = "wasm32"))]
    allow_native_c_ffi: bool,
    #[cfg(not(target_arch = "wasm32"))]
    c_structs: c_structs::CStructs,
    enable_reuse: bool,
    aggregates: AggregatePolicy,
    #[cfg(not(target_arch = "wasm32"))]
    ownership_plans: OwnershipPlans<'a>,
    /// What list fusion may trust, when it is on.
    #[cfg(not(target_arch = "wasm32"))]
    fusable: Option<Known<'a>>,
    #[cfg(not(target_arch = "wasm32"))]
    collect_fusion_report: bool,
    /// What transient sessions may trust, when they are on.
    #[cfg(not(target_arch = "wasm32"))]
    collections: Option<Known<'a>>,
    /// The functions marked `@no_alloc`, with the place of the attribute.
    demands: HashMap<Name, Span>,
    bridge_families: foreign_bridge::BridgeFamilies,
    module_dirs: BTreeMap<String, String>,
    sources: HashMap<Name, &'a Item>,
    external_globals: BTreeSet<Name>,
    collect_typed: bool,
    #[cfg(not(target_arch = "wasm32"))]
    modules: &'a [&'a Module],
}

/// The state of a lowering: the program so far, and what it still asks for.
struct Lower<'a> {
    cx: &'a Context<'a>,
    #[cfg(not(target_arch = "wasm32"))]
    list_fuse: Option<list_fuse::ListFuseContext<'a>>,
    #[cfg(not(target_arch = "wasm32"))]
    transient_sessions: Option<transient_sessions::TransientSessionContext<'a>>,
    /// Whether what the code asks for from now on is lowered when its turn comes.
    #[cfg(not(target_arch = "wasm32"))]
    in_turn: bool,
    /// Definitions lowered on their own, for [`Self::global`] to link.
    #[cfg(not(target_arch = "wasm32"))]
    apart: HashMap<&'a Name, definitions::Definition<'a>>,
    direct: Direct,
    current_in_fallback: bool,
    higher_rank_locals: HashMap<String, FallbackTarget>,
    initializers: HashMap<Name, CodeId>,
    queued_globals: HashSet<Name>,
    pending_globals: VecDeque<(Name, Option<Span>)>,
    program: Program,
    next: CodeId,
    loop_counter: u32,
    iterable_loops: HashMap<String, String>,
    active_for_loop: Option<String>,
    in_for_each_body: HashSet<String>,
    debug_owner: Option<Name>,
    /// The ownership plan of a definition lowered on its own.
    #[cfg(not(target_arch = "wasm32"))]
    plan: Option<ModuleOwnershipPlan>,
    optimize: Option<flick_ir::OptimizeMode>,
    debug_types: HashMap<String, TypeRef>,
    debug_entry: bool,
    typed: Option<debug_names::TypedCollector>,
}

impl<'a> Lower<'a> {
    fn new(cx: &'a Context<'a>) -> Self {
        Self {
            cx,
            #[cfg(not(target_arch = "wasm32"))]
            list_fuse: (cx.fusable.as_ref())
                .map(|known| list_fuse::ListFuseContext::new(known, cx.collect_fusion_report)),
            #[cfg(not(target_arch = "wasm32"))]
            transient_sessions: (cx.collections.as_ref())
                .map(|known| transient_sessions::TransientSessionContext::new(known, cx.modules)),
            #[cfg(not(target_arch = "wasm32"))]
            in_turn: false,
            #[cfg(not(target_arch = "wasm32"))]
            apart: HashMap::new(),
            direct: Direct::default(),
            current_in_fallback: false,
            higher_rank_locals: HashMap::new(),
            initializers: HashMap::new(),
            queued_globals: HashSet::new(),
            pending_globals: VecDeque::new(),
            program: Program::default(),
            next: 0,
            loop_counter: 0,
            iterable_loops: HashMap::new(),
            active_for_loop: None,
            in_for_each_body: HashSet::new(),
            optimize: None,
            debug_owner: None,
            #[cfg(not(target_arch = "wasm32"))]
            plan: None,
            debug_types: HashMap::new(),
            debug_entry: false,
            typed: (cx.collect_typed).then(debug_names::TypedCollector::default),
        }
    }
}
