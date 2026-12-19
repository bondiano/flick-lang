//! Checked compiler IR to closure-converted, explicitly owned ANF.
//!
//! Both debug and optimized modules use this same entry point. Unsupported
//! forms are errors with their original source span, never a fallback to
//! the substitution model. Generated branch helpers are transparent code
//! boundaries, not source-function return boundaries.

mod aggregates;
mod app_fail;
#[cfg(not(target_arch = "wasm32"))]
mod c_abi;
#[cfg(not(target_arch = "wasm32"))]
mod c_abi_call;
#[cfg(not(target_arch = "wasm32"))]
mod c_structs;
mod cli;
mod code_builder;
pub use aggregates::{AggregatePolicy, FallbackTarget};
mod core_lists;
mod core_lists_array;
mod core_lists_cb;
mod core_lists_ops;
mod core_records;
mod core_records_ops;
mod core_scalars;
mod core_strings;
mod debug_names;
mod derived;
mod dictionaries;
mod eff_combinators;
mod expr_builder;
mod failures;
mod foreign_bridge;
mod free;
mod handlers;
mod helpers;
mod layers;
mod lazy_scope;
mod list_collections;
mod list_range;
mod list_show;
mod local_array;
mod loops;
mod lower_error;
pub use lower_error::LowerError;
use lower_error::unsupported;
mod matches;
mod numeric_primitives;
mod option_map2;
mod records;
mod result_map2;
mod scalar_context;
mod seq;
#[cfg(not(target_arch = "wasm32"))]
mod specialize_bridge;
mod std_arbitrary;
mod std_arbitrary_entries;
mod std_arbitrary_model;
mod std_arbitrary_node;
mod std_arbitrary_run;
mod std_arbitrary_schema;
mod std_async;
mod std_cache;
mod std_channel_control;
mod std_channel_core;
mod std_channel_run;
mod std_channel_text;
mod std_channel_transform;
mod std_check;
mod std_check_props;
mod std_chunk;
mod std_chunk_ops;
mod std_codec;
mod std_codec_meta;
mod std_codec_ops;
mod std_codec_std;
mod std_combine;
mod std_config;
mod std_config_prov;
mod std_crypto;
mod std_datetime_cron;
mod std_duration;
mod std_effect_coll;
mod std_effect_ops;
mod std_events_rep;
mod std_ext_rt;
mod std_functional;
mod std_graph;
mod std_graph_ops;
mod std_hash_map;
mod std_hash_map_bucket;
mod std_hash_map_ops;
mod std_hash_set;
mod std_host_vm;
mod std_http_vm;
mod std_http_vm_params;
mod std_http_vm_resp;
mod std_json_decimal_regexp;
mod std_layer;
mod std_layer_map;
mod std_metric;
mod std_metric_ops;
mod std_observe_log;
mod std_observe_refs;
mod std_observe_span;
mod std_observe_trace;
mod std_outcome;
mod std_part_sem;
mod std_path;
mod std_pool;
mod std_pubsub;
mod std_queue;
mod std_rc;
mod std_request;
mod std_request_ops;
mod std_sched_plan;
mod std_schedule;
mod std_schedule_comb;
mod std_schedule_run;
mod std_schema;
mod std_schema_compound;
mod std_schema_enum;
mod std_schema_route;
mod std_schema_rt;
mod std_schema_rt_adt;
mod std_schema_rt_block;
mod std_schema_rt_fln;
mod std_schema_rt_gen;
mod std_schema_rt_gen_kind;
mod std_schema_rt_more;
mod std_schema_rt_obj;
mod std_schema_rt_route;
mod std_schema_rt_route_match;
mod std_schema_rt_route_try;
mod std_schema_rt_tree;
mod std_schema_rt_val;
mod std_scoped_cache;
mod std_scoped_res;
mod std_sink_core;
mod std_sink_folds;
mod std_sql;
mod std_sql_sqlite;
mod std_stream_combine;
mod std_stream_core;
mod std_stream_errors;
mod std_stream_pipe;
mod std_stream_split;
mod std_stream_transform;
mod std_stream_window;
mod std_sync;
mod std_test_gen;
mod std_tx;
mod std_tx_coll;
mod std_tx_lock;
mod std_tx_queue;
mod storage;
mod strings;
mod structural;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_host_foreign;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

#[cfg(not(target_arch = "wasm32"))]
use flick_backend_support::ownership::ModuleOwnershipPlan;
#[cfg(not(target_arch = "wasm32"))]
use flick_backend_support::specialize::SpecializedProgram;
use flick_ir::{Constructor, Dict, Foreign, InstanceInfo, Shape, TypeRef};

use crate::iface::Interface;
use crate::ir::memory::{
    self, ArenaIntrinsic, Block, CodeId, DebugFunctionKind, Exit, Function, Global, HostPrimitive,
    Instruction, Intrinsic, Local, MemorySpan, Name, Operation, Program, ValueRep,
};
use crate::ir::{
    Arm, BinOp, Expr, ExprKind, ExprLang, Item, ItemKind, Lit, Module, Param, Pat, Stage, Stmt,
};
use crate::source::Span;
use crate::types::lang::Lang;

use super::reuse::{self, CandidateShape};
use super::{insert_fbip_with_hints, insert_without_reuse};
use free::{free, given};

type Env = HashMap<String, Local>;

/// Lowers the entry-reachable checked definitions, then inserts ownership
/// operations in every generated function. Supply builtins as well as the
/// compiled modules, as the other reference-model entry point does.
/// This is an explicit memory-lowering API, not a change to JS/Go codegen.
pub fn lower<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    entry: &Name,
) -> Result<Program, LowerError> {
    lower_in(
        modules,
        &[entry],
        None,
        false,
        false,
        false,
        true,
        BTreeMap::new(),
        BTreeSet::new(),
        AggregatePolicy::default(),
    )
}

/// Lowers the entry-reachable checked definitions using an explicit
/// [`AggregatePolicy`] to lower selected constructors/types as unboxed
/// by-value aggregates (`ValueRep::Aggregate`).
pub fn lower_with_aggregates<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    entry: &Name,
    aggregates: AggregatePolicy,
) -> Result<Program, LowerError> {
    lower_in(
        modules,
        &[entry],
        None,
        false,
        false,
        false,
        true,
        BTreeMap::new(),
        BTreeSet::new(),
        aggregates,
    )
}

/// Lowers the entry-reachable checked definitions with FBIP reuse disabled
/// (pure `dup`/`drop` baseline for reuse-vs-non-reuse equivalence tests and
/// allocation measurements).
pub fn lower_without_reuse<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    entry: &Name,
) -> Result<Program, LowerError> {
    lower_in(
        modules,
        &[entry],
        None,
        false,
        false,
        false,
        false,
        BTreeMap::new(),
        BTreeSet::new(),
        AggregatePolicy::default(),
    )
}

/// Adds matching checked compiler declaration facts, including private/open
/// representations. This is not validation of arbitrarily forged IR+interfaces.
/// Overloaded scalar bindings fail closed without these facts.
pub fn lower_with_declarations<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    declarations: impl IntoIterator<Item = &'a Interface>,
    entry: &Name,
) -> Result<Program, LowerError> {
    lower_roots_with_declarations(modules, declarations, &[entry])
}

/// [`lower_with_declarations`] of every definition one of `roots` reaches:
/// the entry and what a runner evaluates beside it, such as the layer of the
/// services it provides.
pub fn lower_roots_with_declarations<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    declarations: impl IntoIterator<Item = &'a Interface>,
    roots: &[&Name],
) -> Result<Program, LowerError> {
    let declarations =
        scalar_context::ScalarContext::new(declarations).map_err(LowerError::Declarations)?;
    lower_in(
        modules,
        roots,
        Some(declarations),
        false,
        false,
        false,
        true,
        BTreeMap::new(),
        BTreeSet::new(),
        AggregatePolicy::default(),
    )
}

/// Lowers a `#743` [`SpecializedProgram`](flick_backend_support::specialize::SpecializedProgram)
/// together with its source [`Module`]s starting from `entry`, automatically
/// deriving unboxed aggregate selections, typed-cell
/// [`CellLayout`](crate::ir::memory::CellLayout) descriptors, and
/// `BoxAggregate` / `UnboxBorrow` / `UnboxConsume` fallback boundaries from
/// `#742` [`TypeLayout`](flick_backend_support::layout::TypeLayout)s.
#[cfg(not(target_arch = "wasm32"))]
pub fn lower_specialized<'a>(
    modules: &'a [Module],
    specialized: &'a SpecializedProgram,
    declarations: impl IntoIterator<Item = &'a Interface>,
    entry: &Name,
) -> Result<Program, LowerError> {
    lower_roots_specialized(modules, specialized, declarations, &[entry])
}

/// Lowers a `#743` [`SpecializedProgram`](flick_backend_support::specialize::SpecializedProgram)
/// for all `roots` with automatic `#742` layout selection and `#743` fallback
/// boxing/unboxing.
#[cfg(not(target_arch = "wasm32"))]
pub fn lower_roots_specialized<'a>(
    modules: &'a [Module],
    specialized: &'a SpecializedProgram,
    declarations: impl IntoIterator<Item = &'a Interface>,
    roots: &[&Name],
) -> Result<Program, LowerError> {
    let materialized = specialize_bridge::materialize_specialized_modules(modules, specialized);
    let policy = AggregatePolicy::from_specialized(&materialized, specialized);
    let decls: Vec<&Interface> = declarations.into_iter().collect();
    lower_roots_with_aggregates(&materialized, decls, roots, policy)
}

/// [`lower_roots_with_declarations`] with an explicit [`AggregatePolicy`]
/// selecting which constructors/types lower as unboxed by-value aggregates.
pub fn lower_roots_with_aggregates<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    declarations: impl IntoIterator<Item = &'a Interface>,
    roots: &[&Name],
    aggregates: AggregatePolicy,
) -> Result<Program, LowerError> {
    let declarations =
        scalar_context::ScalarContext::new(declarations).map_err(LowerError::Declarations)?;
    lower_in(
        modules,
        roots,
        Some(declarations),
        false,
        false,
        false,
        true,
        BTreeMap::new(),
        BTreeSet::new(),
        aggregates,
    )
}

/// [`lower_roots_with_declarations`] with FBIP reuse disabled (pure `dup`/`drop`
/// baseline for measuring allocations and comparing reused vs non-reused execution).
pub fn lower_roots_with_declarations_without_reuse<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    declarations: impl IntoIterator<Item = &'a Interface>,
    roots: &[&Name],
) -> Result<Program, LowerError> {
    let declarations =
        scalar_context::ScalarContext::new(declarations).map_err(LowerError::Declarations)?;
    lower_in(
        modules,
        roots,
        Some(declarations),
        false,
        false,
        false,
        false,
        BTreeMap::new(),
        BTreeSet::new(),
        AggregatePolicy::default(),
    )
}

/// Explicitly opts into lowering unadapted `foreign` declarations to
/// [`Operation::ForeignCall`] for callers that supply a counted host bridge.
/// `module_dirs` maps module names to their source directory for resolving
/// relative `./*.mjs` foreign modules.
pub fn lower_roots_with_foreign_bridge<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    declarations: impl IntoIterator<Item = &'a Interface>,
    roots: &[&Name],
    module_dirs: BTreeMap<String, String>,
) -> Result<Program, LowerError> {
    let declarations =
        scalar_context::ScalarContext::new(declarations).map_err(LowerError::Declarations)?;
    lower_in(
        modules,
        roots,
        Some(declarations),
        true,
        false,
        false,
        true,
        module_dirs,
        BTreeSet::new(),
        AggregatePolicy::default(),
    )
}

/// Lowers `roots` bridging only built-in `flick:*` foreign declarations (such
/// as `flick:http/*`) while continuing to reject unknown user foreign modules.
pub fn lower_roots_with_stdlib_bridge<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    declarations: impl IntoIterator<Item = &'a Interface>,
    roots: &[&Name],
    module_dirs: BTreeMap<String, String>,
    aggregates: AggregatePolicy,
) -> Result<Program, LowerError> {
    let declarations =
        scalar_context::ScalarContext::new(declarations).map_err(LowerError::Declarations)?;
    lower_in(
        modules,
        roots,
        Some(declarations),
        true,
        true,
        cfg!(not(target_arch = "wasm32")),
        true,
        module_dirs,
        BTreeSet::new(),
        aggregates,
    )
}

/// Lowers client-side REPL attach phrases or redefinitions referencing
/// `external_globals` already resident in a remote VM session.
pub fn lower_roots_for_attach_client<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    declarations: impl IntoIterator<Item = &'a Interface>,
    roots: &[&Name],
    external_globals: BTreeSet<Name>,
    allow_stdlib_bridge: bool,
) -> Result<Program, LowerError> {
    let declarations =
        scalar_context::ScalarContext::new(declarations).map_err(LowerError::Declarations)?;
    lower_in(
        modules,
        roots,
        Some(declarations),
        allow_stdlib_bridge,
        allow_stdlib_bridge,
        cfg!(not(target_arch = "wasm32")),
        true,
        BTreeMap::new(),
        external_globals,
        AggregatePolicy::default(),
    )
}

#[expect(
    clippy::too_many_arguments,
    clippy::fn_params_excessive_bools,
    reason = "internal Perceus lowering entry point shared by all public wrappers"
)]
fn lower_in<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    roots: &[&Name],
    declarations: Option<scalar_context::ScalarContext<'a>>,
    allow_foreign_bridge: bool,
    stdlib_foreign_only: bool,
    allow_native_c_ffi: bool,
    enable_reuse: bool,
    module_dirs: BTreeMap<String, String>,
    external_globals: BTreeSet<Name>,
    aggregates: AggregatePolicy,
) -> Result<Program, LowerError> {
    let module_vec: Vec<&'a Module> = modules.into_iter().collect();
    #[cfg(not(target_arch = "wasm32"))]
    let c_catalog = c_abi::CTypeCatalog::from_modules(&module_vec);
    #[cfg(target_arch = "wasm32")]
    let _ = allow_native_c_ffi;
    let reached =
        flick_ir::Program::reached_from(&module_vec, roots.iter().map(|name| name.module.as_str()));
    #[cfg(not(target_arch = "wasm32"))]
    let ownership_plans = build_ownership_plans(&module_vec, &reached, enable_reuse);
    let sources = global_sources(&module_vec, reached)?;
    #[cfg(not(target_arch = "wasm32"))]
    let (c_structs, c_layouts) = c_structs::CStructs::plan(
        allow_native_c_ffi,
        &c_catalog,
        declarations.as_ref(),
        &module_dirs,
    );
    #[cfg(target_arch = "wasm32")]
    let c_layouts = Vec::new();
    let bridge_families = if allow_foreign_bridge {
        foreign_bridge::detect_families(&sources, roots)
    } else {
        foreign_bridge::BridgeFamilies::default()
    };
    let mut lower = Lower {
        declarations,
        #[cfg(not(target_arch = "wasm32"))]
        c_catalog,
        allow_foreign_bridge,
        stdlib_foreign_only,
        #[cfg(not(target_arch = "wasm32"))]
        allow_native_c_ffi,
        #[cfg(not(target_arch = "wasm32"))]
        c_structs,
        enable_reuse,
        aggregates,
        #[cfg(not(target_arch = "wasm32"))]
        ownership_plans,
        current_in_fallback: false,
        higher_rank_locals: HashMap::new(),
        bridge_families,
        module_dirs,
        sources,
        external_globals,
        initializers: HashMap::new(),
        queued_globals: HashSet::new(),
        pending_globals: VecDeque::new(),
        program: Program {
            c_structs: c_layouts,
            ..Program::default()
        },
        next: 0,
        loop_counter: 0,
        iterable_loops: HashMap::new(),
        active_for_loop: None,
        in_for_each_body: HashSet::new(),
        debug_owner: None,
        debug_types: HashMap::new(),
        debug_entry: false,
    };
    for root in roots {
        lower.enqueue_global(root, None);
    }
    while let Some((name, span)) = lower.pending_globals.pop_front() {
        lower.global(&name, span)?;
    }
    if allow_foreign_bridge {
        foreign_bridge::resolve_routes(&mut lower.program, lower.bridge_families);
    }
    memory::validate_program_with_externals(&lower.program, &lower.external_globals)
        .map_err(LowerError::Program)?;
    Ok(lower.program)
}

/// Maps every global of `modules` to its item, rejecting duplicates and the
/// private storage a reached module needs but the VM does not support.
fn global_sources<'a>(
    module_vec: &[&'a Module],
    reached: Vec<bool>,
) -> Result<HashMap<Name, &'a Item>, LowerError> {
    let mut sources = HashMap::new();
    for (&module, needed) in module_vec.iter().zip(reached) {
        if needed {
            let mut missing = None;
            module.each_storage_requirement(|name, span| {
                if !flick_ir::PRIVATE_STORAGE_CAPABILITIES.contains(&name) {
                    missing.get_or_insert_with(|| unsupported(name, span));
                }
            });
            module.each_unsupported_private_storage(|name, span| {
                missing.get_or_insert_with(|| unsupported(name, span));
            });
            if let Some(error) = missing {
                return Err(error);
            }
        }
        for item in &module.items {
            let names = match &item.kind {
                ItemKind::Value { name, .. } => vec![name.as_str()],
                ItemKind::Foreign(value) => vec![value.name.as_str()],
                ItemKind::Destructure { pattern, .. } => {
                    let mut names = Vec::new();
                    pattern.binders(&mut names);
                    names
                }
                ItemKind::Instance { info, .. } => {
                    let name = Name::new(&info.module, &format!("instance {}", info.name));
                    if sources.insert(name.clone(), item).is_some() {
                        return Err(LowerError::DuplicateGlobal(name));
                    }
                    continue;
                }
                ItemKind::Constructor(_) | ItemKind::Service { .. } => continue,
            };
            for name in names {
                let name = Name::new(&module.name, name);
                if sources.insert(name.clone(), item).is_some() {
                    return Err(LowerError::DuplicateGlobal(name));
                }
            }
        }
    }
    Ok(sources)
}

#[expect(
    clippy::struct_excessive_bools,
    reason = "internal lowering mode flags"
)]
struct Lower<'a> {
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
    ownership_plans: BTreeMap<String, ModuleOwnershipPlan>,
    current_in_fallback: bool,
    higher_rank_locals: HashMap<String, FallbackTarget>,
    bridge_families: foreign_bridge::BridgeFamilies,
    module_dirs: BTreeMap<String, String>,
    sources: HashMap<Name, &'a Item>,
    external_globals: BTreeSet<Name>,
    initializers: HashMap<Name, CodeId>,
    queued_globals: HashSet<Name>,
    pending_globals: VecDeque<(Name, Option<Span>)>,
    program: Program,
    next: CodeId,
    loop_counter: usize,
    iterable_loops: HashMap<String, String>,
    active_for_loop: Option<String>,
    in_for_each_body: HashSet<String>,
    /// The global whose body is being lowered, for debugger names.
    debug_owner: Option<Name>,
    /// Checker types of the unique local names of `debug_owner`.
    debug_types: HashMap<String, TypeRef>,
    /// Whether the next lambda is the function `debug_owner` binds.
    debug_entry: bool,
}

use code_builder::{Code, SpannedBlock, SpannedFunction};
use helpers::{abstract_params, dictionary, foreign_intrinsic, kept_for_call, lookup};
include!("source/vm_roots.rs");
include!("source/global_lowering.rs");
include!("source/expression_lowering.rs");
include!("source/saturated_intrinsics.rs");
include!("source/lambda_lowering.rs");
include!("source/record_overlay.rs");
include!("source/owner_lowering.rs");
include!("source/constructor_lowering.rs");
include!("source/branch_lowering.rs");
