//! Auxiliary Perceus lowering entry points (toggleable passes, foreign bridges,
//! and attach-client lowering).

#[cfg(not(target_arch = "wasm32"))]
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

#[cfg(not(target_arch = "wasm32"))]
use flick_backend_support::layout::PrimitiveTable;
#[cfg(not(target_arch = "wasm32"))]
use flick_backend_support::opt::FusionReport;
#[cfg(not(target_arch = "wasm32"))]
use flick_backend_support::specialize::{
    SpecializeConfig, SpecializeError, SpecializedProgram, specialize_modules,
};

use crate::iface::Interface;
use crate::ir::Module;
#[cfg(not(target_arch = "wasm32"))]
use crate::ir::lang_items;
use crate::ir::memory::{self, Name, Program, TargetMemoryProfile, TypedMemoryProgram};
#[cfg(not(target_arch = "wasm32"))]
use crate::parallel::drop_apart;

#[cfg(not(target_arch = "wasm32"))]
use super::lower_roots_with_aggregates;
#[cfg(not(target_arch = "wasm32"))]
use super::specialize_bridge;
use super::{AggregatePolicy, LowerError, LowerFlags, lower_in_with_typed, scalar_context};

pub(super) fn lower_in<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    roots: &[&Name],
    declarations: Option<scalar_context::ScalarContext<'a>>,
    flags: LowerFlags,
    module_dirs: BTreeMap<String, String>,
    external_globals: BTreeSet<Name>,
    aggregates: AggregatePolicy,
) -> Result<Program, LowerError> {
    Ok(lower_in_with_typed(
        modules,
        roots,
        declarations,
        flags,
        module_dirs,
        external_globals,
        aggregates,
        false,
    )?
    .program)
}

/// [`super::lower_roots_with_declarations`] returning both the lowered
/// [`Program`] and the structured pipeline [`FusionReport`](flick_backend_support::opt::FusionReport)
/// recording every selected loop and declined candidate (`#2561`).
#[cfg(not(target_arch = "wasm32"))]
pub fn lower_roots_with_declarations_and_fusion_report<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    declarations: impl IntoIterator<Item = &'a Interface>,
    roots: &[&Name],
) -> Result<(Program, FusionReport), LowerError> {
    let declarations =
        scalar_context::ScalarContext::new(declarations).map_err(LowerError::Declarations)?;
    let out = lower_in_with_typed(
        modules,
        roots,
        Some(declarations),
        LowerFlags {
            collect_fusion_report: true,
            ..LowerFlags::default()
        },
        BTreeMap::new(),
        BTreeSet::new(),
        AggregatePolicy::default(),
        false,
    )?;
    Ok((out.program, out.fusion_report))
}

/// [`super::lower_roots_with_declarations`] with FBIP reuse disabled (pure
/// `dup`/`drop` baseline for measuring allocations and comparing reused vs
/// non-reused execution).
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
        LowerFlags {
            enable_reuse: false,
            ..LowerFlags::default()
        },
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
    let modules: Vec<&Module> = modules.iter().collect();
    let materialized: Vec<Module> =
        (specialize_bridge::materialize_specialized_modules(&modules, specialized).into_iter())
            .map(Cow::into_owned)
            .collect();
    let policy = AggregatePolicy::from_specialized(&materialized, specialized);
    let decls: Vec<&Interface> = declarations.into_iter().collect();
    lower_roots_with_aggregates(&materialized, decls, roots, policy)
}

/// How the code of an image is specialized.
#[cfg(not(target_arch = "wasm32"))]
pub(super) fn vm_specialize_config() -> SpecializeConfig {
    SpecializeConfig {
        compute_layouts: false,
        uniform_cells: true,
        ..SpecializeConfig::default()
    }
}

/// The `modules` with a copy of each generic function for every set of instances
/// that code reached from `roots` calls it with.
///
/// # Errors
///
/// Returns why the program has no such copies, as when they would be too many.
#[cfg(not(target_arch = "wasm32"))]
pub fn specialize_for_vm<'a>(
    modules: &[&'a Module],
    roots: &[&Name],
) -> Result<Vec<Cow<'a, Module>>, SpecializeError> {
    let keys: Vec<_> = (roots.iter())
        .map(|root| (root.module.clone(), root.name.clone()))
        .collect();
    let (config, table) = (vm_specialize_config(), PrimitiveTable::target_64());
    let specialized = specialize_modules(modules, &lang_items(), &keys, &table, &config)?;
    let copied = specialize_bridge::materialize_specialized_modules(modules, &specialized);
    drop_apart(specialized);
    Ok(copied)
}

/// [`super::lower_roots_with_declarations`] with single-use `List` pipeline
/// fusion disabled, for before/after equivalence tests and performance
/// measurements.
pub fn lower_roots_with_declarations_without_list_fuse<'a>(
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
        LowerFlags {
            enable_list_fuse: false,
            ..LowerFlags::default()
        },
        BTreeMap::new(),
        BTreeSet::new(),
        AggregatePolicy::default(),
    )
}

/// [`super::lower_roots_with_declarations`] with transient collection session
/// materialization disabled, for before/after equivalence tests and allocation
/// measurements (`#2563`).
pub fn lower_roots_with_declarations_without_transients<'a>(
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
        LowerFlags {
            enable_transients: false,
            ..LowerFlags::default()
        },
        BTreeMap::new(),
        BTreeSet::new(),
        AggregatePolicy::default(),
    )
}

/// Explicitly opts into lowering unadapted `foreign` declarations to
/// [`Operation::ForeignCall`](crate::ir::memory::Operation::ForeignCall) for
/// callers that supply a counted host bridge. `module_dirs` maps module names
/// to their source directory for resolving relative `./*.mjs` foreign modules.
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
        LowerFlags {
            allow_foreign_bridge: true,
            ..LowerFlags::default()
        },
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
        LowerFlags {
            allow_foreign_bridge: true,
            stdlib_foreign_only: true,
            allow_native_c_ffi: cfg!(not(target_arch = "wasm32")),
            confirms_no_alloc: true,
            ..LowerFlags::default()
        },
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
        LowerFlags {
            allow_foreign_bridge: allow_stdlib_bridge,
            stdlib_foreign_only: allow_stdlib_bridge,
            allow_native_c_ffi: cfg!(not(target_arch = "wasm32")),
            enable_list_fuse: false,
            confirms_no_alloc: true,
            ..LowerFlags::default()
        },
        BTreeMap::new(),
        external_globals,
        AggregatePolicy::default(),
    )
}

/// Lowers `roots` into a validated [`TypedMemoryProgram`] (`#2526`) carrying
/// checked function signatures, stable code identities, local type/rep facts,
/// and target-profile-scoped ownership evidence.
pub fn lower_roots_typed<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    declarations: impl IntoIterator<Item = &'a Interface>,
    roots: &[&Name],
    module_dirs: BTreeMap<String, String>,
    aggregates: AggregatePolicy,
    target_profile: TargetMemoryProfile,
) -> Result<TypedMemoryProgram, LowerError> {
    let declarations =
        scalar_context::ScalarContext::new(declarations).map_err(LowerError::Declarations)?;
    let out = lower_in_with_typed(
        modules,
        roots,
        Some(declarations),
        LowerFlags {
            allow_native_c_ffi: false,
            confirms_no_alloc: true,
            ..LowerFlags::default()
        },
        module_dirs,
        BTreeSet::new(),
        aggregates,
        true,
    )?;
    let mut typed = TypedMemoryProgram::new(out.program, target_profile);
    if let Some(collector) = out.typed {
        typed.global_types = collector.global_types;
        typed.signatures = collector.signatures;
        typed.code_identities = collector.code_identities;
        typed.local_facts = collector.local_facts;
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        typed.ownership_evidence = typed.program.op_ownership.clone();
    }
    memory::validate_typed_memory_program(&typed).map_err(LowerError::TypedProgram)?;
    Ok(typed)
}
