//! Auxiliary Perceus lowering entry points (toggleable passes, foreign bridges,
//! and attach-client lowering).

use std::collections::{BTreeMap, BTreeSet};

use crate::iface::Interface;
use crate::ir::Module;
use crate::ir::memory::{self, Name, Program, TargetMemoryProfile, TypedMemoryProgram};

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
    let (program, _) = lower_in_with_typed(
        modules,
        roots,
        declarations,
        flags,
        module_dirs,
        external_globals,
        aggregates,
        false,
    )?;
    Ok(program)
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
    let (program, collector) = lower_in_with_typed(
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
    let mut typed = TypedMemoryProgram::new(program, target_profile);
    if let Some(collector) = collector {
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
