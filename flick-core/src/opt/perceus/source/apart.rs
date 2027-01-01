//! Definitions lowered each as a program of its own, which is the same
//! whatever else the image has. So a build can keep those of the modules that
//! did not change.
//!
//! A definition sees the library, its own module and, of the other modules of
//! the project, only the facts that [`Lowered::reads`] then names. Foreign
//! code of the project and functions marked `@no_alloc` are not lowered here.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ptr;
use std::sync::{Mutex, OnceLock, PoisonError};

use flick_ir::{Exports, ItemKind, LangItem};

use super::c_abi::CTypeCatalog;
use super::c_structs::CStructs;
use super::definitions::follow;
use super::{
    AggregatePolicy, Context, Lower, LowerError, OwnershipPlans, direct, foreign_bridge,
    global_sources, helpers, list_fuse, scalar_context, storage_supported, transient_sessions,
};
use crate::iface::Interface;
use crate::ir::Module;
use crate::ir::memory::{self, Name, Operation, Program, each_operation_mut};

/// What definitions are lowered from.
pub struct Sources<'a> {
    /// The modules of the library that the program reaches.
    pub library: &'a [&'a Module],
    /// The modules of the project whose definitions may be asked for.
    pub own: &'a [&'a Module],
    pub declarations: &'a [&'a Interface],
    pub lang: &'a [LangItem],
    pub others: &'a Others<'a>,
}

/// What a definition may know of the other modules of its project.
pub struct Others<'a> {
    exports: HashMap<&'a str, &'a Exports>,
    /// Which module asked for the facts of which item, by module and name.
    reads: Mutex<BTreeSet<(String, String, String)>>,
}

impl<'a> Others<'a> {
    /// `exports` has those of every module of the project.
    pub fn new(exports: HashMap<&'a str, &'a Exports>) -> Self {
        Self {
            exports,
            reads: Mutex::default(),
        }
    }

    /// The exports of `module` for a look at `item`, if it is of the project.
    pub(super) fn read(&self, reader: &str, module: &str, item: &str) -> Option<&'a Exports> {
        let exports = self.exports.get(module)?;
        let read = (reader.to_owned(), module.to_owned(), item.to_owned());
        let mut reads = self.reads.lock().unwrap_or_else(PoisonError::into_inner);
        reads.insert(read);
        Some(exports)
    }
}

/// A definition as a program that counts its codes, loops and files from zero.
pub struct Definition {
    /// What it defines: the names of a pattern come together.
    pub names: Vec<Name>,
    /// The globals it uses that it does not define.
    pub asks: Vec<Name>,
    /// The modules of the constructors it applies.
    pub constructs: BTreeSet<String>,
    pub program: Program,
}

pub struct Lowered {
    pub definitions: Vec<Definition>,
    /// The items of other modules of the project whose ownership facts each
    /// module asked for.
    pub reads: BTreeMap<String, Vec<(String, String)>>,
}

/// Lowers `first` and all that they ask for, except what `skip` tells of.
///
/// # Errors
///
/// Returns why one of them cannot be lowered, or not on its own.
pub fn lower_apart(
    sources: &Sources<'_>,
    first: Vec<Name>,
    skip: &(dyn Fn(&Name) -> bool + Sync),
) -> Result<Lowered, LowerError> {
    let all: Vec<&Module> = [sources.library, sources.own].concat();
    let none: Vec<Vec<bool>> = all.iter().map(|m| vec![false; m.items.len()]).collect();
    let (of_library, of_own) = none.split_at(sources.library.len());
    let mut globals = global_sources(sources.own, of_own, true)?;
    globals.retain(|_, item| !matches!(item.kind, ItemKind::Foreign(_)));
    globals.extend(global_sources(sources.library, of_library, true)?);
    let none_external = BTreeSet::new();
    let declarations = sources.declarations.iter().copied();
    let declarations =
        scalar_context::ScalarContext::new(declarations).map_err(LowerError::Declarations)?;
    let context = Context {
        declarations: Some(declarations),
        c_catalog: CTypeCatalog::from_modules(&[]),
        allow_foreign_bridge: false,
        stdlib_foreign_only: false,
        allow_native_c_ffi: false,
        c_structs: CStructs::default(),
        enable_reuse: true,
        aggregates: AggregatePolicy::default(),
        ownership_plans: OwnershipPlans::new(&all, Some(sources.others)),
        fusable: Some(list_fuse::trusted(sources.lang, &all, &none_external)),
        collect_fusion_report: false,
        collections: Some(transient_sessions::trusted(
            sources.lang,
            &all,
            &none_external,
        )),
        demands: direct::demands(&all),
        bridge_families: foreign_bridge::BridgeFamilies::default(),
        module_dirs: BTreeMap::new(),
        sources: globals,
        external_globals: BTreeSet::new(),
        collect_typed: false,
        modules: sources.library,
    };
    let places = all.iter().map(|&module| {
        let place = Place {
            module,
            all_supported: OnceLock::new(),
        };
        (module.name.as_str(), place)
    });
    let places: HashMap<&str, Place<'_>> = places.collect();
    let first = first.iter().map(|name| canonical(&context, name));
    let lowered = follow(first.collect(), |name| {
        let definition = one(&context, &places, name);
        let asks = definition.as_ref().map_or_default(|definition| {
            let asks = definition.asks.iter().filter(|name| !skip(name));
            asks.map(|name| canonical(&context, name)).collect()
        });
        (definition, asks)
    });
    let definitions = lowered.into_iter().map(|(_, definition)| definition);
    let mut definitions = definitions.collect::<Result<Vec<_>, _>>()?;
    definitions.sort_unstable_by(|a, b| a.names.cmp(&b.names));
    let mut reads = BTreeMap::<_, Vec<_>>::new();
    let asked = sources.others.reads.lock();
    for (reader, module, item) in asked.unwrap_or_else(PoisonError::into_inner).iter() {
        let of_reader = reads.entry(reader.clone()).or_default();
        of_reader.push((module.clone(), item.clone()));
    }
    Ok(Lowered { definitions, reads })
}

struct Place<'a> {
    module: &'a Module,
    /// Whether the VM has the storage that any of its items needs.
    all_supported: OnceLock<bool>,
}

/// The name that stands for the definition of `name`.
fn canonical(cx: &Context<'_>, name: &Name) -> Name {
    defined_with(cx, name).swap_remove(0)
}

/// The names that the definition of `name` gives.
fn defined_with(cx: &Context<'_>, name: &Name) -> Vec<Name> {
    let mut names = Vec::new();
    if let Some(item) = cx.sources.get(name)
        && let ItemKind::Destructure { pattern, .. } = &item.kind
    {
        pattern.binders(&mut names);
    }
    if names.is_empty() {
        return vec![name.clone()];
    }
    (names.into_iter())
        .map(|binder| Name::new(&name.module, binder))
        .collect()
}

fn one(
    cx: &Context<'_>,
    places: &HashMap<&str, Place<'_>>,
    name: &Name,
) -> Result<Definition, LowerError> {
    if let Some(span) = cx.demands.get(name) {
        let why = "only the Engine of the VM checks what a function allocates";
        return Err(LowerError::NoAlloc { why, span: *span });
    }
    if let (Some(item), Some(place)) = (cx.sources.get(name), places.get(name.module.as_str()))
        && !(place.all_supported).get_or_init(|| storage_supported(place.module, &[], true).is_ok())
    {
        let items = place.module.items.iter();
        let this: Vec<bool> = items.map(|other| ptr::eq(other, *item)).collect();
        storage_supported(place.module, &this, true)?;
    }
    let names = defined_with(cx, name);
    let mut lower = Lower::new(cx);
    names.iter().try_for_each(|name| lower.global(name, None))?;
    let asks = lower.pending_globals.into_iter().map(|(name, _)| name);
    let asks: BTreeSet<Name> = asks.filter(|name| !names.contains(name)).collect();
    let mut program = lower.program;
    memory::validate_program_with_externals(&program, &asks).map_err(LowerError::Program)?;
    program.debug = memory::DebugInfo::default();
    program.number_files();
    let mut constructs = BTreeSet::new();
    for function in program.functions.values_mut() {
        each_operation_mut(function, |operation| {
            if let Operation::Construct { tag, .. }
            | Operation::ConstructWithDicts { tag, .. }
            | Operation::Reuse { tag, .. }
            | Operation::ReuseWithDicts { tag, .. } = operation
                && let Some((ty, _)) = tag.rsplit_once('.')
                && let Some((module, _)) = ty.rsplit_once('.')
                && !constructs.contains(module)
            {
                constructs.insert(module.to_owned());
            }
        });
    }
    Ok(Definition {
        names,
        asks: asks.into_iter().collect(),
        constructs,
        program,
    })
}

/// The constructors with fields that are the only one of their type in
/// `module`, as [`Program::sole_tags`] names them.
pub fn sole_tags(module: &Module) -> Vec<String> {
    helpers::sole_tags(&[module], &[vec![true]])
}
