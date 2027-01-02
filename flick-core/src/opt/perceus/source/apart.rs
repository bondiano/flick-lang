//! Definitions lowered each as a program of its own, which is the same
//! whatever else the image has. So a build can keep those of the modules that
//! did not change.
//!
//! A definition sees the library, its own module and, of the other modules of
//! the project, only what its [`Definition::reads`] then name. Foreign code of
//! the project and functions marked `@no_alloc` are not lowered here.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ptr;
use std::sync::OnceLock;

use flick_backend_support::specialize::apart::{Modules, Work};
use flick_ir::{Item, ItemKind, LangItem};
use serde::{Deserialize, Serialize};

use super::c_abi::CTypeCatalog;
use super::c_structs::CStructs;
use super::definitions::follow;
use super::{
    AggregatePolicy, Context, Lower, LowerError, OwnershipPlans, direct, foreign_bridge,
    global_sources, helpers, list_fuse, scalar_context, storage_supported, transient_sessions,
    vm_specialize_config,
};
use crate::iface::Interface;
use crate::ir::Module;
use crate::ir::memory::{self, Name, Operation, Program, each_operation_mut};
use crate::project::ModuleIr;
use copies::{Copies, Own};
use plans::{Exported, Summarized};

mod copies;
mod plans;

/// The modules of a project.
pub trait Project: Sync {
    fn has(&self, module: &str) -> bool;

    fn code(&self, module: &str) -> Option<&ModuleIr>;
}

/// What definitions are lowered from.
pub struct Sources<'a> {
    /// The modules of the library that the program reaches.
    pub library: &'a [&'a Module],
    /// The modules of the project whose definitions may be asked for.
    pub own: &'a [&'a Module],
    pub declarations: &'a [&'a Interface],
    pub lang: &'a [LangItem],
    pub project: &'a dyn Project,
    /// What specializes the definitions, when the build does: both the
    /// library and the project, by the names of the modules.
    pub specialized: Option<&'a Modules<'a>>,
}

/// What a definition looked at in another module of the project.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Read {
    pub module: String,
    pub name: String,
    pub of: Part,
}

/// The part of a definition that another one looked at.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Part {
    /// What its exports tell of who owns its arguments.
    Ownership,
    /// Its type and all else that its callers are specialized by.
    Head,
    Code,
}

/// A definition as a program that counts its codes, loops and files from zero.
pub struct Definition {
    /// What it defines: the names of a pattern come together.
    pub names: Vec<Name>,
    /// The globals it uses that it does not define, each with the work that
    /// gives it when it is a copy of a function.
    pub asks: Vec<(Name, Option<Work>)>,
    /// The modules of the constructors it applies.
    pub constructs: BTreeSet<String>,
    pub reads: BTreeSet<Read>,
    pub program: Program,
}

/// Whether a program with `copies` of functions has too many of them, and
/// passes the instances at run time instead.
pub fn too_many_copies(copies: usize) -> bool {
    copies > vm_specialize_config().max_instances
}

/// Lowers `first` and all that they ask for, except what `skip` tells of. A
/// name that is a copy of a function comes with the work that gives it.
///
/// # Errors
///
/// Returns why one of them cannot be lowered, or not on its own.
pub fn lower_apart(
    sources: &Sources<'_>,
    first: Vec<(Name, Option<Work>)>,
    skip: &(dyn Fn(&Name) -> bool + Sync),
) -> Result<Vec<Definition>, LowerError> {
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
        aggregates: AggregatePolicy {
            specialize_record_reads: sources.specialized.is_some(),
            ..AggregatePolicy::default()
        },
        ownership_plans: OwnershipPlans::default(),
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
            summarized: OnceLock::new(),
        };
        (module.name.as_str(), place)
    });
    let lowering = Lowering {
        cx: &context,
        places: places.collect(),
        exported: Exported::new(sources.project, sources.library),
        copies: sources.specialized.map(Copies::new),
    };
    let first = first.into_iter().map(|(name, work)| {
        let name = canonical(&context, &name);
        lowering.expect(&name, work);
        name
    });
    let lowered = follow(first.collect(), |name| {
        let definition = lowering.one(name);
        let asks = definition.as_ref().map_or_default(|definition| {
            let asks = definition.asks.iter().filter(|(name, _)| !skip(name));
            let asks = asks.map(|(name, work)| {
                lowering.expect(name, work.clone());
                canonical(&context, name)
            });
            asks.collect()
        });
        (definition, asks)
    });
    let definitions = lowered.into_iter().map(|(_, definition)| definition);
    let mut definitions = definitions.collect::<Result<Vec<_>, _>>()?;
    definitions.sort_unstable_by(|a, b| a.names.cmp(&b.names));
    Ok(definitions)
}

struct Place<'a> {
    module: &'a Module,
    /// Whether the VM has the storage that any of its items needs.
    all_supported: OnceLock<bool>,
    summarized: OnceLock<Summarized<'a>>,
}

struct Lowering<'a, 'm> {
    cx: &'a Context<'a>,
    /// The modules whose definitions may be asked for.
    places: HashMap<&'a str, Place<'a>>,
    exported: Exported<'a>,
    copies: Option<Copies<'m>>,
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

impl Lowering<'_, '_> {
    /// Notes the work that gives `name`, for when its turn comes.
    fn expect(&self, name: &Name, work: Option<Work>) {
        if let (Some(copies), Some(work)) = (&self.copies, work) {
            copies.expect(name, work);
        }
    }

    fn one(&self, name: &Name) -> Result<Definition, LowerError> {
        let cx = self.cx;
        let Own {
            item,
            source,
            copies,
            mut reads,
        } = match &self.copies {
            Some(copies) => copies.own(name)?,
            None => Own::of_source(name),
        };
        if let Some(span) = cx.demands.get(&source) {
            let why = "only the Engine of the VM checks what a function allocates";
            return Err(LowerError::NoAlloc { why, span: *span });
        }
        let place = self.places.get(name.module.as_str());
        if let (Some(&item), Some(place)) = (cx.sources.get(&source), place) {
            place.supports(item)?;
        }
        let names = defined_with(cx, name);
        let mut lower = Lower::new(cx);
        if let Some(place) = place
            && let Some(item) = item.as_ref().or_else(|| cx.sources.get(name).copied())
        {
            lower.plan = Some(place.plan(&source, item, &self.exported, &mut reads));
        }
        match &item {
            Some(item) => lower.define(name, item)?,
            None => names.iter().try_for_each(|name| lower.global(name, None))?,
        }
        let asks = lower.pending_globals.into_iter().map(|(name, _)| name);
        let asks: BTreeSet<Name> = asks.filter(|name| !names.contains(name)).collect();
        let mut program = lower.program;
        memory::validate_program_with_externals(&program, &asks).map_err(LowerError::Program)?;
        program.debug = memory::DebugInfo::default();
        program.number_files();
        reads.retain(|read| read.module != name.module && self.exported.has(&read.module));
        let constructs = constructs(&mut program);
        let asks = asks.into_iter().map(|name| {
            let work = copies.get(&name).cloned();
            (name, work)
        });
        Ok(Definition {
            names,
            asks: asks.collect(),
            constructs,
            reads,
            program,
        })
    }
}

impl Place<'_> {
    /// Whether the VM has the storage that `item` of the module needs.
    fn supports(&self, item: &Item) -> Result<(), LowerError> {
        let all = || storage_supported(self.module, &[], true).is_ok();
        if *self.all_supported.get_or_init(all) {
            return Ok(());
        }
        let items = self.module.items.iter();
        let this: Vec<bool> = items.map(|other| ptr::eq(other, item)).collect();
        storage_supported(self.module, &this, true)
    }
}

/// The modules of the constructors that `program` applies.
fn constructs(program: &mut Program) -> BTreeSet<String> {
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
    constructs
}

/// The constructors with fields that are the only one of their type in
/// `module`, as [`Program::sole_tags`] names them.
pub fn sole_tags(module: &Module) -> Vec<String> {
    helpers::sole_tags(&[module], &[vec![true]])
}
