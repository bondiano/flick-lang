//! What the specializer looks up of a program: its definitions, instances,
//! constructors and type declarations. It either has those of every module, or
//! takes each module when something looks into it and notes what was asked.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{
    Constructor, ConstructorDecl, Dict, Expr, ExprKind, Foreign, InlineHint, InstanceInfo, Item,
    ItemKind, Module, Program, Span, TypeDecl, TypeRef,
};
use serde::Serialize;

use super::classify::{Classification, reason_of_type};
use super::lower::forwarded;
use super::outside::Definitions;
use super::type_util::{is_method_fn, mentions_any_free_var, subst_dict};
use super::types::{CanonicalDict, DefKey, FallbackReason};
use crate::dict_norm::{
    InstanceLookup, InstanceSummary, NormLimits, is_instance_construction_pure, summary_of,
};
use crate::fast_hash::{FastMap, FastSet};
use crate::reach;

/// Indexed reference to one top-level item in a [`Program`].
#[derive(Debug, Clone, Copy)]
pub(crate) enum ItemEntry<'p> {
    Value {
        type_params: &'p [String],
        dicts: &'p [String],
        ty: Option<&'p TypeRef>,
        inline: Option<InlineHint>,
        optimize: Option<flick_ir::OptimizeMode>,
        body: &'p Expr,
        span: Span,
    },
    Foreign {
        foreign: &'p Foreign,
    },
    Instance {
        info: &'p InstanceInfo,
        methods: &'p [(String, Expr)],
        span: Span,
    },
    Constructor {
        ctor: &'p Constructor,
    },
    Destructure,
    Service,
}

/// The definitions and declarations of some modules by their names.
#[derive(Default)]
pub(crate) struct Tables<'p> {
    pub items: BTreeMap<DefKey, ItemEntry<'p>>,
    pub type_decls: BTreeMap<DefKey, &'p TypeDecl>,
    ownership_summaries: BTreeMap<DefKey, &'p flick_ir::OwnershipSummary>,
    instance_summaries: FastMap<DefKey, InstanceSummary>,
}

impl<'p> Tables<'p> {
    /// Those of `modules`, whose items `keep` picks by the places of both.
    fn new(modules: &[&'p Module], keep: &dyn Fn(usize, usize) -> bool) -> Self {
        let mut tables = Self::default();
        for (m_idx, &module) in modules.iter().enumerate() {
            for exported in &module.exports.values {
                if let Some(summary) = &exported.ownership {
                    let key = (module.name.clone(), exported.name.clone());
                    tables.ownership_summaries.insert(key, summary);
                }
            }
            for decl in &module.types {
                let key = (module.name.clone(), decl.name.clone());
                tables.type_decls.insert(key, decl);
            }
            for (i_idx, item) in module.items.iter().enumerate() {
                let names_type = matches!(
                    item.kind,
                    ItemKind::Constructor(_) | ItemKind::Service { .. }
                );
                if !names_type && !keep(m_idx, i_idx) {
                    continue;
                }
                if let ItemKind::Instance { info, .. } = &item.kind
                    && let Some(summary) = summary_of(item)
                {
                    let key = (module.name.clone(), info.name.clone());
                    tables.instance_summaries.insert(key, summary);
                }
                index_item(&module.name, item, &mut tables.items);
            }
        }
        tables
    }

    /// Those of all of `module`.
    pub(crate) fn of(module: &'p Module) -> Self {
        Self::new(&[module], &|_, _| true)
    }
}

/// A module of a program whose modules are looked into one by one.
pub struct ModuleIndex<'p> {
    tables: Tables<'p>,
    classification: Classification,
}

impl<'p> ModuleIndex<'p> {
    pub fn new(module: &'p Module) -> Self {
        let tables = Tables::of(module);
        let classification = Classification::of(&tables);
        Self {
            tables,
            classification,
        }
    }

    /// The names of its definitions and types.
    pub fn names(&self) -> BTreeSet<&str> {
        let items = self.tables.items.keys().map(|(_, name)| name.as_str());
        let types = self.tables.type_decls.keys().map(|(_, name)| name.as_str());
        items.chain(types).collect()
    }

    /// What another module may ask about `name` without its code.
    pub fn head(&self, module: &str, name: &str) -> Head<'p> {
        let key = (module.to_owned(), name.to_owned());
        let item = self.tables.items.get(&key).map(|item| match *item {
            ItemEntry::Value {
                type_params,
                dicts,
                ty,
                body,
                ..
            } => ItemHead::Value {
                type_params,
                dicts,
                ty: ty.or(body.ty.as_ref()),
            },
            ItemEntry::Foreign { foreign } => ItemHead::Foreign(foreign),
            ItemEntry::Instance { info, methods, .. } => ItemHead::Instance {
                info,
                is_pure: is_instance_construction_pure(info, methods),
                methods: methods.iter().map(MethodHead::of).collect(),
            },
            ItemEntry::Constructor { ctor } => ItemHead::Constructor(ctor),
            ItemEntry::Destructure => ItemHead::Destructure,
            ItemEntry::Service => ItemHead::Service,
        });
        let fallback = self.classification.fallback_reason(&key);
        Head {
            item,
            ty: self.tables.type_decls.get(&key).copied(),
            fallback: fallback.map(|reason| reason.to_string()),
        }
    }
}

/// What a module tells others about a name besides its code.
#[derive(Serialize)]
pub struct Head<'p> {
    item: Option<ItemHead<'p>>,
    ty: Option<&'p TypeDecl>,
    fallback: Option<String>,
}

#[derive(Serialize)]
enum ItemHead<'p> {
    Value {
        type_params: &'p [String],
        dicts: &'p [String],
        ty: Option<&'p TypeRef>,
    },
    Foreign(&'p Foreign),
    Instance {
        info: &'p InstanceInfo,
        is_pure: bool,
        methods: Vec<MethodHead<'p>>,
    },
    Constructor(&'p Constructor),
    Destructure,
    Service,
}

#[derive(Serialize)]
struct MethodHead<'p> {
    name: &'p str,
    /// The dictionaries it takes itself.
    dicts: Option<&'p [String]>,
    ty: Option<&'p TypeRef>,
    is_function: bool,
    /// The global it only passes its parameters on to.
    forwards_to: Option<DefKey>,
}

impl<'p> MethodHead<'p> {
    fn of((name, body): &'p (String, Expr)) -> Self {
        let (dicts, ty) = match &body.kind {
            ExprKind::Abstract(names, inner) => {
                let ty = inner.ty.as_ref().or(body.ty.as_ref());
                (Some(names.as_slice()), ty)
            }
            _ => (None, body.ty.as_ref()),
        };
        Self {
            name,
            dicts,
            ty,
            is_function: is_method_fn(body),
            forwards_to: forwarded(body).map(|(_, global)| global),
        }
    }
}

/// What gives the modules of a program by their names.
pub type Modules<'p> = dyn Fn(&str) -> Option<&'p ModuleIndex<'p>> + Sync + 'p;

/// What was asked about a name of a module.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Asked {
    pub module: String,
    pub name: String,
    /// Whether the code was asked for, and not only what
    /// [`ModuleIndex::head`] tells.
    pub code: bool,
}

enum Source<'p> {
    Whole(Tables<'p>, Classification),
    /// One module, and what tells of the others.
    Beside(Tables<'p>, Classification, &'p dyn Definitions),
    ByModule {
        modules: &'p Modules<'p>,
        asked: RefCell<BTreeSet<Asked>>,
    },
}

/// Deterministic lookup index over all definitions, instances, constructors,
/// and type declarations of a program.
pub(crate) struct ProgramIndex<'p> {
    source: Source<'p>,
}

impl<'p> ProgramIndex<'p> {
    pub(crate) fn build(program: &'p Program, roots: &[DefKey]) -> ProgramIndex<'p> {
        let refs: Vec<&'p Module> = program.modules.iter().collect();
        Self::build_refs(&refs, roots)
    }

    pub(crate) fn build_refs(modules: &[&'p Module], roots: &[DefKey]) -> ProgramIndex<'p> {
        let reachable = reachable_item_slots(modules, roots);
        let tables = Tables::new(modules, &|module, item| reachable.contains(&(module, item)));
        let classification = Classification::of(&tables);
        Self {
            source: Source::Whole(tables, classification),
        }
    }

    /// The index of `module` with the definitions of others in `outside`.
    pub(crate) fn beside(
        module: &'p Module,
        roots: &[DefKey],
        outside: &'p dyn Definitions,
    ) -> ProgramIndex<'p> {
        let source = match Self::build_refs(&[module], roots).source {
            Source::Whole(tables, classification) => {
                Source::Beside(tables, classification, outside)
            }
            other => other,
        };
        Self { source }
    }

    pub(crate) fn by_module(modules: &'p Modules<'p>) -> ProgramIndex<'p> {
        let asked = RefCell::default();
        Self {
            source: Source::ByModule { modules, asked },
        }
    }

    /// What was asked so far, when the modules are looked into one by one.
    pub(crate) fn into_asked(self) -> BTreeSet<Asked> {
        match self.source {
            Source::Whole(..) | Source::Beside(..) => BTreeSet::new(),
            Source::ByModule { asked, .. } => asked.into_inner(),
        }
    }

    /// The tables that have `name` of `module`, if they are at hand.
    fn tables(&self, module: &str, name: &str, code: bool) -> Option<&Tables<'p>> {
        match &self.source {
            Source::Whole(tables, _) | Source::Beside(tables, ..) => Some(tables),
            Source::ByModule { modules, asked } => {
                let (module, name) = (module.to_owned(), name.to_owned());
                let index = modules(&module);
                let new = Asked { module, name, code };
                asked.borrow_mut().insert(new);
                Some(&index?.tables)
            }
        }
    }

    /// The definition of `key`. Of the code of one in another module only
    /// what [`ModuleIndex::head`] tells may be looked at.
    pub(crate) fn item(&self, key: &DefKey) -> Option<ItemEntry<'p>> {
        self.find(key, false)
    }

    /// The definition of `key` with its code.
    pub(crate) fn item_with_code(&self, key: &DefKey) -> Option<ItemEntry<'p>> {
        self.find(key, true)
    }

    fn find(&self, key: &DefKey, code: bool) -> Option<ItemEntry<'p>> {
        let tables = self.tables(&key.0, &key.1, code)?;
        (tables.items.get(key).copied())
            .or_else(|| Some(entry(self.outside()?.item(&key.0, &key.1)?)))
    }

    /// What tells of the other modules, when this has one of them.
    pub(crate) fn outside(&self) -> Option<&'p dyn Definitions> {
        match &self.source {
            Source::Beside(_, _, outside) => Some(*outside),
            Source::Whole(..) | Source::ByModule { .. } => None,
        }
    }

    /// Whether `key` belongs to another module than the one this has.
    pub(crate) fn is_outside(&self, key: &DefKey) -> bool {
        matches!(&self.source, Source::Beside(tables, ..) if !tables.items.contains_key(key))
    }

    /// The definitions of a program whose modules are all at hand.
    pub(crate) fn items(&self) -> impl Iterator<Item = (&DefKey, &ItemEntry<'p>)> {
        let items = match &self.source {
            Source::Whole(tables, _) | Source::Beside(tables, ..) => Some(&tables.items),
            Source::ByModule { .. } => None,
        };
        items.into_iter().flatten()
    }

    pub(crate) fn type_decl(&self, module: &str, name: &str) -> Option<&'p TypeDecl> {
        let tables = self.tables(module, name, false)?;
        let key = (module.to_owned(), name.to_owned());
        (tables.type_decls.get(&key).copied()).or_else(|| self.outside()?.type_decl(module, name))
    }

    /// The ownership of `key` in a program whose modules are all at hand.
    pub(crate) fn ownership(&self, key: &DefKey) -> Option<&'p flick_ir::OwnershipSummary> {
        match &self.source {
            Source::Whole(tables, _) | Source::Beside(tables, ..) => {
                tables.ownership_summaries.get(key).copied()
            }
            Source::ByModule { .. } => None,
        }
    }

    /// Why `key` is compiled once over uniform cells, if it is.
    pub(crate) fn fallback_reason(&self, key: &DefKey) -> Option<FallbackReason> {
        match &self.source {
            Source::Beside(_, _, outside) if self.is_outside(key) => {
                let grows = || outside.grows(&key.0, &key.1);
                reason_of_type(self.item(key)?)
                    .or_else(|| grows().then_some(FallbackReason::PolymorphicRecursion))
            }
            Source::Whole(_, classification) | Source::Beside(_, classification, _) => {
                classification.fallback_reason(key)
            }
            Source::ByModule { modules, .. } => {
                self.tables(&key.0, &key.1, false)?;
                modules(&key.0)?.classification.fallback_reason(key)
            }
        }
    }

    /// Returns which field indices of `ctor` must be stored as boxed cells.
    pub(crate) fn ctor_boxed_fields(&self, ctor: &Constructor, boxed: bool) -> Vec<usize> {
        if let Some((_, decl)) = self.ctor_decl(ctor)
            && !decl.existentials.is_empty()
        {
            let ex: BTreeSet<&str> = decl.existentials.iter().map(String::as_str).collect();
            return decl
                .fields
                .iter()
                .enumerate()
                .filter_map(|(i, f)| (boxed || mentions_any_free_var(f, &ex)).then_some(i))
                .collect();
        }
        if boxed {
            (0..ctor.arity).collect()
        } else {
            Vec::new()
        }
    }

    /// Looks up the declaration of constructor `c`.
    pub(crate) fn ctor_decl(&self, c: &Constructor) -> Option<(&'p TypeDecl, &'p ConstructorDecl)> {
        let decl = self.type_decl(&c.module, &c.ty)?;
        let mut constructors = decl.constructors.iter();
        let ctor = constructors.rfind(|ctor| ctor.name == c.name)?;
        Some((decl, ctor))
    }

    /// Whether constructor `c` holds GADT dictionaries or existential type
    /// parameters.
    pub(crate) fn is_gadt_dict_or_existential(&self, c: &Constructor) -> bool {
        if c.dicts > 0 {
            return true;
        }
        self.ctor_decl(c)
            .is_some_and(|(_, decl)| !decl.constraints.is_empty() || !decl.existentials.is_empty())
    }

    /// Resolves a statically known [`CanonicalDict`] (including normalized
    /// quantified superclass chains) to its target `(module, instance_name)`
    /// and static context args.
    pub(crate) fn resolve_static_instance(
        &self,
        canon: &CanonicalDict,
    ) -> Option<(DefKey, Vec<CanonicalDict>)> {
        if let CanonicalDict::Instance { module, name, args } = canon {
            let key = (module.clone(), name.clone());
            return matches!(self.item(&key), Some(ItemEntry::Instance { .. }))
                .then_some((key, args.clone()));
        }
        let normalized = CanonicalDict::from_static_with(&canon.to_dict(), self)?;
        self.resolve_static_instance_inner(&normalized, 0)
    }

    fn resolve_static_instance_inner(
        &self,
        canon: &CanonicalDict,
        depth: usize,
    ) -> Option<(DefKey, Vec<CanonicalDict>)> {
        if depth >= NormLimits::default().max_depth {
            return None;
        }
        match canon {
            CanonicalDict::Instance { module, name, args } => {
                let key = (module.clone(), name.clone());
                matches!(self.item(&key), Some(ItemEntry::Instance { .. }))
                    .then_some((key, args.clone()))
            }
            CanonicalDict::Super { dict, class } => {
                let (inst_key, ctx_args) = self.resolve_static_instance_inner(dict, depth + 1)?;
                let Some(ItemEntry::Instance { info, methods, .. }) = self.item(&inst_key) else {
                    return None;
                };
                if !is_instance_construction_pure(info, methods) {
                    return None;
                }
                let (_, super_dict) = info.supers.iter().find(|(c, _)| c == class)?;
                let ctx_env: BTreeMap<String, Dict> = info
                    .context
                    .iter()
                    .cloned()
                    .zip(ctx_args.iter().map(CanonicalDict::to_dict))
                    .collect();
                let resolved_super = subst_dict(super_dict, &ctx_env);
                let canon_super = CanonicalDict::from_static_with(&resolved_super, self)?;
                self.resolve_static_instance_inner(&canon_super, depth + 1)
            }
            _ => None,
        }
    }
}

impl InstanceLookup for ProgramIndex<'_> {
    fn lookup_instance(&self, module: &str, name: &str) -> Option<InstanceSummary> {
        let tables = self.tables(module, name, false)?;
        let key = (module.to_owned(), name.to_owned());
        (tables.instance_summaries.get(&key).cloned())
            .or_else(|| summary_of(self.outside()?.item(module, name)?))
    }
}

fn reachable_item_slots(modules: &[&Module], roots: &[DefKey]) -> FastSet<(usize, usize)> {
    let mut loc_map: FastMap<DefKey, (usize, usize)> = FastMap::default();
    for (m_idx, module) in modules.iter().enumerate() {
        for (i_idx, item) in module.items.iter().enumerate() {
            for name in reach::defined(item) {
                loc_map.insert((module.name.clone(), name), (m_idx, i_idx));
            }
        }
    }
    let mut seen = FastSet::default();
    let mut pending: Vec<DefKey> = roots.to_vec();
    while let Some(key) = pending.pop() {
        if let Some(&slot) = loc_map.get(&key)
            && seen.insert(slot)
        {
            reach::uses(&modules[slot.0].items[slot.1], &mut pending);
        }
    }
    seen
}

fn index_item<'p>(module_name: &str, item: &'p Item, items: &mut BTreeMap<DefKey, ItemEntry<'p>>) {
    let mut binders = Vec::new();
    match &item.kind {
        ItemKind::Value { name, .. } | ItemKind::Service { name, .. } => binders.push(&**name),
        ItemKind::Foreign(foreign) => binders.push(&foreign.name),
        ItemKind::Instance { info, .. } => binders.push(&info.name),
        ItemKind::Constructor(ctor) => binders.push(&ctor.name),
        ItemKind::Destructure { pattern, .. } => pattern.binders(&mut binders),
    }
    for name in binders {
        items.insert((module_name.to_owned(), name.to_owned()), entry(item));
    }
}

fn entry(item: &Item) -> ItemEntry<'_> {
    match &item.kind {
        ItemKind::Value {
            type_params,
            dicts,
            ty,
            inline,
            optimize,
            body,
            ..
        } => ItemEntry::Value {
            type_params,
            dicts,
            ty: ty.as_ref(),
            inline: *inline,
            optimize: *optimize,
            body,
            span: item.span,
        },
        ItemKind::Foreign(foreign) => ItemEntry::Foreign { foreign },
        ItemKind::Instance { info, methods } => ItemEntry::Instance {
            info,
            methods,
            span: item.span,
        },
        ItemKind::Constructor(ctor) => ItemEntry::Constructor { ctor },
        ItemKind::Destructure { .. } => ItemEntry::Destructure,
        ItemKind::Service { .. } => ItemEntry::Service,
    }
}
