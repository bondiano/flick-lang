//! Classes and instances: superclasses and functional dependencies of a
//! class, coherence of instances (no overlap, no orphans, context-assisted
//! coverage, structural context restrictions), the budgeted instance solver,
//! the row primitives and structural instances of records, and `deriving`.
//! Rules: `docs/src/content/docs/reference/classes.md`.

mod call_site;
pub(in crate::types) mod capability;
mod coerce;
mod coherence;
mod conversions;
mod declare;
mod declare_quantified;
mod derive;
mod detached;
mod enum_instance;
mod generic;
mod matching;
pub(in crate::types) mod ownership;
mod prims;
mod record;
mod report;
mod solve;
mod solve_fundep;
mod solve_fundep_subsumption;
mod solve_support;
mod structural_default;
mod variance_match;
mod via;

pub use coerce::{CoercedMethod, DictCoercion};
pub use flick_ir::Dict;
pub use matching::{Match, match_type};
use std::borrow::Cow;
#[cfg(not(target_arch = "wasm32"))]
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
pub use via::{ViaDirection, ViaInstance, ViaMethod, ViaTransport};

use super::Checker;
use super::env::{Form, Fundep};
use super::ty::Type;
use super::typing::Range;
use crate::source::Span;
use crate::types::lang::{self, Lang};
use crate::types::regions;
#[cfg(any(test, not(target_arch = "wasm32")))]
pub(in crate::types) use solve::CacheCounters;
#[cfg(test)]
pub(in crate::types) use solve::CacheMode;
pub use solve::Outcome;

/// The row primitives: the compiler solves them from the fields of known
/// records.
pub const RECORD_CLASSES: [Lang; 12] = [
    Lang::HasField,
    Lang::HasMutableField,
    Lang::HasAtomicField,
    Lang::Lacks,
    Lang::Remove,
    Lang::Project,
    Lang::UnionDisjoint,
    Lang::Overlay,
    Lang::MapFields,
    Lang::AllFields,
    Lang::Labels,
    Lang::PathParams,
];
/// The closed numeric classes, whose module has every instance.
pub const NUMERIC_CLASSES: [Lang; 3] = [Lang::Numeric, Lang::Integer, Lang::Floating];

pub use flick_ir::STRUCTURAL;

/// The lang item among `items` that `module.name` is.
pub fn which(items: &[Lang], module: &str, name: &str) -> Option<Lang> {
    items
        .iter()
        .copied()
        .find(|&item| lang::is(item, module, name))
}

/// The arguments of the constraint `c` when its class is `item`.
pub fn args_of(c: &Type, item: Lang) -> Option<Vec<&Type>> {
    let ((module, name), args) = split(c)?;
    lang::is(item, module, name).then_some(args)
}

/// The three arguments of the compiler-owned record overlay relation.
#[inline(never)]
pub(in crate::types) fn overlay_args(constraint: &Type) -> Option<[&Type; 3]> {
    let Type::App { head, arg: out } = constraint else {
        return None;
    };
    let Type::App { head, arg: right } = head.as_ref() else {
        return None;
    };
    let Type::App { head, arg: left } = head.as_ref() else {
        return None;
    };
    head.is_lang(Lang::Overlay)
        .then_some([left.as_ref(), right.as_ref(), out.as_ref()])
}

/// Whether `d` is built from an assumption, so holds only where that is.
fn assumes(d: &Dict) -> bool {
    assumes_bound(d, &[])
}

fn assumes_bound(d: &Dict, bound: &[&str]) -> bool {
    match d {
        Dict::Given(name) => !bound.contains(&name.as_str()),
        Dict::Field(_) | Dict::Value { .. } | Dict::Opened { .. } => true,
        Dict::Super { dict, .. } => assumes_bound(dict, bound),
        Dict::Instance { args: dicts, .. } | Dict::Structural { fields: dicts, .. } => {
            dicts.iter().any(|x| assumes_bound(x, bound))
        }
        Dict::Lambda { params, body } => {
            let mut inner: Vec<&str> = bound.to_vec();
            inner.extend(params.iter().map(String::as_str));
            assumes_bound(body, &inner)
        }
        Dict::Apply { func, args } => {
            assumes_bound(func, bound) || args.iter().any(|a| assumes_bound(a, bound))
        }
        Dict::Primitive { .. } | Dict::Site { .. } | Dict::Error => false,
    }
}

/// Syntax that needs additional work once its dictionary is known.
#[derive(Debug, Clone, Copy)]
pub(in crate::types) enum WantedSite {
    Plain,
    Await(Span),
    Index(Span, Option<u32>),
    IndexMut(Span),
    ReturnResult(Range),
}

/// A constraint to solve, with what was assumed where it was required.
#[derive(Debug, Clone)]
pub struct Wanted {
    pub constraint: Type,
    /// A predicate parameter takes a dictionary even when it is instantiated
    /// with a compiler relation whose concrete uses are erased.
    predicate_parameter: bool,
    pub span: Span,
    pub(in crate::types) site: WantedSite,
    pub givens: Vec<Type>,
    /// Local module dictionaries visible when this use was written.
    pub local: Vec<(Type, Dict)>,
    /// Position among the constraints required so far, which orders the
    /// dictionaries of one use.
    pub order: u32,
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Default)]
pub(in crate::types) struct SolverStats {
    pub enabled: bool,
    pub timing_entail: bool,
    pub entail_micros: u64,
    pub entail_calls: u64,
    pub steps: u64,
    pub closure_calls: Cell<u64>,
    pub quant_closures: Cell<u64>,
    pub cache_hits: u64,
    pub cache_misses: u64,
    pub cache_bypassed_quant: u64,
    pub cache_inserts: u64,
    pub quant_applications: u64,
    pub instance_resolutions: u64,
    pub max_depth: u64,
}

#[cfg(not(target_arch = "wasm32"))]
impl SolverStats {
    pub fn record_closure(&self, has_quant: bool) {
        if !self.enabled {
            return;
        }
        self.closure_calls
            .set(self.closure_calls.get().saturating_add(1));
        if has_quant {
            self.quant_closures
                .set(self.quant_closures.get().saturating_add(1));
        }
    }

    pub fn emit(&self, cache: &CacheCounters) {
        if !self.enabled {
            return;
        }
        tracing::debug!(micros = self.entail_micros, "frontend entail");
        tracing::debug!(counter = "solver.entail_calls", count = self.entail_calls);
        tracing::debug!(counter = "solver.steps", count = self.steps);
        tracing::debug!(
            counter = "solver.closure_calls",
            count = self.closure_calls.get()
        );
        tracing::debug!(
            counter = "solver.quant_closures",
            count = self.quant_closures.get()
        );
        tracing::debug!(
            counter = "solver.closure_cache_hits",
            count = cache.closure_hits
        );
        tracing::debug!(counter = "solver.cache_hits", count = self.cache_hits);
        tracing::debug!(counter = "solver.cache_misses", count = self.cache_misses);
        tracing::debug!(
            counter = "solver.cache_bypassed_quant",
            count = self.cache_bypassed_quant
        );
        tracing::debug!(counter = "solver.cache_inserts", count = self.cache_inserts);
        tracing::debug!(
            counter = "solver.scoped_cache_hits",
            count = cache.scoped_hits
        );
        tracing::debug!(
            counter = "solver.scoped_cache_misses",
            count = cache.scoped_misses
        );
        tracing::debug!(
            counter = "solver.scoped_cache_inserts",
            count = cache.scoped_inserts
        );
        tracing::debug!(counter = "solver.cache_evictions", count = cache.evictions);
        tracing::debug!(
            counter = "solver.quant_applications",
            count = self.quant_applications
        );
        tracing::debug!(
            counter = "solver.instance_resolutions",
            count = self.instance_resolutions
        );
        tracing::debug!(counter = "solver.max_depth", max = self.max_depth);
    }
}

#[derive(Debug, Default)]
pub struct State {
    /// Constraints of the definition being checked, not solved yet.
    pub wanted: Vec<Wanted>,
    /// Constraints assumed at this point: of the signature being checked,
    /// of an instance, of an enclosing higher-rank `forall`.
    pub givens: Vec<Type>,
    /// The dictionary names of assumptions that entered scope naming types
    /// not solved yet: their uses keep the name their binder has.
    pub(in crate::types) given_names: Vec<(Type, String)>,
    /// Named dictionaries supplied by static module parameters.
    pub local: Vec<(Type, Dict)>,
    pub evidence: Vec<(Span, Dict)>,
    /// Solver steps spent on the current definition.
    pub steps: u32,
    /// Bounded closure, ground, and canonical-context entailment caches.
    pub(in crate::types::classes) cache: solve::SolverCache,
    /// What each named type asks of its arguments to reach no storage only
    /// its owner may use, inside a qualifier or not (`capability/reach.rs`).
    pub(in crate::types::classes) owner_heads:
        RefCell<HashMap<(String, String, bool), Option<Lang>>>,
    /// Maximum derivation depth reached inside the active `entail` call
    /// (preserves `Limits::depth` across cache hits).
    pub(super) derivation_max_depth: u32,
    /// Classes touched inside the active ground derivation (used to prove
    /// non-interference before cross-context ground cache reuse).
    pub(super) ground_class_trace: Option<Vec<(String, String)>>,
    pub(super) ground_trace_tainted: bool,
    /// Instance currently being checked for its superclasses; excluded from
    /// lookup so a self-cycle cannot discharge itself.
    pub(super) excluding: Option<(String, String)>,
    /// Zero-argument nominal types (`module -> names`) already proven
    /// unconditionally `Dup` or `Discard` with empty givens and no outer
    /// coinductive assumptions.
    pub(super) unconditional_dup: HashMap<String, HashSet<String>>,
    pub(super) unconditional_discard: HashMap<String, HashSet<String>>,
    required: u32,
    #[cfg(not(target_arch = "wasm32"))]
    pub(in crate::types) stats: SolverStats,
}

impl State {
    /// Solver state with tracing-gated timing/counter collection active when a
    /// `DEBUG` subscriber (such as `flick --timings`) is installed.
    pub(in crate::types) fn for_tracing() -> Self {
        #[cfg(not(target_arch = "wasm32"))]
        {
            let mut state = Self::default();
            state.stats.enabled = tracing::enabled!(tracing::Level::DEBUG);
            state
        }
        #[cfg(target_arch = "wasm32")]
        {
            Self::default()
        }
    }

    /// Snapshot of deterministic closure/ground/scoped solver cache counters.
    #[cfg(test)]
    pub(in crate::types) fn cache_counters(&self) -> CacheCounters {
        self.cache.snapshot_counters()
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(in crate::types) fn emit_stats(&self) {
        let counters = self.cache.snapshot_counters();
        self.stats.emit(&counters);
    }

    #[cfg(test)]
    pub(in crate::types) fn set_cache_mode(&mut self, mode: CacheMode) {
        self.cache.mode = mode;
    }
}

/// What a class declares, with the parameters it is written over.
pub struct ClassInfo {
    pub params: Vec<String>,
    pub supers: Vec<Type>,
    pub fundeps: Vec<Fundep>,
    pub methods: Vec<String>,
    pub defaults: Vec<String>,
    /// The schemes of the defaults with a signature of their own.
    pub default_sigs: Vec<(String, Type)>,
}

/// Unwraps a possibly quantified superclass `forall ... . P => H` to its head `H`.
pub(in crate::types) fn super_head(t: &Type) -> &Type {
    let mut cur = t;
    while let Type::Forall { body, .. } = cur {
        cur = body;
    }
    cur
}

/// The field of a dictionary holding the superclass at `index` of `supers`:
/// the class's name, numbered when another superclass has the same name.
pub(crate) fn super_slot(supers: &[Type], index: usize) -> String {
    fn name(t: &Type) -> &str {
        split(super_head(t)).map_or("", |((_, n), _)| n)
    }
    let own = name(&supers[index]);
    if supers.iter().filter(|s| name(s) == own).count() > 1 {
        format!("{own}{index}")
    } else {
        own.to_owned()
    }
}

/// Whether the predicate itself is a type parameter or still being inferred.
fn predicate_parameter(constraint: &Type) -> bool {
    matches!(
        constraint.application_head(),
        Type::Meta(_) | Type::Var(_) | Type::Skolem(_)
    )
}

/// The class and the arguments of a constraint `C t1 … tn`.
pub fn split(c: &Type) -> Option<((&str, &str), Vec<&Type>)> {
    let (head, args) = c.spine();
    match head {
        Type::Con { module, name } => Some(((module.as_str(), name.as_str()), args)),
        _ => None,
    }
}

impl Checker<'_> {
    /// Stable boundary for obligations introduced by a binding's right-hand side.
    pub(in crate::types) fn wanted_mark(&self) -> u32 {
        self.classes.required
    }

    /// Requires `constraint` at `span`.
    pub fn want(&mut self, constraint: Type, span: Span) {
        if let Some(args) = args_of(&constraint, Lang::Outlives)
            && let [captures, owner] = args[..]
        {
            let outlives = regions::Outlives {
                captures: captures.clone(),
                owner: owner.clone(),
                givens: self.classes.givens.clone(),
                span,
                owner_related: None,
            };
            self.cx.regions.outlives.push(outlives);
            return;
        }
        if let Some(args) = args_of(&constraint, Lang::Provided)
            && let [row, owner] = args[..]
        {
            self.want_provided(row.clone(), owner.clone(), span);
            return;
        }
        self.want_under(constraint, span, self.classes.givens.clone());
    }

    /// Requires `constraint` at `span` where `givens` are in scope.
    pub fn want_under(&mut self, constraint: Type, span: Span, givens: Vec<Type>) {
        self.enqueue_wanted(constraint, span, givens, WantedSite::Plain);
    }

    /// Records an `Eq` dictionary resolved for an `==` or `!=` operator at `span`.
    pub(in crate::types) fn record_eq_dict(&mut self, span: Span, dict: Dict) {
        self.classes.required += 1;
        let order = self.classes.required;
        self.record_dict(span, order, dict);
    }

    pub(in crate::types) fn want_awaitable(&mut self, constraint: Type, span: Span, operand: Span) {
        self.enqueue_wanted(
            constraint,
            span,
            self.classes.givens.clone(),
            WantedSite::Await(operand),
        );
    }

    pub(in crate::types) fn want_index(
        &mut self,
        constraint: Type,
        span: Span,
        container: Span,
        tag_id: Option<u32>,
    ) {
        self.enqueue_wanted(
            constraint,
            span,
            self.classes.givens.clone(),
            WantedSite::Index(container, tag_id),
        );
    }

    pub(in crate::types) fn want_index_mut(
        &mut self,
        constraint: Type,
        span: Span,
        container: Span,
    ) {
        self.enqueue_wanted(
            constraint,
            span,
            self.classes.givens.clone(),
            WantedSite::IndexMut(container),
        );
    }

    pub(in crate::types) fn want_question(&mut self, constraint: Type, span: Span, node: Range) {
        self.enqueue_wanted(
            constraint,
            span,
            self.classes.givens.clone(),
            WantedSite::ReturnResult(node),
        );
    }

    fn enqueue_wanted(
        &mut self,
        constraint: Type,
        span: Span,
        givens: Vec<Type>,
        site: WantedSite,
    ) {
        self.classes.required += 1;
        self.classes.wanted.push(Wanted {
            predicate_parameter: predicate_parameter(&constraint),
            constraint,
            span,
            site,
            givens,
            local: self.classes.local.clone(),
            order: self.classes.required,
        });
    }

    pub fn class_info(&self, module: &str, name: &str) -> Option<ClassInfo> {
        match &self.env.type_def(module, name)?.form {
            Form::Class {
                params,
                supers,
                fundeps,
                methods,
                defaults,
                default_sigs,
                ..
            } => Some(ClassInfo {
                params: params.clone(),
                supers: supers.clone(),
                fundeps: fundeps.clone(),
                methods: methods.clone(),
                defaults: defaults.clone(),
                default_sigs: default_sigs.clone(),
            }),
            _ => None,
        }
    }

    /// The superclass constraints of `c`, over its arguments.
    fn supers_of(&self, c: &Type) -> Vec<Type> {
        let Some(((module, name), args)) = split(c) else {
            return Vec::new();
        };
        let Some(info) = self.class_info(module, name) else {
            return Vec::new();
        };
        let subst: Vec<(String, Type)> = info
            .params
            .into_iter()
            .zip(args.into_iter().cloned())
            .collect();
        info.supers.iter().map(|s| s.substitute(&subst)).collect()
    }

    /// `t` with what is known filled in, aliases expanded and fixed
    /// projections reduced at every level: the form instances match against.
    pub fn canon(&self, t: &Type) -> Type {
        let t = self.zonk(t);
        // a storage capability reads the qualifiers that say what functions
        // capture, which head reduction drops when they are empty
        if capability::is_capability_constraint(&t) {
            return t;
        }
        self.expand(&t)
    }

    fn expand(&self, t: &Type) -> Type {
        self.expand_all_borrowed(t, &Self::borrowed_class_head, &mut Vec::new())
    }

    fn borrowed_class_head<'a>(&'a self, t: &'a Type) -> Cow<'a, Type> {
        let head = self.borrowed_head(t);
        if matches!(&*head, Type::Bounded { .. } | Type::Captured { .. }) {
            Cow::Owned(self.class_head(&head))
        } else {
            head
        }
    }

    /// Head reduction for class constraints: expands aliases and erases
    /// whole-value `Type::Bounded` bounds (and empty or hold-nothing
    /// qualifiers), while preserving non-empty hidden capture qualifiers
    /// (`Type::Captured`) so contravariant instances and givens cannot drop
    /// captures (`SafeUse`).
    fn class_head(&self, t: &Type) -> Type {
        let mut cur = self.bound_head(t);
        for _ in 0..64 {
            match cur {
                Type::Bounded { ty, .. } => cur = self.bound_head(&ty),
                Type::Captured {
                    ty,
                    captures,
                    value,
                    elided,
                } => {
                    let keeps = (!value && (self.is_callable(&ty) || self.stores_hidden(&ty)))
                        || self.has_computed_head(&ty);
                    let norm = self.store.normalize(&self.expanded(&captures));
                    if (norm.entries.is_empty() && norm.tails.is_empty()) || !keeps {
                        cur = self.bound_head(&ty);
                    } else {
                        return Type::Captured {
                            ty,
                            captures: Box::new(norm.into_type()),
                            value,
                            elided,
                        };
                    }
                }
                other => return other,
            }
        }
        cur
    }

    /// Whether `class` is one whose records and tuples the compiler serves.
    fn structural(module: &str, name: &str) -> bool {
        which(&STRUCTURAL, module, name).is_some()
    }
}

/// Whether `t` holds unification variables.
pub(in crate::types) fn has_metas(t: &Type) -> bool {
    t.contains(&mut |x| matches!(x, Type::Meta(_)))
}

/// Type variables of `t`, with repeats, in order of appearance.
fn vars(t: &Type) -> Vec<String> {
    let mut out = Vec::new();
    t.visit(&mut |x| {
        if let Type::Var(v) = x {
            out.push(v.clone());
        }
    });
    out
}

#[cfg(test)]
mod tests;
