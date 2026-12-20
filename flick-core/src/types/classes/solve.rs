//! Instance solver: givens, superclasses, row primitives, structural instances,
//! and coherence-checked instances under a per-definition step budget.

mod cache;
mod canon;
mod closure;
mod instances;
mod overlay;

use std::cell::OnceCell;
use std::mem;
use std::rc::Rc;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;

#[cfg(any(test, not(target_arch = "wasm32")))]
pub(in crate::types) use cache::CacheCounters;
#[cfg(test)]
pub(in crate::types) use cache::CacheMode;
pub(super) use cache::SolverCache;
use cache::{ContextSummary, EntailCacheBegin};
#[cfg(test)]
pub(super) use cache::{MAX_CLOSURE_ENTRIES, MAX_GROUND_ENTRIES, MAX_SCOPED_ENTRIES};
pub(super) use canon::is_held;
pub use canon::{EvidenceTrust, QuantObligation};

use super::capability::capability_class;
use super::matching::{Match, Subst};
use super::{Dict, RECORD_CLASSES, Wanted, WantedSite, has_metas, split, which};
#[cfg(not(target_arch = "wasm32"))]
use crate::clock::micros;
use crate::numeric::{Num, default_num};
use crate::types::env::Instance;
use crate::types::generalize::replace_metas;
use crate::types::lang::{self, Lang};
use crate::types::passes_dictionary;
use crate::types::ty::{Binder, Type};
use crate::types::{Checker, Question};

#[derive(Debug, Clone)]
pub enum Outcome {
    Solved(Dict),
    /// Unknown types keep it open; it may resolve once inference learns more.
    Stuck,
    /// No instance for this part of the constraint asked for; with the
    /// reason when a primitive gives one.
    Missing(Type, Option<String>),
    /// Two or more conflicting evidence paths match the same constraint:
    /// `FLICK-T115` when one of them is evidence a matched value holds (the
    /// flag), `FLICK-C003` otherwise.
    Conflict(Type, Vec<String>, bool),
    /// The budget ran out along this chain of constraints.
    Budget(Vec<Type>),
}

/// Atomic assumptions with their dictionaries, superclasses included.
pub type Givens = [(Type, Dict)];

/// One dictionary construction step applied to a quantified superclass base
/// once its premises are solved.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum QuantStep {
    /// Apply the quantified dictionary function to the solved premise
    /// dictionaries at these indices of [`QuantGiven::premises`].
    Apply(Vec<usize>),
    /// Project superclass slot `$class` from the current dictionary.
    Super(String),
}

/// A quantified superclass assumption derived from a given in scope, including
/// transitive superclasses of its head.
#[derive(Debug, Clone)]
pub struct QuantGiven {
    pub vars: Vec<Binder>,
    /// Premises in canonical obligation order; [`QuantStep::Apply`] indices
    /// address this slice and preserve the original callee slot ABI order.
    pub premises: Vec<Type>,
    pub head: Type,
    pub base: Dict,
    pub steps: Vec<QuantStep>,
    /// Maps canonical premise slot `i` to the original written premise index.
    pub premise_perm: Vec<usize>,
    /// Capture-avoiding alpha-normalized logical obligation (separate from
    /// executable evidence identity).
    pub obligation: QuantObligation,
    /// Coherence trust classification of `base`.
    pub trust: EvidenceTrust,
}

/// Superclass-closed assumptions in scope: atomic givens and quantified givens.
#[derive(Debug, Clone, Default)]
pub struct ClosedGivens {
    pub atomic: Vec<(Type, Dict)>,
    pub quant: Vec<QuantGiven>,
    context_cache: OnceCell<Option<Rc<ContextSummary>>>,
}

impl ClosedGivens {
    fn context_summary(&self) -> Option<Rc<ContextSummary>> {
        self.context_cache
            .get_or_init(|| ContextSummary::build(self))
            .as_ref()
            .map(Rc::clone)
    }
}

impl Checker<'_> {
    /// Solves the constraints that can be solved now; with `report`, every
    /// other one is an error, otherwise it waits for more information.
    pub fn solve_classes(&mut self, report: bool) {
        #[cfg(not(target_arch = "wasm32"))]
        let started = if self.classes.stats.enabled && !self.classes.stats.timing_entail {
            self.classes.stats.timing_entail = true;
            Some(Instant::now())
        } else {
            None
        };
        self.solve_classes_inner(report);
        #[cfg(not(target_arch = "wasm32"))]
        if let Some(started) = started {
            self.classes.stats.entail_micros = self
                .classes
                .stats
                .entail_micros
                .saturating_add(micros(started.elapsed()));
            self.classes.stats.timing_entail = false;
        }
    }

    fn solve_classes_inner(&mut self, report: bool) {
        self.settle_indices_now(report);
        let mut pending = mem::take(&mut self.classes.wanted);
        if report {
            // Grow active subrows and holds before closing unconstrained capture-row metas.
            self.grow();
            let mut active_hold_metas = Vec::new();
            for hold in &self.cx.regions.holds {
                for tail in self.store.normalize(&hold.bound).tails {
                    if let Some(m) = tail.inference_meta_root()
                        && !active_hold_metas.contains(&m)
                    {
                        active_hold_metas.push(m);
                    }
                }
            }
            let mut open_caps = Vec::new();
            for w in &pending {
                self.zonk(&w.constraint).visit(&mut |t| {
                    if let Type::Captured { captures, .. } = t {
                        for tail in self.store.normalize(captures).tails {
                            if let Some(m) = tail.inference_meta_root()
                                && !active_hold_metas.contains(&m)
                                && !open_caps.contains(&m)
                            {
                                open_caps.push(m);
                            }
                        }
                    } else if let Some(m) = t.inference_meta_root()
                        && self.store.is_capture_row(m)
                        && !active_hold_metas.contains(&m)
                        && !open_caps.contains(&m)
                    {
                        open_caps.push(m);
                    }
                });
            }
            for m in open_caps {
                self.store.set(m, Type::empty_row());
            }
        }
        loop {
            let mut left = Vec::new();
            let mut progress = self.improve_pending_overlays(&pending);
            for mut w in pending {
                let (constraint, outcome) = self.solve_wanted(&w);
                progress |= w.constraint != constraint;
                w.constraint = constraint;
                let Some(outcome) = outcome else {
                    progress = true;
                    continue;
                };
                match outcome {
                    Outcome::Solved(dict) => {
                        progress = true;
                        if matches!(w.site, WantedSite::Await(_))
                            && let Some(args) = super::args_of(&w.constraint, Lang::Awaitable)
                            && let [_, _, _, result] = args[..]
                        {
                            self.record_await_worker(
                                super::super::typing::range(w.span),
                                &dict,
                                result,
                            );
                        }
                        self.record_wanted_dict(&w, &dict);
                        if !super::ownership::is_ownership_constraint(&w.constraint) {
                            self.classes.evidence.push((w.span, dict));
                        }
                    }
                    outcome => left.push((w, outcome)),
                }
            }
            progress |= left
                .iter()
                .any(|(w, _)| self.canon(&w.constraint) != w.constraint);
            if !progress && report {
                let open: Vec<Type> = left.iter().map(|(w, _)| w.constraint.clone()).collect();
                if self.default_numeric(&open) {
                    pending = left.into_iter().map(|(w, _)| w).collect();
                    continue;
                }
            }
            if !progress || left.is_empty() {
                if report {
                    self.report_classes(left);
                    // the operators and literals the classes held back
                    self.settle_operators();
                } else {
                    self.classes.wanted.extend(left.into_iter().map(|(w, _)| w));
                }
                return;
            }
            pending = left.into_iter().map(|(w, _)| w).collect();
        }
    }

    /// Resolve under the equalities of the GADT branch that introduced the
    /// constraint. A question mark whose errors now agree needs no dictionary.
    fn solve_wanted(&mut self, w: &Wanted) -> (Type, Option<Outcome>) {
        self.under(&w.givens, |this| {
            let c = this.canon(&w.constraint);
            if let WantedSite::ReturnResult(node) = w.site
                && let Some(args) = super::args_of(&c, Lang::From)
                && let [target, source] = args[..]
            {
                if source == target {
                    this.typing
                        .questions
                        .insert(node, Question::ReturnResult(None));
                    return (c, None);
                }
                // A generic From instance must not preempt the identity
                // case while TryInto is still determining the source error.
                if source.inference_meta_root().is_some() {
                    return (c, Some(Outcome::Stuck));
                }
            }
            let previous = mem::replace(&mut this.classes.local, w.local.clone());
            let givens = this.closure_cached(&w.givens);
            let site = this.call_site(&c, &givens.atomic, w.span);
            let outcome = site.map_or_else(
                || this.entail(&c, &givens, &mut Vec::new()),
                Outcome::Solved,
            );
            this.classes.local = previous;
            (c, Some(outcome))
        })
    }

    /// Supplies the runtime argument required by the callee's scheme.
    fn record_wanted_dict(&mut self, w: &Wanted, dict: &Dict) {
        let argument = if passes_dictionary(&w.constraint) {
            dict.clone()
        } else if w.predicate_parameter {
            self.erased_predicate_argument(&w.constraint)
        } else {
            return;
        };
        self.record_dict(w.span, w.order, argument);
    }

    /// Gives each integer literal's type that `wanted` leaves open the first
    /// numeric type every one of them has an instance for, else `Int`;
    /// whether there was one.
    fn default_numeric(&mut self, wanted: &[Type]) -> bool {
        let wanted: Vec<Type> = wanted.iter().map(|c| self.zonk(c)).collect();
        let mut open = Vec::new();
        for c in &wanted {
            c.visit(&mut |t| {
                if let Some(m) = t.inference_meta_root()
                    && self.store.is_numeric(m)
                    && !open.iter().any(|(root, _)| *root == m)
                {
                    open.push((m, t.clone()));
                }
            });
        }
        let mut progress = false;
        for (m, variable) in &open {
            let m = *m;
            let fractional = self.store.is_fractional(m);
            let fallback = default_num(fractional);
            let mut chosen = fallback;
            for num in [Num::Int, Num::Float, Num::BigInt] {
                if fractional && !num.fractional() {
                    continue;
                }
                let ty = Type::lang(num.lang());
                let mut fits = true;
                for c in wanted
                    .iter()
                    .filter(|c| c.contains(&mut |t| t.inference_meta_root() == Some(m)))
                {
                    if !self.may_have_instance(&replace_metas(c, &[(m, ty.clone())])) {
                        fits = false;
                        break;
                    }
                }
                if fits {
                    chosen = num;
                    break;
                }
            }
            progress |= self.unify(variable, &Type::lang(chosen.lang())).is_ok();
        }
        progress
    }

    /// Whether an instance head matches `c`, or its class has no declared
    /// instances to rule it out.
    fn may_have_instance(&mut self, c: &Type) -> bool {
        let Some(((cm, cn), args)) = split(c) else {
            return true;
        };
        if lang::is(Lang::Into, cm, cn) && matches!(&args[..], [a, b] if a == b) {
            return true;
        }
        let class = (cm.to_owned(), cn.to_owned());
        let args: Vec<Type> = args.into_iter().cloned().collect();
        let instances: Vec<Instance> = self
            .env
            .instances()
            .filter(|i| split(&i.head).is_some_and(|((m, n), _)| m == class.0 && n == class.1))
            .cloned()
            .collect();
        let signs = self.class_variances(&class.0, &class.1, args.len());
        instances.is_empty()
            || instances.iter().any(|i| {
                self.match_head_variance_with_signs(
                    &signs,
                    &i.vars,
                    &i.head,
                    &args,
                    &mut Subst::new(),
                ) != Match::No
            })
    }

    /// Whether `c` follows from `givens` and the instances in scope.
    pub fn entails(&mut self, c: &Type, givens: &[Type]) -> Outcome {
        #[cfg(not(target_arch = "wasm32"))]
        let started = if self.classes.stats.enabled && !self.classes.stats.timing_entail {
            self.classes.stats.timing_entail = true;
            Some(Instant::now())
        } else {
            None
        };
        let givens = self.closure_cached(givens);
        let c = self.canon(c);
        let outcome = self.entail(&c, &givens, &mut Vec::new());
        #[cfg(not(target_arch = "wasm32"))]
        if let Some(started) = started {
            self.classes.stats.entail_micros = self
                .classes
                .stats
                .entail_micros
                .saturating_add(micros(started.elapsed()));
            self.classes.stats.timing_entail = false;
        }
        outcome
    }

    /// A part of a canonical constraint, canonical again once unknowns in
    /// it may have been solved meanwhile.
    pub(super) fn settled(&self, c: Type) -> Type {
        if has_metas(&c) { self.canon(&c) } else { c }
    }

    /// Solves a canonical constraint.
    pub(in crate::types) fn entail(
        &mut self,
        c: &Type,
        givens: &ClosedGivens,
        chain: &mut Vec<Type>,
    ) -> Outcome {
        let limits = self.options.limits;
        let is_ownership = super::ownership::is_ownership_constraint(c);
        if !is_ownership {
            self.classes.steps = self.classes.steps.saturating_add(1);
        }
        chain.push(c.clone());
        #[cfg(not(target_arch = "wasm32"))]
        if self.classes.stats.enabled {
            self.classes.stats.entail_calls = self.classes.stats.entail_calls.saturating_add(1);
            if !is_ownership {
                self.classes.stats.steps = self.classes.stats.steps.saturating_add(1);
                let depth = chain.len() as u64;
                if depth > self.classes.stats.max_depth {
                    self.classes.stats.max_depth = depth;
                }
            }
        }
        let start_depth = u32::try_from(chain.len()).unwrap_or(u32::MAX);
        let prev_max_depth = self.classes.derivation_max_depth;
        self.classes.derivation_max_depth = start_depth;
        let outcome = if self.classes.steps > limits.steps || chain.len() > limits.depth as usize {
            Outcome::Budget(chain.clone())
        } else {
            self.entail_one(c, givens, chain, start_depth)
        };
        let reached = self.classes.derivation_max_depth;
        self.classes.derivation_max_depth = prev_max_depth.max(reached);
        chain.pop();
        outcome
    }

    fn entail_one(
        &mut self,
        c: &Type,
        givens: &ClosedGivens,
        chain: &mut Vec<Type>,
        start_depth: u32,
    ) -> Outcome {
        if matches!(c, Type::Forall { .. }) {
            if self.classes.ground_class_trace.is_some() {
                self.classes.ground_trace_tainted = true;
            }
            return self.entail_quantified(c, givens, chain);
        }
        let Some(((module, name), args)) = split(c) else {
            if self.classes.ground_class_trace.is_some() {
                self.classes.ground_trace_tainted = true;
            }
            // An abstract predicate can only be discharged by the matching
            // assumption. Inference may still discover a concrete class.
            return if !super::predicate_parameter(c) {
                Outcome::Solved(Dict::Error)
            } else if let Some((_, dict)) = givens.atomic.iter().find(|(given, _)| given == c) {
                Outcome::Solved(dict.clone())
            } else if has_metas(c) {
                Outcome::Stuck
            } else {
                Outcome::Missing(c.clone(), None)
            };
        };
        let (module, name) = (module.to_owned(), name.to_owned());
        let args: Vec<Type> = args.into_iter().cloned().collect();
        if c.contains(&mut |t| *t == Type::Error) {
            if self.classes.ground_class_trace.is_some() {
                self.classes.ground_trace_tainted = true;
            }
            return Outcome::Solved(Dict::Error);
        }
        let is_all_fields = lang::is(Lang::AllFields, &module, &name);
        let is_default_structural = lang::is(Lang::DefaultClass, &module, &name)
            && matches!(args.first(), Some(Type::Record(_) | Type::Tuple(_)));
        if let Some(trace) = self.classes.ground_class_trace.as_mut() {
            let class_key = (module.clone(), name.clone());
            if !trace.contains(&class_key) {
                trace.push(class_key);
            }
            if is_all_fields || is_default_structural {
                self.classes.ground_trace_tainted = true;
            }
        }
        if lang::is(Lang::Into, &module, &name)
            && let Some(result) = super::conversions::identity(&args)
        {
            return result;
        }
        if let Some((g, dict)) = givens
            .atomic
            .iter()
            .find(|(g, _)| g == c || self.given_serves(c, g) == Match::Yes)
        {
            if self.classes.ground_class_trace.is_some() {
                self.classes.ground_trace_tainted = true;
            }
            let dict = self.coerce_dict_if_needed(g, c, dict.clone());
            return Outcome::Solved(dict);
        }
        let cache_state =
            match self.begin_entail_cache(c, (&module, &name), givens, chain.len(), start_depth) {
                EntailCacheBegin::Hit(outcome) => return outcome,
                EntailCacheBegin::Miss(state) => state,
            };
        let outcome = match self.improve_by_atomic_givens(c, (&module, &name), &args, givens, chain)
        {
            super::solve_support::AtomicFdResult::Conflict(paths) => {
                Outcome::Conflict(c.clone(), paths, false)
            }
            super::solve_support::AtomicFdResult::Improved(outcome) => outcome,
            super::solve_support::AtomicFdResult::None => {
                if let Some(prim) = which(&RECORD_CLASSES, &module, &name) {
                    self.primitive(c, prim, &args, givens, chain)
                } else if lang::is(Lang::Detached, &module, &name) {
                    self.detached(c, &args, &givens.atomic, Lang::Detached)
                } else if lang::is(Lang::NoControl, &module, &name) {
                    self.detached(c, &args, &givens.atomic, Lang::NoControl)
                } else if let Some(own) = Self::is_ownership_class(&module, &name) {
                    self.solve_ownership(c, &args, &givens.atomic, own)
                } else if let Some(class) = capability_class(&module, &name) {
                    self.solve_capability(c, &args, &givens.atomic, class)
                } else if (Self::structural(&module, &name) || is_default_structural)
                    && matches!(args.first(), Some(Type::Record(_) | Type::Tuple(_)))
                {
                    self.solve_structural(
                        c,
                        (&module, &name),
                        &args,
                        givens,
                        chain,
                        is_default_structural,
                    )
                } else {
                    self.by_instance(c, (&module, &name), &args, givens, chain)
                }
            }
        };
        if let Some(state) = cache_state {
            self.finish_entail_cache(c, (&module, &name), state, start_depth, &outcome);
        }
        outcome
    }

    /// Discharges a wanted quantified constraint `forall ᾱ. P̄ => H` by
    /// skolemizing `ᾱ` at a nested unification level, adding `P̄[ᾱ]` bound to
    /// fresh `$qN` dictionary parameters to `givens`, solving `H[ᾱ]`, and
    /// wrapping the resulting dictionary in `Dict::Lambda` (eta-contracting
    /// `λq. f q` to `f` when `f` is independent of `q`).
    fn entail_quantified(
        &mut self,
        c: &Type,
        givens: &ClosedGivens,
        chain: &mut Vec<Type>,
    ) -> Outcome {
        let Type::Forall {
            vars,
            constraints,
            body,
        } = c
        else {
            return Outcome::Solved(Dict::Error);
        };
        if matches!(body.as_ref(), Type::Error | Type::Forall { .. })
            || c.contains(&mut |t| *t == Type::Error)
        {
            return Outcome::Solved(Dict::Error);
        }
        self.store.level += 1;
        let rigid_mark = self.cx.regions.rigid_kinds.len();
        let subst: Vec<(String, Type)> = vars
            .iter()
            .map(|v| {
                let skolem = self.store.skolem(&v.name);
                if let Type::Skolem(id) = &skolem {
                    self.cx.regions.rigid_kinds.push((*id, v.kind.clone()));
                }
                (v.name.clone(), skolem)
            })
            .collect();
        let skolem_types: Vec<Type> = subst.iter().map(|(_, t)| t.clone()).collect();
        let mut used_names = closure::collect_given_names(givens);
        let mut extra = Vec::new();
        let mut lambda_params = Vec::new();
        let mut next_q = 0usize;
        for premise in constraints {
            let p = self.canon(&premise.substitute(&subst));
            if passes_dictionary(&p) {
                let param = loop {
                    let candidate = format!("$q{next_q}");
                    next_q += 1;
                    if used_names.insert(candidate.clone()) {
                        break candidate;
                    }
                };
                lambda_params.push(param.clone());
                extra.push((p, Dict::Given(param)));
            } else {
                let p_name = self.show_exact(&p);
                extra.push((p, Dict::Given(p_name)));
            }
        }
        for implicit in super::ownership::binder_implicit_constraints(vars, &skolem_types) {
            let p = self.canon(&implicit);
            let p_name = self.show_exact(&p);
            extra.push((p, Dict::Given(p_name)));
        }
        let inner_givens = self.extend_closure(givens, &extra);
        let goal = self.canon(&body.substitute(&subst));
        let outcome = self.entail(&goal, &inner_givens, chain);
        self.cx.regions.rigid_kinds.truncate(rigid_mark);
        self.store.level -= 1;
        match outcome {
            Outcome::Solved(dict) => {
                if lambda_params.is_empty() {
                    Outcome::Solved(dict)
                } else {
                    Outcome::Solved(wrap_quant_lambda(lambda_params, dict))
                }
            }
            other => other,
        }
    }
}

/// Wraps `body` in `Dict::Lambda { params, body }`, eta-contracting
/// `Dict::Apply { func, args }` to `func` when `args` are exactly `params` in
/// order and `func` does not capture any of `params`.
fn wrap_quant_lambda(params: Vec<String>, body: Dict) -> Dict {
    fn mentions_any(dict: &Dict, names: &[String]) -> bool {
        match dict {
            Dict::Given(n) => names.iter().any(|p| p == n),
            Dict::Super { dict, .. } => mentions_any(dict, names),
            Dict::Lambda { params, body } => {
                let free: Vec<String> = names
                    .iter()
                    .filter(|n| !params.contains(n))
                    .cloned()
                    .collect();
                !free.is_empty() && mentions_any(body, &free)
            }
            Dict::Apply { func, args } => {
                mentions_any(func, names) || args.iter().any(|a| mentions_any(a, names))
            }
            Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
                args.iter().any(|a| mentions_any(a, names))
            }
            Dict::Value { .. }
            | Dict::Opened { .. }
            | Dict::Field(_)
            | Dict::Primitive { .. }
            | Dict::Site { .. }
            | Dict::Error => false,
        }
    }

    if let Dict::Apply { func, args } = &body
        && args.len() == params.len()
        && args
            .iter()
            .zip(&params)
            .all(|(arg, param)| matches!(arg, Dict::Given(name) if name == param))
        && !mentions_any(func, &params)
    {
        return (**func).clone();
    }
    Dict::Lambda {
        params,
        body: Box::new(body),
    }
}
