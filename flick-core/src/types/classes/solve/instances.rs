//! Instance and quantified-superclass resolution with strict overlap checking.

use std::collections::HashSet;

use super::canon::is_held;
use super::{ClosedGivens, EvidenceTrust, Outcome, QuantGiven, QuantStep};
use crate::diagnostics::codes;
use crate::types::Checker;
use crate::types::classes::matching::{Match, Subst};
use crate::types::classes::solve_fundep::{FdAnalysis, FdImprovement};
use crate::types::classes::{Dict, split, vars};
use crate::types::env::Instance;
use crate::types::ty::Type;

/// The evidence `by_instance` settles on before it recurses into it.
enum Choice<'a> {
    Done(Outcome),
    Quant(&'a QuantGiven, Subst),
    Instance(&'a Instance, Subst),
    /// No unique match: the dependencies' improvements may still settle the
    /// constraint; otherwise it is stuck when a candidate is unknown.
    Improve(Vec<FdImprovement<'a>>, bool),
}

impl Checker<'_> {
    pub(in crate::types::classes) fn structural_quant_conflict(
        &mut self,
        c: &Type,
        class: (&str, &str),
        args: &[Type],
        givens: &ClosedGivens,
    ) -> Option<Outcome> {
        if givens.quant.is_empty() {
            return None;
        }
        let signs = self.class_variances(class.0, class.1, args.len());
        let mut paths = Vec::new();
        let mut held = false;
        let mut unknown = false;
        for q in &givens.quant {
            if split(&q.head).is_none_or(|(k, _)| k != class) {
                continue;
            }
            let mut subst = Subst::new();
            match self.match_head_variance_with_signs(&signs, &q.vars, &q.head, args, &mut subst) {
                Match::Yes => {
                    held |= is_held(&q.base);
                    paths.push(format!("quantified constraint `{}`", self.show_quant(q)));
                }
                Match::Unknown => unknown = true,
                Match::No => {}
            }
        }
        if !paths.is_empty() {
            // An ordinary given takes precedence over both quantified givens
            // and structural instances; wait if one could still match once
            // unknowns resolve.
            if givens
                .atomic
                .iter()
                .any(|(g, _)| self.given_serves(c, g) == Match::Unknown)
            {
                return Some(Outcome::Stuck);
            }
            paths.push(format!("built-in structural instance `{}`", self.show(c)));
            return Some(Outcome::Conflict(c.clone(), paths, held));
        }
        if unknown {
            return Some(Outcome::Stuck);
        }
        None
    }

    pub(super) fn by_instance(
        &mut self,
        c: &Type,
        class: (&str, &str),
        args: &[Type],
        givens: &ClosedGivens,
        chain: &mut Vec<Type>,
    ) -> Outcome {
        // Every level of a derivation holds this frame, so matching, the
        // functional dependencies and coercion run in helpers and this
        // frame only dispatches.
        let instances = self.class_instances(class);
        match self.choose_evidence(c, class, args, givens, &instances) {
            Choice::Done(outcome) => outcome,
            Choice::Quant(q, subst) => {
                let mut out = self.by_quant_premises(q, &subst, givens, chain);
                self.coerce_outcome(&q.head, &subst, c, &mut out);
                out
            }
            Choice::Instance(instance, subst) => {
                let mut out = self.by_context(instance, &subst, givens, chain);
                self.coerce_outcome(&instance.head, &subst, c, &mut out);
                out
            }
            Choice::Improve(improvements, unknown) => {
                match self.apply_fd_improvements(c, args, &improvements, givens, chain) {
                    Some(outcome) => outcome,
                    None => self.stuck_or_missing(c, givens, unknown),
                }
            }
        }
    }

    #[inline(never)]
    fn class_instances(&self, class: (&str, &str)) -> Vec<Instance> {
        let excluding = self.classes.excluding.clone();
        self.env
            .instances()
            .filter(|i| {
                split(&i.head).is_some_and(|(k, _)| k == class)
                    && !excluding
                        .as_ref()
                        .is_some_and(|(m, n)| m == &i.module && n == &i.name)
            })
            .cloned()
            .collect()
    }

    #[inline(never)]
    fn choose_evidence<'a>(
        &mut self,
        c: &Type,
        class: (&str, &str),
        args: &[Type],
        givens: &'a ClosedGivens,
        instances: &'a [Instance],
    ) -> Choice<'a> {
        let signs = self.class_variances(class.0, class.1, args.len());
        let mut unknown = false;
        let mut quant_matched: Vec<(&QuantGiven, Subst)> = Vec::new();
        for q in &givens.quant {
            if split(&q.head).is_none_or(|(k, _)| k != class) {
                continue;
            }
            let mut subst = Subst::new();
            match self.match_head_variance_with_signs(&signs, &q.vars, &q.head, args, &mut subst) {
                Match::Yes => quant_matched.push((q, subst)),
                Match::Unknown => unknown = true,
                Match::No => {}
            }
        }
        let mut inst_matched: Vec<(&Instance, Subst)> = Vec::new();
        for instance in instances {
            let mut subst = Subst::new();
            match self.match_head_variance_with_signs(
                &signs,
                &instance.vars,
                &instance.head,
                args,
                &mut subst,
            ) {
                Match::Yes => inst_matched.push((instance, subst)),
                Match::Unknown => unknown = true,
                Match::No => {}
            }
        }
        // When a single direct quantified constraint matches alongside derived
        // superclass projections (e.g. `forall a. Eq a => Eq (f a)` alongside
        // `Eq (f a)` projected from `forall a. Ord a => Ord (f a)`), the direct
        // constraint subsumes any derived projection whose instantiated
        // premises entail the direct constraint's premises.
        self.collapse_subsumed_quant_matches(&mut quant_matched);
        // Strict coherence: reject (a) >=2 distinct non-equivalent or
        // explicit-dictionary quantified givens matching the same head AND
        // (b) a quantified given overlapping a matching global instance (`FLICK-C003`).
        if quant_matched.len() > 1 || (quant_matched.len() == 1 && !inst_matched.is_empty()) {
            return Choice::Done(self.quant_conflict_outcome(c, &quant_matched, &inst_matched));
        }
        // Equality-based functional-dependency coherence across all quantified
        // givens and global instances together before committing any match or
        // type refinement.
        let fd_improvements = match self.analyze_fundeps(givens, instances, class, args) {
            FdAnalysis::Conflict {
                paths,
                globals_only,
                global_names,
                held,
            } => {
                return Choice::Done(self.fd_conflict_outcome(
                    c,
                    paths,
                    globals_only,
                    &global_names,
                    held,
                ));
            }
            FdAnalysis::Ok {
                improvements,
                unknown: fd_unknown,
            } => {
                unknown |= fd_unknown;
                improvements
            }
        };
        // Only commit when a unique evidence path matches and no other candidate
        // is still `Unknown`, so refining a metavariable can never silently
        // switch the chosen dictionary.
        if quant_matched.len() == 1 && !unknown {
            let (q, subst) = quant_matched.swap_remove(0);
            return Choice::Quant(q, subst);
        }
        if inst_matched.len() == 1 && !unknown {
            let (instance, subst) = inst_matched.swap_remove(0);
            return Choice::Instance(instance, subst);
        }
        if inst_matched.len() > 1 {
            if self.already_reported_overlap(&inst_matched) {
                return Choice::Done(Outcome::Solved(Dict::Error));
            }
            unknown = true;
        }
        Choice::Improve(fd_improvements, unknown)
    }

    #[inline(never)]
    fn stuck_or_missing(&mut self, c: &Type, givens: &ClosedGivens, mut unknown: bool) -> Outcome {
        // an assumption may still apply once the unknown types are known
        unknown |= givens
            .atomic
            .iter()
            .any(|(g, _)| self.given_serves(c, g) == Match::Unknown);
        if unknown {
            Outcome::Stuck
        } else {
            Outcome::Missing(c.clone(), None)
        }
    }

    fn quant_conflict_outcome(
        &self,
        c: &Type,
        quant_matched: &[(&QuantGiven, Subst)],
        inst_matched: &[(&Instance, Subst)],
    ) -> Outcome {
        let show_origin = quant_matched
            .iter()
            .any(|(q, _)| q.trust != EvidenceTrust::Coherent)
            || {
                let mut seen = HashSet::new();
                quant_matched
                    .iter()
                    .any(|(q, _)| !seen.insert(self.show_quant(q)))
            };
        let mut paths: Vec<String> = quant_matched
            .iter()
            .map(|(q, _)| {
                if show_origin {
                    self.show_quant_conflict_path(q)
                } else {
                    format!("quantified constraint `{}`", self.show_quant(q))
                }
            })
            .collect();
        paths.extend(
            inst_matched
                .iter()
                .map(|(i, _)| format!("instance `{}`", i.name)),
        );
        paths.sort();
        paths.dedup();
        let held = quant_matched.iter().any(|(q, _)| is_held(&q.base));
        Outcome::Conflict(c.clone(), paths, held)
    }

    fn fd_conflict_outcome(
        &self,
        c: &Type,
        paths: Vec<String>,
        globals_only: bool,
        global_names: &[String],
        held: bool,
    ) -> Outcome {
        if globals_only
            && global_names.iter().any(|name| {
                self.diagnostics.iter().any(|d| {
                    (d.code == codes::C003 || d.code == codes::C004) && d.message.contains(name)
                })
            })
        {
            return Outcome::Solved(Dict::Error);
        }
        Outcome::Conflict(c.clone(), paths, held)
    }

    fn already_reported_overlap(&self, inst_matched: &[(&Instance, Subst)]) -> bool {
        // Two sibling imported instances can both match only after
        // `imported_conflicts` has already reported `FLICK-C003`; avoid
        // cascading a misleading `FLICK-C002` at every call site.
        inst_matched.iter().any(|(instance, _)| {
            self.diagnostics
                .iter()
                .any(|d| d.code == codes::C003 && d.message.contains(&instance.name))
        })
    }

    fn collapse_subsumed_quant_matches(&mut self, quant_matched: &mut Vec<(&QuantGiven, Subst)>) {
        if quant_matched.len() <= 1 {
            return;
        }
        // Only coherent quantified evidence may collapse by subsumption (#1976 QCoherent).
        if quant_matched
            .iter()
            .any(|(q, _)| q.trust != EvidenceTrust::Coherent)
        {
            return;
        }
        let direct_indices: Vec<usize> = quant_matched
            .iter()
            .enumerate()
            .filter_map(|(i, (q, _))| {
                (!q.steps.iter().any(|s| matches!(s, QuantStep::Super(_)))).then_some(i)
            })
            .collect();
        let [direct_idx] = direct_indices[..] else {
            return;
        };
        let (direct_q, direct_subst) = &quant_matched[direct_idx];
        let direct_premises: Vec<Type> = direct_q
            .premises
            .iter()
            .map(|p| self.canon(&p.substitute(direct_subst)))
            .collect();
        let all_subsumed = quant_matched
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != direct_idx)
            .all(|(_, (other_q, other_subst))| {
                let other_premises: Vec<Type> = other_q
                    .premises
                    .iter()
                    .map(|p| self.canon(&p.substitute(other_subst)))
                    .collect();
                let premise_closure = self.closure(&other_premises);
                direct_premises.iter().all(|dp| {
                    premise_closure
                        .atomic
                        .iter()
                        .any(|(g, _)| g == dp || self.given_serves(dp, g) == Match::Yes)
                })
            });
        if all_subsumed {
            *quant_matched = vec![quant_matched.swap_remove(direct_idx)];
        }
    }

    fn by_quant_premises(
        &mut self,
        q: &QuantGiven,
        subst: &Subst,
        givens: &ClosedGivens,
        chain: &mut Vec<Type>,
    ) -> Outcome {
        let mut full_subst = subst.clone();
        let premise_vars: Vec<String> = q.premises.iter().flat_map(vars).collect();
        let mut unbound_fd = Vec::new();
        for binder in &q.vars {
            if premise_vars.contains(&binder.name)
                && !full_subst.iter().any(|(n, _)| *n == binder.name)
            {
                unbound_fd.push(binder);
            }
        }
        if !unbound_fd.is_empty() {
            // Only allow unbound premise variables if they are FD-determined
            // from the variables bound by the head.
            let mut covered: HashSet<String> = full_subst.iter().map(|(n, _)| n.clone()).collect();
            let rules = self.coverage_rules(&q.premises);
            loop {
                let mut changed = false;
                for (from, to) in &rules {
                    if from.iter().all(|v| covered.contains(v)) {
                        for v in to {
                            if covered.insert(v.clone()) {
                                changed = true;
                            }
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            for binder in unbound_fd {
                if !covered.contains(&binder.name) {
                    return Outcome::Stuck;
                }
                full_subst.push((binder.name.clone(), self.store.fresh_of(&binder.kind)));
            }
        }
        let mut premises: Vec<(Type, Option<Dict>)> = q
            .premises
            .iter()
            .map(|p| (p.substitute(&full_subst), None))
            .collect();
        loop {
            let mut progress = false;
            let mut stuck = false;
            for (premise, dict) in &mut premises {
                if dict.is_some() {
                    continue;
                }
                let c = self.canon(premise);
                progress |= c != *premise;
                *premise = c;
                match self.entail(premise, givens, chain) {
                    Outcome::Solved(solved) => {
                        *dict = Some(solved);
                        progress = true;
                    }
                    Outcome::Stuck => stuck = true,
                    other => return other,
                }
            }
            if !stuck {
                let dicts: Vec<Dict> = premises.into_iter().filter_map(|(_, d)| d).collect();
                let mut result = q.base.clone();
                for step in &q.steps {
                    match step {
                        QuantStep::Apply(indices) => {
                            let args: Vec<Dict> =
                                indices.iter().map(|&idx| dicts[idx].clone()).collect();
                            result = Dict::Apply {
                                func: Box::new(result),
                                args,
                            };
                        }
                        QuantStep::Super(class) => {
                            result = Dict::Super {
                                dict: Box::new(result),
                                class: class.clone(),
                            };
                        }
                    }
                }
                #[cfg(not(target_arch = "wasm32"))]
                if self.classes.stats.enabled {
                    self.classes.stats.quant_applications =
                        self.classes.stats.quant_applications.saturating_add(1);
                }
                return Outcome::Solved(result);
            }
            progress |= premises
                .iter()
                .any(|(premise, dict)| dict.is_none() && self.canon(premise) != *premise);
            if !progress {
                return Outcome::Stuck;
            }
        }
    }

    fn by_context(
        &mut self,
        instance: &Instance,
        subst: &Subst,
        givens: &ClosedGivens,
        chain: &mut Vec<Type>,
    ) -> Outcome {
        let mut contexts: Vec<(Type, Option<Dict>)> = instance
            .context
            .iter()
            .map(|context| (context.substitute(subst), None))
            .collect();
        loop {
            let mut progress = false;
            let mut stuck = false;
            for (context, dict) in &mut contexts {
                if dict.is_some() {
                    continue;
                }
                let c = self.canon(context);
                progress |= c != *context;
                *context = c;
                match self.entail(context, givens, chain) {
                    Outcome::Solved(solved) => {
                        *dict = Some(solved);
                        progress = true;
                    }
                    Outcome::Stuck => stuck = true,
                    other => return other,
                }
            }
            if !stuck {
                #[cfg(not(target_arch = "wasm32"))]
                if self.classes.stats.enabled {
                    self.classes.stats.instance_resolutions =
                        self.classes.stats.instance_resolutions.saturating_add(1);
                }
                return Outcome::Solved(Dict::Instance {
                    module: instance.module.clone(),
                    name: instance.name.clone(),
                    args: contexts.into_iter().filter_map(|(_, dict)| dict).collect(),
                });
            }
            progress |= contexts
                .iter()
                .any(|(context, dict)| dict.is_none() && self.canon(context) != *context);
            if !progress {
                return Outcome::Stuck;
            }
        }
    }
}
