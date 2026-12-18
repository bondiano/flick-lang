//! Superclass closure of assumptions in scope, including transitive expansion,
//! hygienic alpha/premise canonicalization, and coherence-gated diamond
//! deduplication of quantified superclasses.

use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::cache::ClosureProbe;
use super::canon::{
    EvidenceTrust, QuantEvidenceKey, QuantObligation, canonicalize_quant_rule, evidence_trust,
    freshen_quant_vars, is_direct_quant_evidence, rename_quant_type,
};
use super::{ClosedGivens, QuantGiven, QuantStep};
use crate::types::Checker;
use crate::types::classes::{Dict, split, super_slot};
use crate::types::gadt::branch::as_field_given;
use crate::types::passes_dictionary;
use crate::types::ty::{Binder, Type};

struct ClosureState {
    seen_atomic: HashSet<Type>,
    /// Tracks `(constraint, dict)` pairs already expanded for explicit
    /// dictionaries so multi-hop explicit diamonds (`Both -> Left/Right -> Base`)
    /// retain distinct quantified evidence paths without duplicating `out.atomic`.
    seen_explicit_atomic: HashMap<Type, Vec<Dict>>,
    /// Indexes `out.quant` positions by logical [`QuantObligation`], keeping
    /// obligation fingerprints strictly separate from executable evidence keys.
    seen_quant: HashMap<QuantObligation, Vec<usize>>,
    path: Vec<(String, String)>,
}

impl ClosureState {
    fn new() -> Self {
        Self {
            seen_atomic: HashSet::new(),
            seen_explicit_atomic: HashMap::new(),
            seen_quant: HashMap::new(),
            path: Vec::new(),
        }
    }

    fn from_closed(base: &ClosedGivens) -> Self {
        let seen_atomic = base.atomic.iter().map(|(t, _)| t.clone()).collect();
        let mut seen_explicit_atomic: HashMap<Type, Vec<Dict>> = HashMap::new();
        for (t, d) in &base.atomic {
            if evidence_trust(d) == EvidenceTrust::Explicit {
                seen_explicit_atomic
                    .entry(t.clone())
                    .or_default()
                    .push(d.clone());
            }
        }
        let mut seen_quant: HashMap<QuantObligation, Vec<usize>> = HashMap::new();
        for (idx, q) in base.quant.iter().enumerate() {
            seen_quant
                .entry(q.obligation.clone())
                .or_default()
                .push(idx);
        }
        Self {
            seen_atomic,
            seen_explicit_atomic,
            seen_quant,
            path: Vec::new(),
        }
    }
}

impl Checker<'_> {
    /// The assumptions with their superclasses, transitively.
    pub fn closure(&self, givens: &[Type]) -> ClosedGivens {
        (*self.closure_cached(givens)).clone()
    }

    /// Cached superclass closure returning a shared [`ClosedGivens`] handle so
    /// repeated constraints in the same scope avoid rebuilding or cloning the
    /// closure.
    pub(in crate::types) fn closure_cached(&self, givens: &[Type]) -> Rc<ClosedGivens> {
        let env_gen = self.env.generation;
        match self.classes.cache.lookup_closure(
            env_gen,
            givens,
            &self.classes.local,
            &self.store.equalities,
        ) {
            ClosureProbe::Hit(hit) => hit,
            ClosureProbe::Miss(key) => {
                let built = Rc::new(self.closure_with(givens.iter().rev().map(|g| (g, None))));
                self.classes
                    .cache
                    .store_closure(env_gen, key, Rc::clone(&built));
                built
            }
            ClosureProbe::Skip => {
                Rc::new(self.closure_with(givens.iter().rev().map(|g| (g, None))))
            }
        }
    }

    /// Like [`Self::closure`], using the pre-rendered dictionary parameter
    /// name recorded when each assumption entered scope.
    pub(in crate::types) fn closure_named(&self, givens: &[(Type, String)]) -> ClosedGivens {
        self.closure_with(
            givens
                .iter()
                .rev()
                .map(|(g, name)| (g, Some(name.as_str()))),
        )
    }

    /// Extends an existing [`ClosedGivens`] with additional `(constraint, dict)`
    /// entries, preserving all existing atomic and quantified assumptions.
    pub(super) fn extend_closure(
        &self,
        base: &ClosedGivens,
        extra: &[(Type, Dict)],
    ) -> ClosedGivens {
        let mut out = ClosedGivens {
            atomic: base.atomic.clone(),
            quant: base.quant.clone(),
            context_cache: OnceCell::new(),
        };
        let mut state = ClosureState::from_closed(&out);
        for (constraint, dict) in extra {
            Self::visit_given(
                self,
                self.canon(constraint),
                dict.clone(),
                &mut state,
                &mut out,
            );
        }
        out
    }

    fn visit_given(
        checker: &Checker<'_>,
        g: Type,
        dict: Dict,
        state: &mut ClosureState,
        out: &mut ClosedGivens,
    ) {
        if let Type::Forall {
            vars,
            constraints,
            body,
        } = g
        {
            if matches!(body.as_ref(), Type::Forall { .. } | Type::Error) {
                return;
            }
            let pass_indices: Vec<usize> = constraints
                .iter()
                .enumerate()
                .filter_map(|(idx, p)| passes_dictionary(p).then_some(idx))
                .collect();
            let steps = if pass_indices.is_empty() {
                Vec::new()
            } else {
                vec![QuantStep::Apply(pass_indices)]
            };
            let mut quant_path = state.path.clone();
            checker.expand_quant(
                &vars,
                &constraints,
                &body,
                &dict,
                &steps,
                &mut quant_path,
                &mut state.seen_quant,
                &mut out.quant,
            );
            return;
        }
        let is_explicit = evidence_trust(&dict) == EvidenceTrust::Explicit;
        let fresh_atomic = state.seen_atomic.insert(g.clone());
        if !fresh_atomic {
            if !is_explicit {
                return;
            }
            let seen_dicts = state.seen_explicit_atomic.entry(g.clone()).or_default();
            if seen_dicts.contains(&dict) {
                return;
            }
            seen_dicts.push(dict.clone());
        } else if is_explicit {
            state
                .seen_explicit_atomic
                .entry(g.clone())
                .or_default()
                .push(dict.clone());
        }
        let Some(((module, name), _)) = split(&g) else {
            if fresh_atomic {
                out.atomic.push((g, dict));
            }
            return;
        };
        if state.path.iter().any(|(m, n)| m == module && n == name) {
            return;
        }
        state.path.push((module.to_owned(), name.to_owned()));
        let supers = checker.supers_of(&g);
        if fresh_atomic {
            out.atomic.push((g, dict.clone()));
        }
        for (i, s) in supers.iter().enumerate().rev() {
            let class = super_slot(&supers, i);
            let s = checker.canon(s);
            let slot_dict = Dict::Super {
                dict: Box::new(dict.clone()),
                class,
            };
            Self::visit_given(checker, s, slot_dict, state, out);
        }
        state.path.pop();
    }

    fn closure_with<'a>(
        &self,
        givens: impl Iterator<Item = (&'a Type, Option<&'a str>)>,
    ) -> ClosedGivens {
        let mut out = ClosedGivens::default();
        let mut state = ClosureState::new();
        for (g, name) in givens {
            if let Some((local, c)) = as_field_given(g) {
                let c = self.canon(c);
                Self::visit_given(self, c, Dict::Field(local.to_owned()), &mut state, &mut out);
                continue;
            }
            let recorded = || {
                let mut named = self.classes.given_names.iter().rev();
                named.find(|(t, _)| t == g).map(|(_, n)| n.clone())
            };
            let g = self.canon(g);
            let shown = name.map_or_else(
                || recorded().unwrap_or_else(|| self.show_exact(&g)),
                str::to_owned,
            );
            Self::visit_given(self, g, Dict::Given(shown), &mut state, &mut out);
        }
        for (constraint, dict) in self.classes.local.iter().rev() {
            Self::visit_given(
                self,
                self.canon(constraint),
                dict.clone(),
                &mut state,
                &mut out,
            );
        }
        #[cfg(not(target_arch = "wasm32"))]
        self.classes.stats.record_closure(!out.quant.is_empty());
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn expand_quant(
        &self,
        vars: &[Binder],
        written_premises: &[Type],
        head: &Type,
        base: &Dict,
        written_steps: &[QuantStep],
        path: &mut Vec<(String, String)>,
        seen_quant: &mut HashMap<QuantObligation, Vec<usize>>,
        out: &mut Vec<QuantGiven>,
    ) {
        if !record_quant_given(
            vars,
            written_premises,
            head,
            base,
            written_steps,
            seen_quant,
            out,
        ) {
            return;
        }

        let Some(((module, name), _)) = split(head) else {
            return;
        };
        if path.iter().any(|(m, n)| m == module && n == name) {
            return;
        }
        path.push((module.to_owned(), name.to_owned()));
        let supers = self.supers_of(head);
        for (i, sup) in supers.iter().enumerate() {
            let slot = super_slot(&supers, i);
            let sup = self.canon(sup);
            if let Type::Forall {
                vars: inner_vars,
                constraints: inner_premises,
                body: inner_body,
            } = sup
            {
                if matches!(inner_body.as_ref(), Type::Forall { .. } | Type::Error) {
                    continue;
                }
                let (renamed_vars, rename_map) = freshen_quant_vars(
                    vars,
                    written_premises,
                    head,
                    &inner_vars,
                    &inner_premises,
                    &inner_body,
                );
                let renamed_premises: Vec<Type> = inner_premises
                    .iter()
                    .map(|p| rename_quant_type(p, &rename_map))
                    .collect();
                let renamed_body = rename_quant_type(&inner_body, &rename_map);
                let mut next_vars = vars.to_vec();
                next_vars.extend(renamed_vars);
                let offset = written_premises.len();
                let mut next_premises = written_premises.to_vec();
                next_premises.extend(renamed_premises);
                let inner_pass: Vec<usize> = (offset..next_premises.len())
                    .filter(|&idx| passes_dictionary(&next_premises[idx]))
                    .collect();
                let mut next_steps = written_steps.to_vec();
                next_steps.push(QuantStep::Super(slot));
                if !inner_pass.is_empty() {
                    next_steps.push(QuantStep::Apply(inner_pass));
                }
                self.expand_quant(
                    &next_vars,
                    &next_premises,
                    &renamed_body,
                    base,
                    &next_steps,
                    path,
                    seen_quant,
                    out,
                );
            } else {
                let mut next_steps = written_steps.to_vec();
                next_steps.push(QuantStep::Super(slot));
                self.expand_quant(
                    vars,
                    written_premises,
                    &sup,
                    base,
                    &next_steps,
                    path,
                    seen_quant,
                    out,
                );
            }
        }
        path.pop();
    }
}

/// Canonicalizes and records a quantified given under strict obligation-vs-evidence
/// separation. Returns `true` when transitive superclasses should be expanded.
fn record_quant_given(
    vars: &[Binder],
    written_premises: &[Type],
    head: &Type,
    base: &Dict,
    written_steps: &[QuantStep],
    seen_quant: &mut HashMap<QuantObligation, Vec<usize>>,
    out: &mut Vec<QuantGiven>,
) -> bool {
    let canon = canonicalize_quant_rule(vars, written_premises, head);
    let canon_premises: Vec<Type> = canon
        .canon_to_orig
        .iter()
        .map(|&orig_idx| written_premises[orig_idx].clone())
        .collect();
    let remapped_steps: Vec<QuantStep> = written_steps
        .iter()
        .map(|step| match step {
            QuantStep::Apply(indices) => QuantStep::Apply(
                indices
                    .iter()
                    .map(|&orig_idx| canon.orig_to_canon[orig_idx])
                    .collect(),
            ),
            QuantStep::Super(class) => QuantStep::Super(class.clone()),
        })
        .collect();
    let trust = evidence_trust(base);
    let candidate_key = QuantEvidenceKey {
        base,
        steps: &remapped_steps,
        premise_perm: &canon.canon_to_orig,
    };

    let bucket = seen_quant.entry(canon.obligation.clone()).or_default();
    if bucket.iter().any(|&idx| {
        let existing = &out[idx];
        QuantEvidenceKey {
            base: &existing.base,
            steps: &existing.steps,
            premise_perm: &existing.premise_perm,
        } == candidate_key
    }) {
        return false;
    }
    if !bucket.is_empty()
        && trust == EvidenceTrust::Coherent
        && bucket
            .iter()
            .all(|&idx| out[idx].trust == EvidenceTrust::Coherent)
    {
        let rep_idx = bucket[0];
        if is_direct_quant_evidence(base, &remapped_steps)
            && !is_direct_quant_evidence(&out[rep_idx].base, &out[rep_idx].steps)
        {
            out[rep_idx] = QuantGiven {
                vars: vars.to_vec(),
                premises: canon_premises,
                head: head.clone(),
                base: base.clone(),
                steps: remapped_steps,
                premise_perm: canon.canon_to_orig,
                obligation: canon.obligation,
                trust,
            };
        }
        return false;
    }
    let new_idx = out.len();
    out.push(QuantGiven {
        vars: vars.to_vec(),
        premises: canon_premises,
        head: head.clone(),
        base: base.clone(),
        steps: remapped_steps,
        premise_perm: canon.canon_to_orig,
        obligation: canon.obligation,
        trust,
    });
    bucket.push(new_idx);
    true
}

/// All `Dict::Given` names referenced anywhere in `givens`, used to pick fresh
/// `$qN` parameter names for nested quantified constraints.
pub(super) fn collect_given_names(givens: &ClosedGivens) -> HashSet<String> {
    fn walk(dict: &Dict, out: &mut HashSet<String>) {
        match dict {
            Dict::Given(name) => {
                out.insert(name.clone());
            }
            Dict::Super { dict, .. } => walk(dict, out),
            Dict::Lambda { params, body } => {
                for p in params {
                    out.insert(p.clone());
                }
                walk(body, out);
            }
            Dict::Apply { func, args } => {
                walk(func, out);
                for a in args {
                    walk(a, out);
                }
            }
            Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
                for a in args {
                    walk(a, out);
                }
            }
            Dict::Value { .. }
            | Dict::Opened { .. }
            | Dict::Field(_)
            | Dict::Primitive { .. }
            | Dict::Site { .. }
            | Dict::Error => {}
        }
    }

    let mut out = HashSet::new();
    for (_, dict) in &givens.atomic {
        walk(dict, &mut out);
    }
    for q in &givens.quant {
        walk(&q.base, &mut out);
    }
    out
}
