//! Superclass closure of assumptions in scope, including transitive expansion
//! and diamond deduplication of quantified superclasses.

use std::cell::OnceCell;
use std::collections::HashSet;
use std::rc::Rc;

use super::cache::ClosureProbe;
use super::{ClosedGivens, QuantGiven, QuantStep};
use crate::types::Checker;
use crate::types::classes::{Dict, split, super_slot, vars};
use crate::types::gadt::branch::as_field_given;
use crate::types::passes_dictionary;
use crate::types::ty::{Binder, Type};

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
        let mut seen_atomic: HashSet<Type> = out.atomic.iter().map(|(t, _)| t.clone()).collect();
        let mut seen_quant: HashSet<Type> = out.quant.iter().map(|q| q.canonical.clone()).collect();
        let mut path = Vec::new();
        for (constraint, dict) in extra {
            Self::visit_given(
                self,
                self.canon(constraint),
                dict.clone(),
                &mut path,
                &mut seen_atomic,
                &mut seen_quant,
                &mut out,
            );
        }
        out
    }

    fn visit_given(
        checker: &Checker<'_>,
        g: Type,
        dict: Dict,
        path: &mut Vec<(String, String)>,
        seen_atomic: &mut HashSet<Type>,
        seen_quant: &mut HashSet<Type>,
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
            let mut quant_path = path.clone();
            checker.expand_quant(
                &vars,
                &constraints,
                &body,
                &dict,
                &steps,
                &mut quant_path,
                seen_quant,
                &mut out.quant,
            );
            return;
        }
        if !seen_atomic.insert(g.clone()) {
            return;
        }
        let Some(((module, name), _)) = split(&g) else {
            out.atomic.push((g, dict));
            return;
        };
        if path.iter().any(|(m, n)| m == module && n == name) {
            return;
        }
        path.push((module.to_owned(), name.to_owned()));
        let supers = checker.supers_of(&g);
        let index = out.atomic.len();
        out.atomic.push((g, dict));
        for (i, s) in supers.iter().enumerate().rev() {
            let class = super_slot(&supers, i);
            let s = checker.canon(s);
            let slot_dict = Dict::Super {
                dict: Box::new(out.atomic[index].1.clone()),
                class,
            };
            Self::visit_given(checker, s, slot_dict, path, seen_atomic, seen_quant, out);
        }
        path.pop();
    }

    fn closure_with<'a>(
        &self,
        givens: impl Iterator<Item = (&'a Type, Option<&'a str>)>,
    ) -> ClosedGivens {
        let mut out = ClosedGivens::default();
        let mut seen_atomic = HashSet::new();
        let mut seen_quant = HashSet::new();
        let mut path = Vec::new();
        for (g, name) in givens {
            if let Some((local, c)) = as_field_given(g) {
                let c = self.canon(c);
                Self::visit_given(
                    self,
                    c,
                    Dict::Field(local.to_owned()),
                    &mut path,
                    &mut seen_atomic,
                    &mut seen_quant,
                    &mut out,
                );
                continue;
            }
            let g = self.canon(g);
            let shown = name.map_or_else(|| self.show_exact(&g), str::to_owned);
            Self::visit_given(
                self,
                g,
                Dict::Given(shown),
                &mut path,
                &mut seen_atomic,
                &mut seen_quant,
                &mut out,
            );
        }
        for (constraint, dict) in self.classes.local.iter().rev() {
            Self::visit_given(
                self,
                self.canon(constraint),
                dict.clone(),
                &mut path,
                &mut seen_atomic,
                &mut seen_quant,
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
        premises: &[Type],
        head: &Type,
        base: &Dict,
        steps: &[QuantStep],
        path: &mut Vec<(String, String)>,
        seen_quant: &mut HashSet<Type>,
        out: &mut Vec<QuantGiven>,
    ) {
        let canonical = canonical_quant(vars, premises, head);
        if !seen_quant.insert(canonical.clone()) {
            return;
        }
        out.push(QuantGiven {
            vars: vars.to_vec(),
            premises: premises.to_vec(),
            head: head.clone(),
            base: base.clone(),
            steps: steps.to_vec(),
            canonical,
        });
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
                let (renamed_vars, rename_subst) =
                    freshen_quant_vars(vars, premises, head, &inner_vars);
                let renamed_premises: Vec<Type> = inner_premises
                    .iter()
                    .map(|p| p.substitute(&rename_subst))
                    .collect();
                let renamed_body = inner_body.substitute(&rename_subst);
                let mut next_vars = vars.to_vec();
                next_vars.extend(renamed_vars);
                let offset = premises.len();
                let mut next_premises = premises.to_vec();
                next_premises.extend(renamed_premises);
                let inner_pass: Vec<usize> = (offset..next_premises.len())
                    .filter(|&idx| passes_dictionary(&next_premises[idx]))
                    .collect();
                let mut next_steps = steps.to_vec();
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
                let mut next_steps = steps.to_vec();
                next_steps.push(QuantStep::Super(slot));
                self.expand_quant(
                    vars,
                    premises,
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

/// Alpha-canonical representation of a quantified superclass for deduplicating
/// superclass diamonds.
fn canonical_quant(vars: &[Binder], premises: &[Type], head: &Type) -> Type {
    let mut order: Vec<String> = Vec::new();
    let mut record = |t: &Type| {
        t.visit(&mut |sub| {
            if let Type::Var(name) = sub
                && vars.iter().any(|b| b.name == *name)
                && !order.contains(name)
            {
                order.push(name.clone());
            }
        });
    };
    record(head);
    for p in premises {
        record(p);
    }
    for b in vars {
        if !order.contains(&b.name) {
            order.push(b.name.clone());
        }
    }
    let subst: Vec<(String, Type)> = order
        .iter()
        .enumerate()
        .map(|(i, name)| (name.clone(), Type::Var(format!("$qvar{i}"))))
        .collect();
    let canon_vars: Vec<Binder> = order
        .iter()
        .enumerate()
        .map(|(i, name)| {
            let b = vars
                .iter()
                .find(|v| v.name == *name)
                .expect("binder from vars");
            Binder::with_ownership(format!("$qvar{i}"), b.kind.clone(), b.ownership)
        })
        .collect();
    Type::Forall {
        vars: canon_vars,
        constraints: premises.iter().map(|p| p.substitute(&subst)).collect(),
        body: Box::new(head.substitute(&subst)),
    }
}

/// Renames `inner_vars` apart from `outer_vars` and any variables appearing in
/// `outer_premises` or `outer_head`.
fn freshen_quant_vars(
    outer_vars: &[Binder],
    outer_premises: &[Type],
    outer_head: &Type,
    inner_vars: &[Binder],
) -> (Vec<Binder>, Vec<(String, Type)>) {
    let mut used: HashSet<String> = outer_vars.iter().map(|b| b.name.clone()).collect();
    for t in outer_premises.iter().chain([outer_head]) {
        for v in vars(t) {
            used.insert(v);
        }
    }
    let mut renamed = Vec::with_capacity(inner_vars.len());
    let mut subst = Vec::new();
    for b in inner_vars {
        if !used.contains(&b.name) {
            used.insert(b.name.clone());
            renamed.push(b.clone());
            continue;
        }
        let mut suffix = 1usize;
        let fresh = loop {
            let candidate = format!("{}{suffix}", b.name);
            if !used.contains(&candidate) {
                break candidate;
            }
            suffix += 1;
        };
        used.insert(fresh.clone());
        subst.push((b.name.clone(), Type::Var(fresh.clone())));
        renamed.push(Binder::with_ownership(fresh, b.kind.clone(), b.ownership));
    }
    (renamed, subst)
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
