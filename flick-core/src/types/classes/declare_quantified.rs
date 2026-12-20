//! Well-formedness and Paterson-style termination checks for quantified
//! constraints `forall ᾱ. P̄ => H` (in class superclasses, instance contexts,
//! and function/method signatures).

use std::collections::HashSet;

use super::capability::capability_class;
use super::{RECORD_CLASSES, split, vars, which};
use crate::diagnostics::codes;
use crate::iface::Namespace;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::env::Instance;
use crate::types::lang::{self, Lang};
use crate::types::ty::Type;

impl Checker<'_> {
    /// Validates a quantified superclass `forall ᾱ. P̄ => H` on class `class_name`.
    pub(in crate::types) fn validate_quantified_superclass(
        &mut self,
        class_name: &str,
        superclass: &Type,
        span: Span,
    ) {
        self.validate_quantified_in(Some(class_name), superclass, span);
    }

    /// Validates a quantified constraint `forall ᾱ. P̄ => H` in an instance
    /// context, signature or GADT constructor context:
    /// - the head may not be a nested `forall`; a premise may be one of rank 2
    ///   (`FLICK-T116` beyond),
    /// - `H` must be a concrete user/standard class (not a bare variable, row
    ///   primitive, `Outlives`, `Provided`, `TypeEq`, `Detached`, `NoControl`,
    ///   `CallSite`, or sealed ownership class),
    /// - premises must satisfy Paterson-style termination (`FLICK-C007`).
    pub(in crate::types) fn validate_quantified_constraint(
        &mut self,
        constraint: &Type,
        span: Span,
    ) {
        self.validate_quantified_in(None, constraint, span);
    }

    /// Validates all quantified constraints appearing inside a converted type
    /// scheme (such as a top-level, local, or class method signature).
    pub(in crate::types) fn validate_scheme_quantified_constraints(
        &mut self,
        ty: &Type,
        span: Span,
    ) {
        let mut found = Vec::new();
        ty.visit(&mut |sub| {
            if let Type::Forall { constraints, .. } = sub {
                for c in constraints {
                    if matches!(c, Type::Forall { .. }) {
                        found.push(c.clone());
                    }
                }
            }
        });
        // a rank-2 premise is checked with the constraint it belongs to
        let nested: Vec<bool> = (found.iter())
            .map(|c| (found.iter()).any(|o| o != c && o.contains(&mut |t| t == c)))
            .collect();
        let found = found
            .into_iter()
            .zip(nested)
            .filter(|(_, n)| !n)
            .map(|(c, _)| c);
        for c in found {
            self.validate_quantified_constraint(&c, span);
        }
    }

    /// Validates the quantified constraints that constructors of the types
    /// among `decls` hold, once every class of the module is declared.
    pub(super) fn validate_held_quantified(&mut self, decls: &[&Node]) {
        let variants = decls
            .iter()
            .flat_map(|d| d.nodes())
            .filter(|n| n.kind == K::Variant);
        for variant in variants {
            let Some(name) = self.con_token(variant) else {
                continue;
            };
            let entity = self.env.entity(Namespace::Constructor, &name);
            let Some(Type::Forall { constraints, .. }) = self.env.value(&entity) else {
                continue;
            };
            let held: Vec<Type> = (constraints.iter())
                .filter(|c| matches!(c, Type::Forall { .. }))
                .cloned()
                .collect();
            let span = variant
                .nodes()
                .find(|n| n.kind == K::Context)
                .map_or_else(|| self.span(variant), |c| self.span(c));
            for c in held {
                self.validate_quantified_constraint(&c, span);
            }
        }
    }

    fn validate_quantified_in(&mut self, class_name: Option<&str>, constraint: &Type, span: Span) {
        let Type::Forall {
            constraints, body, ..
        } = constraint
        else {
            return;
        };
        if matches!(body.as_ref(), Type::Error) {
            return;
        }
        let kind_label = if class_name.is_some() {
            "quantified superclass"
        } else {
            "quantified constraint"
        };
        let owner_suffix = class_name.map_or_default(|name| format!(" on class `{name}`"));
        let of_owner = class_name.map_or_default(|name| format!(" of `{name}`"));
        if matches!(body.as_ref(), Type::Forall { .. }) {
            let shown = self.show_exact(constraint);
            self.error(
                codes::T002,
                span,
                format!("nested {kind_label} `{shown}`{owner_suffix} is not allowed"),
            );
            return;
        }
        if !self.rank_two_premises(kind_label, constraint, constraints, span) {
            return;
        }
        let Some(head) = self.quantified_head(kind_label, &of_owner, body, span) else {
            return;
        };
        let head_shown = self.show(&head);
        self.validate_quantified_premises(kind_label, &head, &head_shown, constraints, span);
    }

    /// Checks the quantified premises of `constraint`: each is a rank-2
    /// premise `forall β̄. Q̄ => D σ̄` whose own premises are plain and whose
    /// head is a class, smaller than its head like any quantified constraint.
    /// Returns `false` after reporting a premise beyond rank 2.
    fn rank_two_premises(
        &mut self,
        kind_label: &str,
        constraint: &Type,
        premises: &[Type],
        span: Span,
    ) -> bool {
        for premise in premises {
            let Type::Forall {
                constraints: inner,
                body: inner_head,
                ..
            } = premise
            else {
                continue;
            };
            if matches!(inner_head.as_ref(), Type::Error) {
                continue;
            }
            if matches!(inner_head.as_ref(), Type::Forall { .. })
                || inner.iter().any(|q| matches!(q, Type::Forall { .. }))
            {
                let shown = self.show_exact(constraint);
                let p_shown = self.show_exact(premise);
                self.error(
                    codes::T116,
                    span,
                    format!(
                        "premise `{p_shown}` of {kind_label} `{shown}` is quantified over a quantified constraint: only rank-2 premises are allowed, whose own premises and head are plain constraints"
                    ),
                );
                return false;
            }
            let label = "quantified premise";
            if let Some(head) = self.quantified_head(label, "", inner_head, span) {
                let head_shown = self.show(&head);
                self.validate_quantified_premises(label, &head, &head_shown, inner, span);
            }
        }
        true
    }

    /// The head of a quantified constraint, canonical, once it is a class the
    /// user may write instances of; `None` after reporting otherwise.
    fn quantified_head(
        &mut self,
        kind_label: &str,
        of_owner: &str,
        body: &Type,
        span: Span,
    ) -> Option<Type> {
        let head = self.canon(body);
        let head_shown = self.show(&head);
        let Some(((cm, cn), _)) = split(&head).map(|((m, n), a)| ((m.to_owned(), n.to_owned()), a))
        else {
            self.error(
                codes::T002,
                span,
                format!(
                    "{kind_label} head `{head_shown}`{of_owner} must be a concrete class constraint"
                ),
            );
            return None;
        };
        let forbidden = which(&RECORD_CLASSES, &cm, &cn).is_some()
            || Self::is_ownership_class(&cm, &cn).is_some()
            || capability_class(&cm, &cn).is_some()
            || lang::is(Lang::Outlives, &cm, &cn)
            || lang::is(Lang::Provided, &cm, &cn)
            || lang::is(Lang::TypeEq, &cm, &cn)
            || lang::is(Lang::Detached, &cm, &cn)
            || lang::is(Lang::NoControl, &cm, &cn)
            || lang::is(Lang::CallSite, &cm, &cn);
        if forbidden {
            self.error(
                codes::C012,
                span,
                format!(
                    "{kind_label} head `{head_shown}`{of_owner} cannot target compiler-owned constraint `{cn}`"
                ),
            );
            return None;
        }
        if self.class_info(&cm, &cn).is_none() {
            self.error(
                codes::T002,
                span,
                format!("{kind_label} head `{head_shown}`{of_owner} is not a class"),
            );
            return None;
        }
        Some(head)
    }

    fn validate_quantified_premises(
        &mut self,
        kind_label: &str,
        head: &Type,
        head_shown: &str,
        constraints: &[Type],
        span: Span,
    ) {
        let head_vars = vars(head);
        let rules = self.coverage_rules(constraints);
        let mut covered: HashSet<String> = head_vars.iter().cloned().collect();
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
        let fd_only: HashSet<&str> = covered
            .iter()
            .filter(|v| !head_vars.contains(*v))
            .map(String::as_str)
            .collect();
        // A rank-2 premise is discharged by solving its head with its own
        // binders rigid, so its head is what must shrink.
        let size = |c: &Type| {
            let c = match c {
                Type::Forall { body, .. } => body.as_ref(),
                c => c,
            };
            let mut n = 0;
            if let Some((_, args)) = split(c) {
                for a in &args {
                    a.visit(&mut |_| n += 1);
                }
            } else {
                c.visit(&mut |_| n += 1);
            }
            n
        };
        let head_size = size(head);
        for premise in constraints {
            if matches!(premise, Type::Error) {
                continue;
            }
            let premise = self.canon(premise);
            let p_shown = self.show(&premise);
            let p_vars = free_bag(&premise);
            if let Some(v) = p_vars.iter().find(|v| !covered.contains(*v)) {
                self.error(
                    codes::C007,
                    span,
                    format!(
                        "type variable `{v}` of {kind_label} premise `{p_shown}` is not in the head `{head_shown}`"
                    ),
                );
                continue;
            }
            // a rank-2 premise's own premises are assumed, not solved
            let p_head_vars: Vec<String> = match &premise {
                Type::Forall {
                    vars: bound, body, ..
                } => vars(body)
                    .into_iter()
                    .filter(|v| !bound.iter().any(|b| b.name == *v))
                    .collect(),
                p => vars(p),
            };
            let more = p_head_vars.iter().find(|v| {
                !fd_only.contains(v.as_str()) && {
                    let count = |vs: &[String]| vs.iter().filter(|x| *x == *v).count();
                    count(&p_head_vars) > count(&head_vars)
                }
            });
            if more.is_some() || size(&premise) >= head_size {
                self.error(
                    codes::C007,
                    span,
                    format!(
                        "{kind_label} premise `{p_shown}` is not smaller than the head `{head_shown}`, so resolving it might never end"
                    ),
                );
            }
        }
    }

    /// Paterson-style termination check for an instance's context (both plain
    /// and quantified constraints). Resolution also has a step/depth budget.
    pub(super) fn terminates(&mut self, instance: &Instance, span: Span) {
        let head_vars = vars(&instance.head);
        let head_size = constraint_size(&instance.head);
        let head_constructors = constraint_constructors(&instance.head);
        for c in &instance.context {
            if matches!(c, Type::Forall { .. }) {
                self.terminates_quantified(
                    instance,
                    c,
                    &head_vars,
                    head_size,
                    head_constructors,
                    span,
                );
                continue;
            }
            let shown = self.show(c);
            if let Some(v) = vars(c).into_iter().find(|v| !head_vars.contains(v)) {
                self.error(
                    codes::C007,
                    span,
                    format!(
                        "type variable `{v}` of the context `{shown}` is not in the head `{}`",
                        instance.name
                    ),
                );
                continue;
            }
            let more = vars(c).into_iter().find(|v| {
                let count = |vs: &[String]| vs.iter().filter(|x| *x == v).count();
                count(&vars(c)) > count(&head_vars)
            });
            if more.is_some() || constraint_size(c) >= head_size {
                self.error(
                    codes::C007,
                    span,
                    format!(
                        "the context `{shown}` is not smaller than the head `{}`, so resolving it might never end",
                        instance.name
                    ),
                );
            }
        }
    }

    fn terminates_quantified(
        &mut self,
        instance: &Instance,
        c: &Type,
        head_vars: &[String],
        head_size: usize,
        head_constructors: usize,
        span: Span,
    ) {
        let Type::Forall {
            vars: qvars,
            constraints: qpremises,
            body: qhead,
        } = c
        else {
            return;
        };
        self.validate_quantified_constraint(c, span);
        if matches!(qhead.as_ref(), Type::Error | Type::Forall { .. }) {
            return;
        }
        let shown = self.show_exact(c);
        let bound: HashSet<&str> = qvars.iter().map(|b| b.name.as_str()).collect();
        let free_in_all: Vec<String> = qpremises
            .iter()
            .chain([qhead.as_ref()])
            .flat_map(free_bag)
            .filter(|v| !bound.contains(v.as_str()))
            .collect();
        if let Some(v) = free_in_all.iter().find(|v| !head_vars.contains(v)) {
            self.error(
                codes::C007,
                span,
                format!(
                    "type variable `{v}` of the context `{shown}` is not in the head `{}`",
                    instance.name
                ),
            );
            return;
        }
        let qhead_free: Vec<String> = vars(qhead)
            .into_iter()
            .filter(|v| !bound.contains(v.as_str()))
            .collect();
        let more = qhead_free.iter().find(|v| {
            let count = |vs: &[String]| vs.iter().filter(|x| *x == *v).count();
            count(&qhead_free) > count(head_vars)
        });
        let qhead_size = constraint_size(qhead);
        let qhead_constructors = constraint_constructors(qhead);
        let shrinks = qhead_size < head_size
            || (qhead_constructors < head_constructors && qhead_free.len() <= head_vars.len());
        if more.is_some() || !shrinks {
            self.error(
                codes::C007,
                span,
                format!(
                    "the context `{shown}` is not smaller than the head `{}`, so resolving it might never end",
                    instance.name
                ),
            );
        }
    }
}

/// The type variables of `t` with their multiplicity, without those a
/// `forall` within it binds.
fn free_bag(t: &Type) -> Vec<String> {
    match t {
        Type::Forall {
            vars: bound,
            constraints,
            body,
        } => constraints
            .iter()
            .chain([body.as_ref()])
            .flat_map(free_bag)
            .filter(|v| !bound.iter().any(|b| b.name == *v))
            .collect(),
        t => vars(t),
    }
}

fn constraint_size(c: &Type) -> usize {
    let mut n = 0;
    split(c).map_or(0, |(_, args)| {
        for a in &args {
            a.visit(&mut |_| n += 1);
        }
        n
    })
}

fn constraint_constructors(c: &Type) -> usize {
    let mut n = 0;
    split(c).map_or(0, |(_, args)| {
        for a in &args {
            a.visit(&mut |t| {
                if matches!(t, Type::Con { .. }) {
                    n += 1;
                }
            });
        }
        n
    })
}
