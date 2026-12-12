//! Well-formedness and Paterson-style termination checks for quantified
//! constraints `forall ᾱ. P̄ => H` (in class superclasses, instance contexts,
//! and function/method signatures).

use std::collections::HashSet;

use super::{RECORD_CLASSES, split, vars, which};
use crate::diagnostics::codes;
use crate::source::Span;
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
    /// context or signature:
    /// - neither head nor premises may be nested `forall`,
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
        for c in found {
            self.validate_quantified_constraint(&c, span);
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
        for premise in constraints {
            if matches!(premise, Type::Forall { .. }) {
                let shown = self.show_exact(constraint);
                self.error(
                    codes::T002,
                    span,
                    format!("nested {kind_label} `{shown}`{owner_suffix} is not allowed"),
                );
                return;
            }
        }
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
            return;
        };
        let forbidden = which(&RECORD_CLASSES, &cm, &cn).is_some()
            || Self::is_ownership_class(&cm, &cn).is_some()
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
            return;
        }
        if self.class_info(&cm, &cn).is_none() {
            self.error(
                codes::T002,
                span,
                format!("{kind_label} head `{head_shown}`{of_owner} is not a class"),
            );
            return;
        }
        self.validate_quantified_premises(kind_label, &head, &head_shown, constraints, span);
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
        let size = |c: &Type| {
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
            let p_vars = vars(&premise);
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
            let more = p_vars.iter().find(|v| {
                !fd_only.contains(v.as_str()) && {
                    let count = |vs: &[String]| vs.iter().filter(|x| *x == *v).count();
                    count(&p_vars) > count(&head_vars)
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
            .flat_map(vars)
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
