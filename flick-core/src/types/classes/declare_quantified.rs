//! Well-formedness and Paterson-style termination checks for quantified
//! superclasses `forall ᾱ. P̄ => H`.

use std::collections::HashSet;

use super::{RECORD_CLASSES, split, vars, which};
use crate::diagnostics::codes;
use crate::source::Span;
use crate::types::Checker;
use crate::types::lang::{self, Lang};
use crate::types::ty::Type;

impl Checker<'_> {
    /// Validates a quantified superclass `forall ᾱ. P̄ => H`:
    /// - `H` must not be nested `forall`, must be a concrete user/standard class
    ///   (not a bare variable, row primitive, `Outlives`, `Provided`, `TypeEq`,
    ///   `Detached`, `NoControl`, `CallSite`, or sealed ownership class),
    /// - premises must satisfy Paterson-style termination (`FLICK-C007`).
    pub(in crate::types) fn validate_quantified_superclass(
        &mut self,
        class_name: &str,
        superclass: &Type,
        span: Span,
    ) {
        let Type::Forall {
            constraints, body, ..
        } = superclass
        else {
            return;
        };
        if matches!(body.as_ref(), Type::Error) {
            return;
        }
        if matches!(body.as_ref(), Type::Forall { .. }) {
            let shown = self.show(superclass);
            self.error(
                codes::T002,
                span,
                format!(
                    "nested quantified superclass `{shown}` on class `{class_name}` is not allowed"
                ),
            );
            return;
        }
        let head = self.canon(body);
        let head_shown = self.show(&head);
        let Some(((cm, cn), _)) = split(&head).map(|((m, n), a)| ((m.to_owned(), n.to_owned()), a))
        else {
            self.error(
                codes::T002,
                span,
                format!(
                    "quantified superclass head `{head_shown}` of `{class_name}` must be a concrete class constraint"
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
                    "quantified superclass head `{head_shown}` of `{class_name}` cannot target compiler-owned constraint `{cn}`"
                ),
            );
            return;
        }
        if self.class_info(&cm, &cn).is_none() {
            self.error(
                codes::T002,
                span,
                format!(
                    "quantified superclass head `{head_shown}` of `{class_name}` is not a class"
                ),
            );
            return;
        }
        self.validate_quantified_premises(&head, &head_shown, constraints, span);
    }

    fn validate_quantified_premises(
        &mut self,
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
                        "type variable `{v}` of quantified superclass premise `{p_shown}` is not in the head `{head_shown}`"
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
                        "quantified superclass premise `{p_shown}` is not smaller than the head `{head_shown}`, so resolving it might never end"
                    ),
                );
            }
        }
    }
}
