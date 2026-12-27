//! Derive a second calling convention from the exported signature. Only
//! parameter arrows describe callbacks. Services on the operation itself
//! and indices on returned values are rewritten by row substitution.

use crate::syntax::attr::SpecializeMode;
use crate::types::Checker;
use crate::types::kinds::Kind;
use crate::types::ty::{ArrowStage, Binder, Effects, Type, is_empty_closed_row};

impl Checker<'_> {
    /// Explicit implementations may accept a pure callback even when its
    /// general type names concrete services or errors (e.g. a decoder).
    pub(in crate::types) fn projected_specialization(
        &self,
        scheme: &Type,
        mode: SpecializeMode,
    ) -> Option<Type> {
        self.project_callbacks(scheme, mode, false)
    }

    /// Rechecking a user body is safe only for parameters that forward
    /// polymorphic rows. In particular a fixed error may be raised by the
    /// implementation itself, independently of the callback.
    pub(in crate::types) fn automatic_specialization(&self, scheme: &Type) -> Option<Type> {
        self.project_callbacks(scheme, SpecializeMode::Pure, true)
    }

    fn project_callbacks(
        &self,
        scheme: &Type,
        mode: SpecializeMode,
        automatic: bool,
    ) -> Option<Type> {
        let (vars, mut constraints, signature) = match scheme {
            Type::Forall {
                vars,
                constraints,
                body,
            } => (vars.as_slice(), constraints.clone(), body.as_ref()),
            _ => (&[][..], Vec::new(), scheme),
        };
        let mut projection = Projection {
            vars,
            mode,
            automatic,
            signature,
            rows: Vec::new(),
        };
        let mut body = signature.clone();
        if !projection.narrow(&mut body, false) {
            return None;
        }
        if mode == SpecializeMode::Pure {
            // After erasing the callback arrows, any occurrence in an
            // argument still describes data, possibly on an earlier
            // curried parameter or a sibling callback.
            let count = projection.rows.len();
            projection
                .rows
                .retain(|(name, _)| !argument_uses(&body, name));
            if automatic && projection.rows.len() != count {
                return None;
            }
        }
        let rows = &projection.rows;
        self.narrow_requirements(&mut constraints, rows);
        let rewrite = |ty: &Type| self.normalize_specialized_rows(&ty.substitute(rows));
        let body = rewrite(&body);
        let remaining: Vec<_> = vars
            .iter()
            .filter(|v| !rows.iter().any(|(name, _)| *name == v.name))
            .cloned()
            .collect();
        if remaining.is_empty() && constraints.is_empty() {
            return Some(body);
        }
        Some(Type::Forall {
            vars: remaining,
            constraints: constraints.iter().map(rewrite).collect(),
            body: Box::new(body),
        })
    }
}

struct Projection<'a> {
    vars: &'a [Binder],
    mode: SpecializeMode,
    automatic: bool,
    signature: &'a Type,
    rows: Vec<(String, Type)>,
}

impl Projection<'_> {
    /// Look through capture bounds, records of callbacks and curried
    /// parameters. A function returned *by* an effectful callback is data.
    fn narrow(&mut self, ty: &mut Type, callback: bool) -> bool {
        match ty {
            Type::Captured { ty, .. } | Type::Bounded { ty, .. } => self.narrow(ty, callback),
            Type::Forall { vars, body, .. } => {
                // A higher-rank callback can quantify its own rows. They
                // cannot instantiate a same-named outer parameter.
                !vars
                    .iter()
                    .any(|v| matches!(v.kind, Kind::ServiceRow | Kind::ErrorRow))
                    && self.narrow(body, callback)
            }
            Type::Record(fields) if callback => {
                let mut changed = false;
                for (_, field) in &mut fields.entries {
                    changed |= self.narrow(field, true);
                }
                changed
            }
            Type::Fun {
                param,
                effects,
                stage,
                result,
                ..
            } => {
                let mut changed = !callback && self.narrow(param, true);
                if let Some(e) = effects {
                    if callback && self.eligible(e, param, result) {
                        self.close(&e.services, param, result);
                        if self.mode == SpecializeMode::Pure {
                            self.close(&e.errors, param, result);
                            *effects = None;
                            *stage = ArrowStage::Pure;
                        }
                        changed = true;
                    }
                } else {
                    changed |= self.narrow(result, callback);
                }
                changed
            }
            _ => false,
        }
    }

    fn eligible(&self, e: &Effects, input: &Type, output: &Type) -> bool {
        if e.provides.is_some() {
            return false;
        }
        if self.mode == SpecializeMode::Sync {
            return matches!(e.services, Type::Var(_))
                && !is_empty_closed_row(&e.errors)
                && self.can_close(&e.services, input, output);
        }
        if !self.automatic {
            return true;
        }
        !e.sync
            && !e.direct
            && [&e.services, &e.errors].iter().all(|row| {
                is_empty_closed_row(row)
                    || self.can_close(row, input, output) && forwarded(self.signature, row)
            })
            && (matches!(e.services, Type::Var(_)) || matches!(e.errors, Type::Var(_)))
    }

    // A row that indexes the callback's data is not just an effect. For
    // example, a pure resolver of Entry p e a must still accept every e.
    fn can_close(&self, row: &Type, input: &Type, output: &Type) -> bool {
        matches!(row, Type::Var(name) if self.vars.iter().any(|v|
            v.name == *name && matches!(v.kind, Kind::ServiceRow | Kind::ErrorRow)))
            && !input.contains(&mut |t| t == row)
            && !output.contains(&mut |t| t == row)
    }

    fn close(&mut self, row: &Type, input: &Type, output: &Type) {
        if let Type::Var(name) = row
            && self.can_close(row, input, output)
            && !self.rows.iter().any(|(n, _)| n == name)
        {
            self.rows.push((name.clone(), Type::empty_row()));
        }
    }
}

fn argument_uses(ty: &Type, name: &str) -> bool {
    match ty {
        Type::Captured { ty, .. } | Type::Bounded { ty, .. } => argument_uses(ty, name),
        Type::Fun {
            param,
            result,
            effects,
            ..
        } => {
            param.contains(&mut |t| matches!(t, Type::Var(n) if n == name))
                || effects.is_none() && argument_uses(result, name)
        }
        _ => false,
    }
}

/// A callback's row may be forwarded on the outer arrow, or as an index
/// in a result like Stream (r + r2) (e + e2) b. Other arguments do not count.
fn forwarded(signature: &Type, row: &Type) -> bool {
    match signature {
        Type::Captured { ty, .. } | Type::Bounded { ty, .. } => forwarded(ty, row),
        Type::Fun {
            effects, result, ..
        } => {
            effects.as_ref().is_some_and(|e| {
                e.services.contains(&mut |t| t == row) || e.errors.contains(&mut |t| t == row)
            }) || forwarded(result, row)
        }
        Type::Forall { .. } => false,
        _ => signature.contains(&mut |t| t == row),
    }
}

#[cfg(test)]
mod tests {
    use crate::syntax::attr::SpecializeMode;
    use crate::types::kinds::Kind;
    use crate::types::ty::{ArrowStage, Binder, Effects, Row, Type};
    use crate::types::unify::test_checker::with_checker;
    use crate::types::{Elem, Ownership};

    fn var(name: &str) -> Type {
        Type::Var(name.into())
    }

    fn arrow(input: Type, services: Type, errors: Type, output: Type) -> Type {
        Type::fun(
            input,
            Some(Box::new(Effects::new(services, errors))),
            output,
        )
    }

    fn forall(vars: Vec<Binder>, body: Type) -> Type {
        Type::Forall {
            vars,
            constraints: Vec::new(),
            body: Box::new(body),
        }
    }

    fn action(tail: Option<Type>) -> Type {
        Type::Row(Row {
            entries: vec![(
                Elem::Named("Probe.Action".into()),
                Type::con("Probe", "Action"),
            )],
            tail: tail.map(Box::new),
            ..Row::default()
        })
    }

    #[test]
    fn closing_a_callback_preserves_the_outer_service_and_the_other_result_index() {
        with_checker(|checker| {
            let outer = Binder::new("e".into(), Kind::ErrorRow);
            let input = Binder::with_ownership("a".into(), Kind::Type, Ownership::Linear);
            let result = |index| Type::app(Type::con("Probe", "Stream"), index);
            let scheme = forall(
                vec![
                    outer.clone(),
                    Binder::new("r".into(), Kind::ServiceRow),
                    Binder::new("f".into(), Kind::ErrorRow),
                    input.clone(),
                ],
                arrow(
                    arrow(var("a"), var("r"), var("f"), var("a")),
                    action(Some(var("r"))),
                    Type::empty_row(),
                    result(Type::Union(Box::new(var("e")), Box::new(var("f")))),
                ),
            );
            let expected = forall(
                vec![outer, input],
                arrow(
                    Type::pure_fun(var("a"), var("a")),
                    action(None),
                    Type::empty_row(),
                    result(var("e")),
                ),
            );
            assert_eq!(
                checker.automatic_specialization(&scheme),
                Some(expected.clone())
            );
            assert_eq!(
                checker.projected_specialization(&scheme, SpecializeMode::Pure),
                Some(expected)
            );
        });
    }

    #[test]
    fn a_fixed_error_is_narrowed_only_by_an_explicit_pure_callback() {
        with_checker(|checker| {
            let value = Type::con("Probe", "Item");
            let decoder = |row| arrow(value.clone(), row, action(None), value.clone());
            let codec = |row| Type::app(Type::con("Probe", "Schema"), row);
            let scheme = forall(
                vec![Binder::new("r".into(), Kind::ServiceRow)],
                Type::pure_fun(decoder(var("r")), codec(var("r"))),
            );
            assert_eq!(checker.automatic_specialization(&scheme), None);
            assert_eq!(
                checker.projected_specialization(&scheme, SpecializeMode::Sync),
                Some(Type::pure_fun(
                    decoder(Type::empty_row()),
                    codec(Type::empty_row())
                )),
            );
            assert_eq!(
                checker.projected_specialization(&scheme, SpecializeMode::Pure),
                Some(Type::pure_fun(
                    Type::pure_fun(value.clone(), value.clone()),
                    codec(Type::empty_row())
                )),
            );
        });
    }

    #[test]
    fn inner_rows_and_unrelated_callbacks_are_not_outer_effect_parameters() {
        with_checker(|checker| {
            let r = Binder::new("r".into(), Kind::ServiceRow);
            let value = Type::con("Probe", "Item");
            let callback = arrow(value.clone(), var("r"), Type::empty_row(), value.clone());
            let nested = forall(
                vec![r.clone()],
                arrow(
                    forall(vec![r.clone()], callback.clone()),
                    var("r"),
                    Type::empty_row(),
                    value.clone(),
                ),
            );
            assert_eq!(checker.automatic_specialization(&nested), None);
            let ignored = forall(
                vec![r.clone()],
                Type::pure_fun(callback.clone(), value.clone()),
            );
            assert_eq!(checker.automatic_specialization(&ignored), None);
            let ordinary = forall(vec![r], arrow(callback, var("r"), Type::empty_row(), value));
            let pure = checker
                .automatic_specialization(&ordinary)
                .expect("direct helper");
            assert!(matches!(
                pure,
                Type::Fun {
                    stage: ArrowStage::Pure,
                    effects: None,
                    ..
                }
            ));
        });
    }

    #[test]
    fn a_curried_callback_can_accept_data_indexed_by_its_error() {
        with_checker(|checker| {
            let e = Binder::new("e".into(), Kind::ErrorRow);
            let entry = Type::app(Type::con("Probe", "Entry"), var("e"));
            let value = Type::con("Probe", "Item");
            let general = arrow(value.clone(), Type::empty_row(), var("e"), value.clone());
            let pure = Type::pure_fun(value.clone(), value.clone());
            let scheme = |callback| {
                forall(
                    vec![e.clone()],
                    Type::pure_fun(Type::pure_fun(entry.clone(), callback), entry.clone()),
                )
            };
            assert_eq!(
                checker.automatic_specialization(&scheme(general.clone())),
                None
            );
            assert_eq!(
                checker.projected_specialization(&scheme(general), SpecializeMode::Pure),
                Some(scheme(pure))
            );
        });
    }

    #[test]
    fn callback_data_can_be_indexed_by_the_same_error_as_the_general_callback() {
        with_checker(|checker| {
            let e = Binder::new("e".into(), Kind::ErrorRow);
            let entry = Type::app(Type::con("Probe", "Entry"), var("e"));
            let value = Type::con("Probe", "Item");
            let scheme = forall(
                vec![e.clone()],
                Type::pure_fun(
                    arrow(entry.clone(), action(None), var("e"), value.clone()),
                    entry.clone(),
                ),
            );
            let expected = forall(
                vec![e],
                Type::pure_fun(Type::pure_fun(entry.clone(), value), entry),
            );
            assert_eq!(
                checker.projected_specialization(&scheme, SpecializeMode::Pure),
                Some(expected)
            );
        });
    }
}
