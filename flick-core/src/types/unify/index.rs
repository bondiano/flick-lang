//! Bounded weak-head reduction for type-level functions and row operations.

use std::{borrow::Cow, ptr};

use crate::types::{Checker, env::Form, ty::Type};

/// Bound work across every operand and field callback of one reduction.
const INDEX_WORK: usize = 100_000;

fn charge_index(remaining: &mut usize, amount: usize) -> Result<(), String> {
    *remaining = remaining
        .checked_sub(amount)
        .ok_or("type-level computation exceeds the reduction budget")?;
    Ok(())
}

fn type_weight(ty: &Type) -> usize {
    let mut count: usize = 0;
    ty.visit(&mut |node| {
        count = count.saturating_add(match node {
            Type::Symbol(text) => 1 + text.len().div_ceil(64),
            _ => 1,
        });
    });
    count
}

impl Checker<'_> {
    pub(super) fn borrowed_head_observing<'a>(
        &'a self,
        t: &'a Type,
        stop_at_opaque: bool,
        should_expand: &mut impl FnMut(&str, &str) -> bool,
    ) -> Cow<'a, Type> {
        self.index_head(t, stop_at_opaque, should_expand, 0, &mut { INDEX_WORK })
            .unwrap_or_else(|_| self.store.head(t))
    }

    pub(in crate::types) fn is_type_computation(&self, ty: &Type) -> bool {
        let head = ty.application_head();
        matches!(head, Type::Con { module, name }
            if super::super::row_functions::is_row_function(head)
            || matches!(self.env.type_def(module, name).map(|d| &d.form), Some(Form::TypeLet { .. })))
    }

    pub(in crate::types) fn checked_index_head(&self, t: &Type) -> Result<Type, String> {
        self.index_head(t, false, &mut |_, _| true, 0, &mut { INDEX_WORK })
            .map(Cow::into_owned)
    }

    fn index_head<'a>(
        &'a self,
        t: &'a Type,
        stop_at_opaque: bool,
        should_expand: &mut dyn FnMut(&str, &str) -> bool,
        depth: usize,
        remaining: &mut usize,
    ) -> Result<Cow<'a, Type>, String> {
        if depth >= 64 {
            return Err("type-level computation exceeds the reduction depth".to_owned());
        }
        let mut t = self.store.head(t);
        let mut alias_steps = 0;
        while alias_steps < 64 {
            alias_steps += 1;
            // only an application or a constructor has a head to reduce
            if !matches!(*t, Type::App { .. } | Type::Con { .. }) {
                break;
            }
            let (head, args) = t.spine();
            if let Some(reduced) = self.project(head, &args) {
                t = Cow::Owned(self.store.resolve(&reduced));
                continue;
            }
            let resolved = self.store.head(head);
            if !ptr::eq(resolved.as_ref(), head) && resolved.as_ref() != head {
                t = Cow::Owned(Type::apps(resolved.into_owned(), args.into_iter().cloned()));
                continue;
            }
            let Type::Con { module, name } = head else {
                break;
            };
            if super::super::row_functions::is_row_function(head) {
                charge_index(remaining, 1)?;
                let reduced = self.reduce_row_function(head, &args, &mut |arg| {
                    charge_index(remaining, 1)?;
                    self.index_head(arg, stop_at_opaque, should_expand, depth + 1, remaining)
                        .map(Cow::into_owned)
                })?;
                let Some(next) = reduced else { break };
                charge_index(remaining, type_weight(&next))?;
                t = Cow::Owned(next);
                alias_steps = 0;
                continue;
            }
            let (params, body, function) = match self.env.type_def(module, name).map(|d| &d.form) {
                Some(Form::Alias {
                    params,
                    body,
                    opaque,
                }) if !stop_at_opaque || !*opaque => (params, body, false),
                Some(Form::TypeLet {
                    params,
                    body: Some(body),
                    ..
                }) => (params, body, true),
                Some(Form::TypeLet { body: None, .. }) if !self.indices.elaborating => {
                    return Err(format!(
                        "`{name}` uses a type-level expression that cannot be reduced here"
                    ));
                }
                _ => break,
            };
            if args.len() < params.len() {
                break;
            }
            if !should_expand(module, name) {
                break;
            }
            if function {
                alias_steps = 0;
                // Charge the expanded template before substitution can copy a
                // repeated argument, even at the head of nested applications.
                let weights: Vec<_> = args
                    .iter()
                    .take(params.len())
                    .map(|arg| type_weight(arg))
                    .collect();
                let mut cost: usize = 0;
                body.visit(&mut |ty| {
                    let cost_here = match ty {
                        Type::Var(name) => params
                            .iter()
                            .position(|p| p == name)
                            .map_or(1, |i| weights[i]),
                        Type::Symbol(text) => 1 + text.len().div_ceil(64),
                        _ => 1,
                    };
                    cost = cost.saturating_add(cost_here);
                });
                charge_index(remaining, cost)?;
            }
            let subst: Vec<(String, Type)> = params
                .iter()
                .cloned()
                .zip(args.iter().map(|a| (*a).clone()))
                .collect();
            t = Cow::Owned(self.store.resolve(&Type::apps(
                body.substitute(&subst),
                args[params.len()..].iter().map(|a| (*a).clone()),
            )));
        }
        Ok(t)
    }
}
