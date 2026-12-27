//! Weak-head reduction for unification: projections, aliases, and calls of
//! type-level functions, which the evaluator of `type let`s reduces.

use std::{borrow::Cow, ptr};

use crate::types::type_let::{Stop, is_call};
use crate::types::{Checker, env::Form, ty::Type};

impl Checker<'_> {
    pub(in crate::types) fn borrowed_head_observing<'a>(
        &'a self,
        t: &'a Type,
        stop_at_opaque: bool,
        should_expand: &mut impl FnMut(&str, &str) -> bool,
    ) -> Cow<'a, Type> {
        self.unfold_head(t, stop_at_opaque, should_expand, true)
    }

    /// `t` with its projections and aliases expanded at the head, which is
    /// what an operation on records reads; its calls are left to the
    /// reduction that asks.
    pub(in crate::types) fn unfold_aliases<'a>(
        &'a self,
        t: &'a Type,
        stop_at_opaque: bool,
    ) -> Cow<'a, Type> {
        self.unfold_head(t, stop_at_opaque, &mut |_, _| true, false)
    }

    fn unfold_head<'a>(
        &'a self,
        t: &'a Type,
        stop_at_opaque: bool,
        should_expand: &mut dyn FnMut(&str, &str) -> bool,
        calls: bool,
    ) -> Cow<'a, Type> {
        let mut t = self.store.head(t);
        for _ in 0..64 {
            if calls && is_call(&t) {
                match self.reduce_head(&t) {
                    Some(reduced) => {
                        t = Cow::Owned(self.store.resolve(&reduced));
                        continue;
                    }
                    None => break,
                }
            }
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
            let Some(Form::Alias {
                params,
                body,
                opaque,
            }) = self.env.type_def(module, name).map(|d| &d.form)
            else {
                break;
            };
            if args.len() < params.len() || (stop_at_opaque && *opaque) {
                break;
            }
            if !should_expand(module, name) {
                break;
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
        t
    }

    pub(in crate::types) fn is_type_computation(&self, ty: &Type) -> bool {
        is_call(&self.store.head(ty))
    }

    /// Whether `ty`, after head reduction and stripping qualifiers, is a
    /// waiting type-level computation or an application of one.
    pub(in crate::types) fn has_computed_head(&self, ty: &Type) -> bool {
        let head = self.borrowed_whnf(ty);
        is_call(head.spine().0)
    }

    /// `t` with its aliases expanded and its calls reduced as far as they
    /// go, or why a call stops: outside a primitive's domain, past a limit
    /// or the budget, or waiting for an unknown.
    pub(in crate::types) fn checked_index_head(&self, t: &Type) -> Result<Type, Stop> {
        let head = self
            .borrowed_head_observing(t, false, &mut |_, _| true)
            .into_owned();
        self.index_normal(&head)
    }
}
