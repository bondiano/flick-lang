//! The constraints of a scheme that pass no dictionary.

use std::collections::BTreeSet;

use flick_core::types::lang::Lang;
use flick_core::types::{self as fc, Binder};

use super::{Types, caps, passes};
use crate::ownership::capabilities::{Class, Given};
use crate::types::{Caps, Kind, Premise, Row, Type, Var};

/// The class of the capability constraint `head`.
fn class(head: &fc::Type) -> Option<Class> {
    [
        (Lang::Send, Class::Send),
        (Lang::Share, Class::Share),
        (Lang::DeepImmutable, Class::Frozen),
    ]
    .into_iter()
    .find_map(|(lang, class)| head.is_lang(lang).then_some(class))
}

/// The names of `outer` that `vars` do not bind, and those `vars` declares
/// `affine` or `linear`.
pub(super) fn restricted(outer: &BTreeSet<String>, vars: &[Binder]) -> BTreeSet<String> {
    (outer.iter())
        .filter(|n| !vars.iter().any(|v| v.name == **n))
        .cloned()
        .chain(
            (vars.iter())
                .filter(|v| !v.ownership.is_unrestricted())
                .map(|v| v.name.clone()),
        )
        .collect()
}

impl Types<'_> {
    /// The facts `Outlives C ϱ` of `constraints`.
    pub(super) fn outlives(&self, constraints: &[fc::Type]) -> Vec<(Caps, Type)> {
        (constraints.iter().filter(|c| !passes(c)))
            .filter_map(|c| match c.spine() {
                (head, args) if head.is_lang(Lang::Outlives) => match &args[..] {
                    [c, s] => Some((caps(c), self.ty(s))),
                    _ => None,
                },
                _ => None,
            })
            .collect()
    }

    /// The record unions and the storage capabilities of `constraints`.
    pub(super) fn premises(&self, constraints: &[fc::Type]) -> Vec<Premise> {
        let mut out = Vec::new();
        for c in constraints {
            let (head, args) = c.spine();
            match args.as_slice() {
                [a, b, res] if head.is_lang(Lang::Overlay) => {
                    out.push(Premise::Overlay(Box::new([
                        self.ty(a),
                        self.ty(b),
                        self.ty(res),
                    ])));
                }
                [arg] => {
                    if let Some(class) = class(head) {
                        let arg_ty = self.held(arg);
                        // a frozen value is `Share` when it can be duplicated
                        if class == Class::Frozen && self.duplicates(arg, constraints) {
                            out.push(Premise::Holds(Given::Dup, arg_ty.clone()));
                        }
                        let given = Given::Class(class);
                        out.push(match arg_ty {
                            Type::Errors(_) => Premise::ErrorsHold(given, arg_ty),
                            _ => Premise::Holds(given, arg_ty),
                        });
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// Whether `arg` is a variable that may be duplicated.
    fn duplicates(&self, arg: &fc::Type, constraints: &[fc::Type]) -> bool {
        let dup = |c: &fc::Type| {
            let (head, args) = c.spine();
            head.is_lang(Lang::Dup) && args[..] == [arg]
        };
        matches!(arg, fc::Type::Var(v) if !self.restricted.contains(v))
            || constraints.iter().any(dup)
    }

    /// The argument of a capability: a type, a row of errors or one of
    /// captures, as its variable's kind says.
    fn held(&self, arg: &fc::Type) -> Type {
        if let fc::Type::Var(name) = arg {
            let v = Var::Named(name.as_str().into());
            let bound = self.vars.iter().rev().find(|(n, _)| **n == **name);
            match bound.map(|(_, kind)| kind) {
                Some(Kind::Captures) => return Type::Caps(Caps::var(v)),
                Some(Kind::Errors) => return Type::Errors(Row::var(v)),
                _ => {}
            }
        }
        self.ty(arg)
    }
}
