//! What values carry by their types: the rows of the functions, tasks and
//! layers a type holds.

use std::collections::BTreeSet;

use super::row::{bare, labels};
use super::{Effect, EffectKind};
use crate::types::Type;
use crate::types::lang::Lang;

/// The types of the first `given` parameters of `ty` and what is left.
pub(super) fn applied(ty: &Type, given: usize) -> (Vec<&Type>, &Type) {
    let mut taken = Vec::new();
    let mut rest = bare(ty);
    while let Type::Fun { param, result, .. } = rest
        && taken.len() < given
    {
        taken.push(&**param);
        rest = bare(result);
    }
    (taken, rest)
}

/// What a value of type `ty` still runs: the rows of the functions, tasks
/// and layers in it.
pub(super) fn carried(ty: &Type) -> BTreeSet<Effect> {
    let mut out = BTreeSet::new();
    ty.visit(&mut |t| {
        let (services, errors) = match t {
            Type::Fun {
                effects: Some(effects),
                ..
            } => (&effects.services, &effects.errors),
            Type::App { .. } => {
                let (head, args) = t.spine();
                match args[..] {
                    [services, errors, _] if head.is_lang(Lang::Eff) => (services, errors),
                    [services, errors, _] if head.is_lang(Lang::Layer) => (services, errors),
                    _ => return,
                }
            }
            _ => return,
        };
        for (row, kind) in [(services, EffectKind::Service), (errors, EffectKind::Error)] {
            let mut names = Vec::new();
            labels(row, &mut names, &mut Vec::new());
            out.extend(names.iter().map(|name| Effect::new(kind, name)));
        }
    });
    out
}

/// What the functions and tasks `ty` takes run.
pub(super) fn parameters(ty: &Type) -> BTreeSet<Effect> {
    let (taken, _) = applied(ty, usize::MAX);
    taken.into_iter().flat_map(carried).collect()
}

/// The errors of a value of `Errors e`, or the one a declared error is.
pub(super) fn errors_of(ty: &Type) -> Vec<Effect> {
    let mut names = Vec::new();
    match (bare(ty), bare(ty).spine().1.as_slice()) {
        (_, [row]) if ty.spine().0.is_lang(Lang::Errors) => {
            labels(row, &mut names, &mut Vec::new());
        }
        (ty, _) => {
            if let Type::Con { module, name } = ty.spine().0 {
                names.push(format!("{module}.{name}"));
            }
        }
    }
    (names.iter())
        .map(|name| Effect::new(EffectKind::Error, name))
        .collect()
}
