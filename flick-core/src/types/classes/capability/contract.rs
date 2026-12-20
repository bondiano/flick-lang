//! The contract an opaque type publishes: what its representation gives it,
//! so that an importer, which cannot see the representation, reads the same
//! capabilities as its own module derives.

use super::CLASSES;
use super::nominal::kinded;
use crate::types::Checker;
use crate::types::classes::Dict;
use crate::types::env::{CapabilityContract, TypeDef};
use crate::types::kinds::Kind;
use crate::types::lang::Lang;
use crate::types::ty::Type;

impl Checker<'_> {
    /// Each capability the representation of `module.name` has when every
    /// parameter that can hold storage has it, or a stronger capability: an
    /// `atomic` field of a parameter needs a `Share` payload even for `Send`.
    pub(in crate::types) fn derived_contracts(
        &self,
        (module, name): (&str, &str),
        def: &TypeDef,
    ) -> Vec<CapabilityContract> {
        let arity = arity(&def.kind);
        let params: Vec<Type> = (0..arity).map(|i| Type::Var(format!("${i}"))).collect();
        let applied = params.iter().fold(Type::con(module, name), |head, param| {
            Type::app(head, param.clone())
        });
        let held = kinded(&def.kind, arity);
        let holds_when = |class: Lang, need: Lang| {
            let givens: Vec<(Type, Dict)> = held
                .iter()
                .map(|&i| {
                    let c = Type::app(Type::lang(need), params[i].clone());
                    let shown = self.show_exact(&c);
                    (c, Dict::Given(shown))
                })
                .collect();
            self.has_capability(&applied, &givens, class)
        };
        CLASSES
            .into_iter()
            .filter_map(|class| {
                let need = stronger(class).find(|&need| holds_when(class, need))?;
                Some(CapabilityContract {
                    class: class.name().to_owned(),
                    when: held.iter().map(|&i| (i, need.name().to_owned())).collect(),
                })
            })
            .collect()
    }
}

/// What an argument may need for `class`, weakest first: a `Share` or
/// `DeepImmutable` value is `Send`. `Share` asks `Share` itself, which holds
/// only for a value that can be duplicated.
fn stronger(class: Lang) -> impl Iterator<Item = Lang> {
    let all: &[Lang] = match class {
        Lang::Send => &[Lang::Send, Lang::Share, Lang::DeepImmutable],
        Lang::Share => &[Lang::Share],
        _ => &[Lang::DeepImmutable],
    };
    all.iter().copied()
}

pub(super) fn arity(kind: &Kind) -> usize {
    let mut count = 0;
    let mut cur = kind;
    while let Kind::Arrow(_, rest) = cur {
        count += 1;
        cur = rest;
    }
    count
}
