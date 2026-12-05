//! The conversion evidence of `same_type A B` over computed types. It keeps
//! both sides as written and the checker's own reduction of each, step by
//! step. It also gives the equation of every `type let` those steps call,
//! with the digest of its body, and the transparent aliases a `match` on a
//! type may unfold. The kernel (`logic::conversion`) reduces the sides again
//! with its own reducer and accepts `refl` only when it takes the same
//! steps to the same type.

use std::collections::BTreeSet;
use std::sync::Arc;

use super::eval::{self, Fuel};
use crate::logic::conversion::{Alias, Conversion, Equation, Step, digest};
use crate::types::Checker;
use crate::types::env::Form;
use crate::types::ty::Type;
use crate::types::ty::level::Visit;

impl Checker<'_> {
    /// The evidence that `a` and `b`, as written, convert to one type.
    pub(in crate::types) fn conversion(
        &self,
        a: &Type,
        b: &Type,
        shown: [String; 2],
    ) -> Conversion {
        let sides = [self.zonk(a), self.zonk(b)];
        let mut trace = [Vec::new(), Vec::new()];
        for (side, steps) in sides.iter().zip(&mut trace) {
            let mut fuel = Fuel::new(eval::STEPS);
            fuel.trace = Some(Vec::new());
            // the kernel decides what a stop means
            let _ = self.normalize_index(side, &mut fuel);
            *steps = fuel.trace.take().unwrap_or_default();
        }
        let called: BTreeSet<(String, String)> = (trace.iter().flatten())
            .filter_map(|step| match step {
                Step::Call { module, name } => Some((module.clone(), name.clone())),
                _ => None,
            })
            .collect();
        let mut equations = Vec::new();
        let mut types: Vec<Type> = sides.to_vec();
        for (module, name) in called {
            let Some(Form::TypeLet {
                body: Some(body), ..
            }) = self.env.type_def(&module, &name).map(|d| &d.form)
            else {
                continue;
            };
            body.visit(&mut Visit {
                ty: &mut |t| types.push(t.clone()),
                name: &mut |_, _| {},
            });
            equations.push(Equation {
                digest: digest(body),
                body: Arc::clone(body),
                module,
                name,
            });
        }
        Conversion {
            shown,
            aliases: self.aliases_in(types),
            sides,
            equations,
            trace,
        }
    }

    /// The transparent aliases `types` name, and those their bodies name.
    fn aliases_in(&self, mut pending: Vec<Type>) -> Vec<Alias> {
        let mut seen = BTreeSet::new();
        let mut aliases = Vec::new();
        while let Some(ty) = pending.pop() {
            let mut named = Vec::new();
            ty.contains(&mut |t| {
                if let Type::Con { module, name } = t {
                    named.push((module.clone(), name.clone()));
                }
                false
            });
            for (module, name) in named {
                if !seen.insert((module.clone(), name.clone())) {
                    continue;
                }
                if let Some(Form::Alias {
                    params,
                    body,
                    opaque: false,
                }) = self.env.type_def(&module, &name).map(|d| &d.form)
                {
                    pending.push(body.clone());
                    aliases.push(Alias {
                        module,
                        name,
                        params: params.clone(),
                        body: body.clone(),
                    });
                }
            }
        }
        aliases
    }
}
