//! One-step conversions chosen only from settled nominal types.

use crate::source::Span;
use crate::types::Checker;
use crate::types::classes::{Dict, Match, Outcome, match_type, split};
use crate::types::lang::Lang;
use crate::types::ty::Type;
use crate::types::typing::{Coercion, range};

impl Checker<'_> {
    pub(super) fn coercion_types(&self, actual: &Type, expected: &Type) -> Option<(Type, Type)> {
        // A constructor application can have a whole-value bound around
        // another bound. Recheck it after normalizing the arguments, using
        // the same no-captures test as for a single qualifier.
        let endpoint = |ty: &Type| {
            let mut ty = self.conversion_type(ty);
            while let Type::Bounded { ty: inner, .. } = &ty {
                let reduced = self.bound_head(&ty);
                if reduced != **inner {
                    break;
                }
                ty = reduced;
            }
            ty
        };
        let (actual, expected) = (endpoint(actual), endpoint(expected));
        (nominal(&actual) && nominal(&expected) && actual != expected).then_some((actual, expected))
    }

    pub(super) fn insert_coercion(&mut self, actual: &Type, expected: &Type, span: Span) -> bool {
        let candidates: Vec<_> = self
            .env
            .instances()
            .filter_map(|instance| {
                if !instance.implicit {
                    return None;
                }
                let head = self.canon(&instance.head);
                let ((module, name), args) = split(&head)?;
                let [source, target] = args[..] else {
                    return None;
                };
                let mut subst = Vec::new();
                if match_type(source, actual, &mut subst) != Match::Yes
                    || match_type(target, expected, &mut subst) != Match::Yes
                {
                    return None;
                }
                let method = self.conversion_method(module, name)?;
                let premise = match instance.context.as_slice() {
                    [] => None,
                    [inner] => Some(inner.substitute(&subst)),
                    _ => return None,
                };
                Some((
                    method,
                    instance.module.clone(),
                    instance.name.clone(),
                    premise,
                ))
            })
            .collect();

        // Only the outer instance opts in. Its single, strictly smaller
        // premise uses ordinary evidence, even for an explicit-only leaf.
        let mut chosen = None;
        for (method, module, name, premise) in candidates {
            let mut args = Vec::new();
            if let Some(inner) = premise {
                let givens = self.closure_cached(&self.classes.givens);
                match self.entail(&self.canon(&inner), &givens, &mut Vec::new()) {
                    Outcome::Missing(..) => continue,
                    Outcome::Solved(Dict::Error)
                    | Outcome::Stuck
                    | Outcome::Conflict(..)
                    | Outcome::Budget(_) => return false,
                    Outcome::Solved(dict) => args.push(dict),
                }
            }
            if chosen.is_some() {
                return false;
            }
            chosen = Some(Coercion {
                method,
                dict: Dict::Instance { module, name, args },
            });
        }
        let Some(coercion) = chosen else {
            return false;
        };
        self.typing.coercions.insert(range(span), coercion);
        self.record_coercion_target(range(span), expected);
        true
    }
}

fn nominal(ty: &Type) -> bool {
    match ty {
        Type::Con { .. } => !ty.is_lang(Lang::Eff) && !ty.is_lang(Lang::Layer),
        Type::App { head, arg } => nominal(head) && nominal(arg),
        _ => false,
    }
}
