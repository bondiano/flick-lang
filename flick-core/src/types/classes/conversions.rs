//! Admission of conversion instances, including the explicit companion
//! of a standard From instance. Ordinary coherence checks apply to both.

use super::matching::{Match, Subst, match_type_for_vars};
use super::{Dict, Outcome, has_metas, split};
use crate::diagnostics::{Diagnostic, codes};
use crate::source::Span;
use crate::types::Checker;
use crate::types::env::Instance;
use crate::types::lang::{self, Lang};
use crate::types::ty::Type;

impl Checker<'_> {
    /// The sole method of a class that can convert its first type to its second.
    pub(in crate::types) fn conversion_method(&self, module: &str, name: &str) -> Option<String> {
        let info = self.class_info(module, name)?;
        let [first, second] = &info.params[..] else {
            return None;
        };
        let [method] = &info.methods[..] else {
            return None;
        };
        let args = [Type::Var(first.clone()), Type::Var(second.clone())];
        let ty = self.method_type(module, method, &info.params, &args)?;
        let Type::Fun {
            param,
            effects: None,
            result,
            ..
        } = self.conversion_type(&ty)
        else {
            return None;
        };
        (param.as_ref() == &args[0] && result.as_ref() == &args[1]).then(|| method.clone())
    }

    pub(super) fn admit_implicit(&mut self, instance: &Instance, span: Span) -> bool {
        let valid = split(&instance.head).is_some_and(|(class, args)| {
            let [source, target] = args[..] else {
                return false;
            };
            if source == target || self.conversion_method(class.0, class.1).is_none() {
                return false;
            }
            if instance.vars.is_empty() && instance.context.is_empty() {
                return !instance.head.contains(&mut |t| {
                    matches!(
                        t,
                        Type::Var(_) | Type::Meta(_) | Type::Skolem(_) | Type::Error
                    )
                });
            }
            // C a b => C (F a) (F b) removes exactly one nominal layer
            // from each endpoint. No variable can come from the premise.
            let [premise] = &instance.context[..] else {
                return false;
            };
            let (Some((left, xs)), Some((right, ys))) = (split(source), split(target)) else {
                return false;
            };
            left == right
                && matches!(xs.as_slice(), [Type::Var(_)])
                && matches!(ys.as_slice(), [Type::Var(_)])
                && split(premise).is_some_and(|(inner, args)| {
                    inner == class && args.as_slice() == [xs[0], ys[0]]
                })
        });
        if !valid {
            self.error(
                codes::C014,
                span,
                "`@implicit` needs two different ground types, no context (or a rule `C a b => C (F a) (F b)` for a nominal container), and a two-parameter class with exactly one pure method `a -> b`".to_owned(),
            );
        }
        valid
    }

    /// Aliases expanded and qualifiers dropped only where they hold nothing,
    /// so a value that may capture never matches.
    pub(in crate::types) fn conversion_type(&self, ty: &Type) -> Type {
        self.expand_all_borrowed(&self.zonk(ty), &Self::borrowed_bound_head, &mut Vec::new())
    }

    /// Reverse the head once, retaining the already checked premises. There is
    /// no equal-sized From premise for the solver to follow. Publish the new
    /// head like any other so a downstream importer checks both kinds together.
    pub(super) fn declare_into_companion(
        &mut self,
        from: &Instance,
        source: &Type,
        target: &Type,
        span: Span,
    ) {
        let Some(role) = lang::table().find(Lang::Into) else {
            return;
        };
        let Some(info) = self.class_info(&role.module, &role.name) else {
            return;
        };
        let args = [source.clone(), target.clone()];
        let head = Type::apps(Type::lang(Lang::Into), args.clone());
        let companion = Instance {
            name: self.instance_name(&head),
            head,
            implicit: false,
            ..from.clone()
        };
        if !self.conflicts(&companion, &info, &args, span) {
            self.typing
                .from_companions
                .insert(from.name.clone(), companion.name.clone());
            self.env.add_instance(companion);
        }
    }

    /// Also validate imported heads before they can silently lose to identity.
    pub(super) fn reserved_identity(
        &mut self,
        conversion: Option<Lang>,
        instance: &Instance,
        args: &[Type],
        span: Span,
    ) -> bool {
        if !matches!(conversion, Some(Lang::Into | Lang::From)) || !matches!(args, [a, b] if a == b)
        {
            return false;
        }
        let name = &instance.name;
        self.diagnostics.push(
            Diagnostic::error(
                codes::C003,
                format!("`{name}` conflicts with the identity conversion: `Into t t` is reserved for returning the input unchanged"),
                span,
            )
            .with_fix(|| {
                ("remove the instance, or give a value-changing operation its own function or a distinct nominal target type", Vec::new())
            }),
        );
        true
    }
}

/// An already equal pair uses a value, never a unifying instance head.
/// Wait if inference could still make the endpoints equal. An unknown
/// argument in Box None -> Token cannot do so, so keep searching there.
pub(super) fn identity(args: &[Type]) -> Option<Outcome> {
    let [a, b] = args else { return None };
    if a == b {
        let id = lang::table().find(Lang::IntoIdentity)?;
        return Some(Outcome::Solved(Dict::Value {
            module: id.module.clone(),
            name: id.name.clone(),
        }));
    }
    ((has_metas(a) || has_metas(b))
        && match_type_for_vars(&[], a, b, &mut Subst::new()) != Match::No)
        .then_some(Outcome::Stuck)
}
