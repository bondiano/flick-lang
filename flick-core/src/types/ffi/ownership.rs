//! Ownership and cardinality contract checks for `foreign` declarations (`OWN-12`).

use flick_ir::{ForeignMode, Retention};

use crate::diagnostics::codes;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal;
use crate::types::Checker;
use crate::types::classes::ownership::binder_implicit_constraints;
use crate::types::classes::{Dict, Outcome};
use crate::types::lang::{self, Lang};
use crate::types::ty::{Binder, Type};
use crate::types::typing::ForeignInfo;

impl Checker<'_> {
    /// Validates ownership transfer, borrow retention, callback cardinality,
    /// pure-minting restrictions, and `reviewed` audit markers on `foreign` declarations.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_foreign_ownership(
        &mut self,
        decl: &Node,
        scheme: &Type,
        binders: &[Binder],
        params: &[Type],
        body: &Type,
        info: &ForeignInfo,
        retention: Option<Retention>,
        span: Span,
    ) {
        if lang::module_of(Lang::Dup).is_none() {
            return;
        }
        let mut givens: Vec<(Type, Dict)> = Vec::new();
        let var_tys: Vec<Type> = binders.iter().map(|b| Type::Var(b.name.clone())).collect();
        for c in binder_implicit_constraints(binders, &var_tys) {
            let shown = self.show_exact(&c);
            givens.push((c, Dict::Given(shown)));
        }
        if let Type::Forall { constraints, .. } = scheme {
            for c in constraints {
                let shown = self.show_exact(c);
                givens.push((c.clone(), Dict::Given(shown)));
            }
        }

        let mut involves_non_dup = false;
        for (i, param) in params.iter().enumerate() {
            if !matches!(
                self.check_ownership(param, &givens, Lang::Dup, &mut Vec::new(), 0),
                Outcome::Missing(..)
            ) {
                continue;
            }
            involves_non_dup = true;
            let is_owned = info.adapter.owned.contains(&i);
            let is_once = self.once_parts(param).is_some();
            if is_owned {
                continue;
            }
            let shown = self.show(param);
            if retention == Some(Retention::Owner) {
                let detail = if is_once {
                    format!(
                        "one-shot parameter {i} of type `{shown}` cannot be retained with `retention owner` without `owned {i}`"
                    )
                } else {
                    format!(
                        "non-duplicable parameter {i} of type `{shown}` cannot be retained with `retention owner` without `owned {i}`"
                    )
                };
                self.error(codes::F002, span, detail);
            } else if retention.is_none() {
                self.error(
                    codes::F002,
                    span,
                    format!(
                        "non-duplicable parameter {i} of type `{shown}` needs `owned {i}` (if consumed) or `retention call` (if borrowed for the call duration)"
                    ),
                );
            }
        }

        let result = self.result_of(body);
        let result_non_dup = matches!(
            self.check_ownership(&result, &givens, Lang::Dup, &mut Vec::new(), 0),
            Outcome::Missing(..)
        );
        if result_non_dup {
            involves_non_dup = true;
            let shown = self.show(&result);
            if info.mode == ForeignMode::Pure && params.is_empty() {
                self.error(
                    codes::F001,
                    span,
                    format!(
                        "a `foreign pure` constant cannot have non-duplicable type `{shown}`; create each owner through an effectful call (`foreign effect` with `->{{}}`)"
                    ),
                );
            } else if info.mode == ForeignMode::Pure && result.spine().0.is_lang(Lang::OwnedStorage)
            {
                self.error(
                    codes::F001,
                    span,
                    format!(
                        "a `foreign pure` function cannot mint mutable `Owned` storage `{shown}`; use `foreign effect` with `->{{}}`"
                    ),
                );
            }
        }

        if involves_non_dup
            && !self.is_trusted_foreign_source(decl)
            && !info.adapter.has_word("reviewed")
        {
            self.error(
                codes::F002,
                span,
                "external `foreign` declaration involving a non-duplicable (`linear`, `affine`, `Owned`, or `Once`) type requires `reviewed \"<fingerprint>\"` to audit host ownership behavior".to_owned(),
            );
        }
    }

    fn is_trusted_foreign_source(&self, decl: &Node) -> bool {
        let Some(source) = decl.nodes().find(|n| n.kind == K::ForeignSource) else {
            return true;
        };
        let strings: Vec<_> = source
            .child_tokens()
            .filter(|t| t.kind == K::String)
            .collect();
        match strings.as_slice() {
            [module, _export] => {
                let from = literal::string_value(module.text(self.text));
                from.starts_with("flick:")
            }
            [module]
                if decl.kind == K::ForeignGroup
                    && !source.child_tokens().any(|t| t.kind == K::Ident) =>
            {
                let from = literal::string_value(module.text(self.text));
                from.starts_with("flick:")
            }
            _ => false,
        }
    }
}
