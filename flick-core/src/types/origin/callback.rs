//! Trace a failed call result back through inline callbacks. The name's
//! pending type is the instance recorded *before* checking its arguments.
//! Its original meta IDs still say which parts came from the same variable,
//! even when several variables have since been solved to the same type.

use crate::diagnostics::{Related, Severity, codes};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::sugar::{on_use_application, use_parts};
use crate::types::bindings::let_parts;
use crate::types::classes::{Match, match_type_for_vars};
use crate::types::generalize::{metas_of, replace_metas};
use crate::types::sugar_lints::{piped, unparen};
use crate::types::{Binder, Checker, Kind, Type, patterns};

impl Checker<'_> {
    #[cold]
    pub(in crate::types) fn explain_callback_return(
        &mut self,
        node: &Node,
        actual: &Type,
        expected: &Type,
        fresh: u32,
        since: usize,
    ) {
        let Some((error, earlier)) = self.diagnostics[since..].split_last() else {
            return;
        };
        if error.code != codes::T003
            || error.incomplete()
            || error.span != Some(self.span(node))
            || earlier.iter().any(|d| d.severity == Severity::Error)
        {
            return;
        }
        let index = since + earlier.len();
        let expected = self.canon(expected);
        if let Some(note) = self.callback_origin(node, &self.canon(actual), &expected, fresh) {
            self.diagnostics[index].related.push(note);
        }
    }

    fn callback_origin(
        &self,
        node: &Node,
        actual: &Type,
        expected: &Type,
        fresh: u32,
    ) -> Option<Related> {
        let node = unparen(node);
        if node.kind == K::UseStmt {
            return on_use_application(node, |app| {
                self.callback_origin(app, actual, expected, fresh)
            });
        }
        let mut args = Vec::new();
        let head = arguments(node, &mut args)?;
        if actual == expected || !args.iter().any(|a| unparen(a).kind == K::FunExpr) {
            return None;
        }
        let at = head.range();
        let (_, ty) = self
            .typing
            .pending_types
            .iter()
            .rev()
            .find(|(r, _)| *r == at)?;
        let (params, result) = stages(ty, args.len())?;
        if self.canon(result) != *actual {
            return None;
        }
        let vars = metas_of(result);
        for (i, arg) in args.iter().enumerate() {
            let lambda = unparen(arg);
            if lambda.kind != K::FunExpr {
                continue;
            }
            let arity = lambda
                .nodes()
                .filter(|n| patterns::is_pattern(n.kind))
                .count();
            let Some((inputs, output)) = stages(params[i], arity) else {
                continue;
            };
            // A variable shared with another argument or an input of this
            // callback may already be fixed independently of its return value.
            let mut owned = metas_of(output);
            owned.retain(|&m| {
                let mentions = |t: &Type| t.contains(&mut |t| t.inference_meta_root() == Some(m));
                m >= fresh
                    && vars.contains(&m)
                    && self.store.is_value_meta(m)
                    && !inputs.iter().any(|ty| mentions(ty))
                    && !params
                        .iter()
                        .enumerate()
                        .any(|(j, ty)| j != i && mentions(ty))
            });
            let Some(wanted) = self.callback_expected(result, output, &owned, expected) else {
                continue;
            };
            let body = lambda.nodes().find(|n| n.kind == K::Block)?;
            let tail = self.callback_tail(body)?;
            let returned = self.canon(output);
            if let Some(inner) = self.callback_origin(tail, &returned, &wanted, fresh) {
                return Some(inner);
            }
            // When the next call has an unrelated mismatch, stop on its
            // header. The rest of a nested `use` belongs to *its* callback.
            let span = if tail.kind == K::UseStmt {
                Span::new(self.file, tail.range().0, use_parts(tail).value?.range().1)
            } else {
                self.span(tail)
            };
            return Some(Related {
                span,
                message: format!("this callback returns `{}` here", self.show(output)),
            });
        }
        None
    }

    /// A `let … else` can return from either the fallback or the rest of
    /// the block. Only an impossible pattern leaves a single return site.
    fn callback_tail<'a>(&self, block: &'a Node) -> Option<&'a Node> {
        let mut tail = None;
        for stmt in block.nodes() {
            if stmt.kind == K::LetDecl && stmt.has_token(K::ElseKw) {
                if !self.typing.dead_arms.contains(&stmt.range()) {
                    return None;
                }
                return self.callback_tail(let_parts(stmt, self.text).fallback?);
            }
            tail = Some(stmt);
        }
        tail
    }

    /// Only name a callback if changing its result alone could make the
    /// *whole* call fit. Match a copy with private pattern variables, so
    /// building a diagnostic cannot solve any of the program's variables.
    fn callback_expected(
        &self,
        result: &Type,
        output: &Type,
        owned: &[u32],
        expected: &Type,
    ) -> Option<Type> {
        if owned.is_empty() {
            return None;
        }
        let binders: Vec<_> = owned
            .iter()
            .map(|m| Binder::new(format!("$callback{m}"), Kind::Type))
            .collect();
        let vars: Vec<_> = owned
            .iter()
            .zip(&binders)
            .map(|(&m, b)| (m, Type::Var(b.name.clone())))
            .collect();
        let pattern = self.canon(&replace_metas(result, &vars));
        let mut subst = Vec::new();
        if match_type_for_vars(&binders, &pattern, expected, &mut subst) != Match::Yes
            || subst.is_empty()
            || pattern.substitute(&subst) != *expected
        {
            return None;
        }
        Some(self.canon(&replace_metas(output, &vars)).substitute(&subst))
    }
}

/// Read the same applications through parentheses and either pipe. Follow
/// only the function, never an earlier stage on the input side of a pipe.
fn arguments<'a>(node: &'a Node, args: &mut Vec<&'a Node>) -> Option<&'a Node> {
    let node = unparen(node);
    if let Some((function, arg)) = piped(node) {
        let head = arguments(function, args)?;
        args.push(arg);
        return Some(head);
    }
    if node.kind != K::AppExpr {
        return Some(node);
    }
    let mut parts = node.nodes();
    let head = arguments(parts.next()?, args)?;
    for arg in parts {
        // Sections and child blocks elaborate into different calls.
        if matches!(arg.kind, K::HoleExpr | K::Children) {
            return None;
        }
        args.push(arg);
    }
    Some(head)
}

/// Peel exactly the written arguments. A function may itself return a function.
fn stages(mut ty: &Type, arity: usize) -> Option<(Vec<&Type>, &Type)> {
    let mut params = Vec::with_capacity(arity);
    while params.len() < arity {
        let (param, result) = super::stage(ty)?;
        params.push(param);
        ty = result;
    }
    Some((params, ty))
}
