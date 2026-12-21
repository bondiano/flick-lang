//! A local applied before its type is known is taken for a pure function,
//! `let run = fun h -> h ()` / `run f`. When a runtime function then meets
//! that arrow, the mismatch points at the local and offers the annotation it
//! needs.

use std::{iter, mem};

use super::Checker;
use super::bindings::LetParts;
use super::sugar_lints::unparen;
use super::ty::Type;
use crate::diagnostics::{Edit, codes};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

pub(super) struct Assumption {
    arrow: Type,
    name: String,
    at: u32,
    /// A diagnostic already explained this assumption. Later diagnostics
    /// can reuse it when they know the binder they are checking.
    reported: bool,
}

impl Checker<'_> {
    /// Notes that `head`, applied with no type known, was taken for `arrow`.
    pub(super) fn assume_pure(&mut self, head: &Node, arrow: &Type) {
        let (start, end) = head.range();
        let name = &self.text[start as usize..end as usize];
        let found = match head.kind {
            K::NameExpr => self.cx.locals.iter().rposition(|l| l.name == name),
            // a section's parameter, applied, is taken for pure as a `fun`'s is
            K::HoleExpr | K::PlaceholderExpr => (self.cx.hole_locals.iter().rev())
                .find(|(at, _)| *at == (start, end))
                .map(|&(_, index)| index),
            _ => return,
        };
        if let Some(at) = found.and_then(|i| self.cx.locals[i].at) {
            self.cx.assumed_pure.push(Assumption {
                arrow: arrow.clone(),
                name: name.to_owned(),
                at,
                reported: false,
            });
        }
    }

    /// Notes where the stages of a local function bind their parameters.
    pub(super) fn note_local_params(&mut self, at: u32, parts: &LetParts) {
        let lambda = parts.body.and_then(only_lambda);
        let section_hole = parts.body.and_then(only_section_hole);
        if parts.params.is_empty() && lambda.is_none() && section_hole.is_none() {
            return;
        }
        let binders = parts
            .params
            .iter()
            .copied()
            .chain(lambda.into_iter().flat_map(lambda_params))
            .map(binder)
            .chain(section_hole.into_iter().map(Some))
            .collect();
        self.cx.local_params.insert(at, binders);
    }

    /// Checks an argument of `head` with `check`: when it is the `i`th of a
    /// local function or a `fun`, a mismatch with `param` is explained at
    /// that function's parameter.
    pub(super) fn meeting_parameter<T>(
        &mut self,
        head: &Node,
        i: usize,
        param: &Type,
        check: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let parameter = self.parameter_binder(head, i).map(|at| (at, param.clone()));
        let outer = mem::replace(&mut self.cx.parameter, parameter);
        let checked = check(self);
        self.cx.parameter = outer;
        checked
    }

    /// Where the `i`th parameter of `head` is bound, when `head` is a local
    /// function without a signature or a `fun`.
    fn parameter_binder(&self, mut head: &Node, mut i: usize) -> Option<u32> {
        loop {
            head = unparen(head);
            if head.kind != K::AppExpr {
                break;
            }
            let mut parts = head.nodes();
            head = parts.next()?;
            let mut arg_count = 0;
            let mut hole_pos = None;
            for argument in parts {
                if argument.kind == K::Children {
                    return None;
                }
                if argument.kind == K::HoleExpr {
                    hole_pos = Some(arg_count);
                }
                arg_count += 1;
            }
            if let Some(pos) = hole_pos {
                i = if i == 0 { pos } else { arg_count + i - 1 };
            } else {
                i += arg_count;
            }
        }
        match head.kind {
            K::FunExpr => lambda_params(head).nth(i).and_then(binder),
            K::NameExpr => {
                let mut tokens = head.child_tokens().filter(|t| t.kind != K::Dot);
                let (Some(token), None) = (tokens.next(), tokens.next()) else {
                    return None;
                };
                let (name, generated) = (token.text(self.text), token.start >= self.generated);
                let local = (self.cx.locals.iter())
                    .rfind(|l| l.name == name && l.generated == generated)?;
                *self.cx.local_params.get(&local.at?)?.get(i)?
            }
            _ => None,
        }
    }

    /// Whether `expected` matches an unannotated local arrow assumed pure on
    /// application, so a definitely-effectful argument reports `FLICK-T003`
    /// with the binder note and annotation fix rather than plain `FLICK-E002`.
    pub(super) fn is_assumed_pure(&self, expected: &Type) -> bool {
        let plain = super::report::uncaptured(&self.zonk(expected));
        self.find_assumed_pure(&plain).is_some()
    }

    fn find_assumed_pure(&self, expected: &Type) -> Option<usize> {
        let parameter = (self.cx.parameter.as_ref())
            .filter(|(_, ty)| super::report::uncaptured(&self.zonk(ty)) == *expected);
        if let Some((binder, _)) = parameter {
            // Every use of this parameter can point to the same binding.
            self.cx
                .assumed_pure
                .iter()
                .position(|assumption| assumption.at == *binder)
        } else {
            self.arrow_without_parameter(expected)
        }
    }

    /// When `expected`, a pure arrow taken for a local, met the runtime
    /// function `actual`: the `FLICK-T003` just reported at `span` says so at
    /// the local's binder and offers to annotate it.
    pub(super) fn explain_assumed_pure(
        &mut self,
        actual: &Type,
        expected: &Type,
        source_types: (&Type, &Type),
        span: Span,
    ) {
        let runtime = matches!(
            actual,
            Type::Fun { effects, stage, .. } if effects.is_some() || !stage.is_pure()
        );
        if !runtime
            || !matches!(
                expected,
                Type::Fun { effects: None, stage, .. } if stage.is_pure()
            )
        {
            return;
        }
        if !self
            .diagnostics
            .last()
            .is_some_and(|d| d.code == codes::T003 && d.span == Some(span))
        {
            return;
        }
        let Some(index) = self.find_assumed_pure(expected) else {
            return;
        };
        let assumption = &mut self.cx.assumed_pure[index];
        assumption.reported = true;
        let (name, at) = (assumption.name.clone(), assumption.at);
        let mut last = self.diagnostics.pop().expect("the T003 just reported");
        let end = at + u32::try_from(name.len()).expect("source fits in u32");
        let binder = Span::new(self.file, at, end);
        let show_side = |t: &Type| {
            let plain = super::report::uncaptured(&self.zonk(t));
            if matches!(plain, Type::Forall { .. }) {
                self.show_exact_written(&plain)
            } else {
                self.show_written(&plain)
            }
        };
        let (found_msg, expected_msg) = (show_side(source_types.0), show_side(source_types.1));
        last.message = format!("expected `{expected_msg}`, found `{found_msg}`");
        let note =
            format!("`{name}` has no type written, so applying it took it for a pure function");
        let mut last = last.with_related(binder, note);
        // A let header takes its parameter's type in the signature (T005), and
        // an anonymous section hole `_` cannot take an inline type annotation.
        if name != "_" && !self.root.is_some_and(|root| let_parameter(root, at)) {
            last = last.with_fix(|| {
                let shown = self.show_written(actual);
                (
                    format!("annotate `{name}` with the runtime function it is given"),
                    vec![Edit {
                        span: binder,
                        replacement: format!("({name} : {shown})"),
                    }],
                )
            });
        }
        self.diagnostics.push(last);
    }

    /// Uses arrow shape when the callee has no source parameter and one
    /// assumption matches. A previously explained assumption can only
    /// be reused through its source binder.
    fn arrow_without_parameter(&self, expected: &Type) -> Option<usize> {
        let mut matches = self
            .cx
            .assumed_pure
            .iter()
            .enumerate()
            .filter(|(_, assumption)| {
                !assumption.reported
                    && super::report::uncaptured(&self.zonk(&assumption.arrow)) == *expected
            });
        let (index, _) = matches.next()?;
        matches.next().is_none().then_some(index)
    }
}

/// A function body consisting of a lambda, with optional parentheses.
fn only_lambda(body: &Node) -> Option<&Node> {
    let mut statements = body.nodes();
    let node = unparen(statements.next()?);
    (node.kind == K::FunExpr && statements.next().is_none()).then_some(node)
}

/// A function body consisting of a single-parameter anonymous section (`(_ ())`),
/// returning the start offset of its first hole (`_` or `_1`).
fn only_section_hole(body: &Node) -> Option<u32> {
    let mut statements = body.nodes();
    let node = unparen(statements.next()?);
    if node.kind != K::SectionExpr || statements.next().is_some() {
        return None;
    }
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if matches!(cur.kind, K::HoleExpr | K::PlaceholderExpr) {
            return Some(cur.range().0);
        }
        for child in cur.nodes().collect::<Vec<_>>().into_iter().rev() {
            stack.push(child);
        }
    }
    None
}

/// The parameters of a lambda and of each lambda it immediately returns.
fn lambda_params(lambda: &Node) -> impl Iterator<Item = &Node> {
    iter::successors(Some(lambda), |node| {
        node.nodes()
            .find(|child| child.kind == K::Block)
            .and_then(only_lambda)
    })
    .flat_map(|node| node.nodes().filter(|n| super::patterns::is_pattern(n.kind)))
}

/// Whether the binder at `at` belongs to a named function's let header.
fn let_parameter(mut node: &Node, at: u32) -> bool {
    while let Some(child) = node.nodes().find(|child| {
        let (start, end) = child.range();
        start <= at && at < end
    }) {
        if node.kind == K::LetDecl && child.kind == K::Params {
            return true;
        }
        node = child;
    }
    false
}

/// Where the parameter `pattern` binds its name, when it is one.
fn binder(pattern: &Node) -> Option<u32> {
    let pattern = match pattern.kind {
        K::ParenPat => pattern.nodes().next()?,
        _ => pattern,
    };
    (pattern.kind == K::VarPat)
        .then(|| pattern.child_tokens().find(|t| t.kind == K::Ident))?
        .map(|t| t.start)
}

#[cfg(test)]
#[path = "assumed_pure_tests.rs"]
mod tests;
