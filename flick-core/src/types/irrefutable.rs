//! Patterns of `let` and of parameters must match every value. When one of
//! a local `let` does not, the fixes turn it into a tuple or into a `match`
//! over the rest of its block.

use std::fmt::Write;
use std::ops::Range;
use std::slice;

use super::Checker;
use super::bindings::let_parts;
use super::gadt::columns::Coverage;
use super::patterns::{Ctor, Pat};
use crate::diagnostics;
use crate::diagnostics::{Severity, codes};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::lang::Lang;
use crate::types::ty::Type;

impl Checker<'_> {
    /// A value of `ty` that `pat` misses, as an arm of a `match` on `ty`
    /// would: a pattern of an error at `Errors ε` misses the other errors
    /// of `ε`, which the error's own type does not show.
    fn missed(&self, pat: &Pat, ty: &Type, domain: &Pat) -> Option<Vec<Pat>> {
        let rows = [vec![pat.clone()]];
        self.useful_at(
            &rows,
            slice::from_ref(domain),
            slice::from_ref(ty),
            &Coverage::new(self),
        )
    }

    /// A pattern of `let` or of a parameter must match every value of `ty`.
    /// A local `let` comes with the statements after it in its block, for
    /// the fixes.
    pub fn irrefutable(
        &mut self,
        pat: &Pat,
        ty: &Type,
        node: &Node,
        binding: Option<(&Node, &[&Node])>,
    ) {
        if *pat == Pat::Wild {
            return;
        }
        let known = binding
            .and_then(|(decl, _)| let_parts(decl, self.text).body)
            .and_then(|value| self.variant_domain(value, ty));
        let domain = known.as_ref().unwrap_or(&Pat::Wild);
        let Some(witness) = self.missed(pat, ty, domain) else {
            return;
        };
        let shown = self.show_pat(&witness[0], false);
        let items = |n: usize| {
            if n == 1 {
                "1 item".to_owned()
            } else {
                format!("{n} items")
            }
        };
        let message = match pat {
            Pat::Ctor(Ctor::List(n), _) => format!(
                "a list can have any length, but this pattern matches only lists of {}, \
                 not `{shown}`; use `match` to handle every length, or a tuple if the length is fixed",
                items(*n)
            ),
            Pat::Ctor(Ctor::ListRest(n), _) => format!(
                "a list can have any length, but this pattern matches only lists of at least {}, \
                 not `{shown}`; use `match` to handle every length",
                items(*n)
            ),
            _ if shown == "_" => {
                "this pattern does not match every value; use `match` to handle every case"
                    .to_owned()
            }
            _ => format!("this pattern does not match `{shown}`; use `match` to handle every case"),
        };
        let mut diagnostic = diagnostics::Diagnostic::error(codes::T009, message, self.span(node));
        if let Some((decl, rest)) = binding {
            let value = let_parts(decl, self.text).body;
            if let Some(edits) = self.tuple_fix(node, value) {
                diagnostic = diagnostic.with_fix(|| ("use a tuple", edits));
            }
            if let Some(edit) = self.match_fix((pat, ty, domain), node, decl, value, rest) {
                diagnostic = diagnostic.with_fix(|| ("use `match`", vec![edit]));
            }
        }
        self.diagnostics.push(diagnostic);
    }

    /// `let assert`: only in a block, where a project allows it, and with a
    /// pattern that may miss a value of `ty`. `rest` is `None` at the top
    /// level.
    pub fn let_assert(
        &mut self,
        (pat, ty): (&Pat, &Type),
        pattern: &Node,
        decl: &Node,
        rest: Option<&[&Node]>,
    ) {
        let Some(kw) = decl.child_tokens().find(|t| t.kind == K::AssertKw) else {
            return;
        };
        let span = Span::new(self.file, kw.start, kw.end);
        let Some(rest) = rest else {
            self.error(
                codes::T026,
                span,
                "`let assert` is only for a block: a module does not fail while it loads",
            );
            return;
        };
        // its failure names the place of the `assert`
        self.want(Type::lang(Lang::CallSite), span);
        let value = let_parts(decl, self.text).body;
        let known = value.and_then(|v| self.variant_domain(v, ty));
        let domain = known.as_ref().unwrap_or(&Pat::Wild);
        let irrefutable = self.missed(pat, ty, domain).is_none();
        let mut diagnostic = if self.options.no_let_assert {
            let help = if irrefutable {
                "this pattern matches every value, use `let`"
            } else {
                "handle missing cases with `let ... else` or `match`"
            };
            diagnostics::Diagnostic::error(
                codes::T027,
                format!(
                    "`let assert` is not allowed in this project (`[lint] no-let-assert` defaults to true); {help}"
                ),
                span,
            )
        } else if irrefutable {
            diagnostics::Diagnostic::new(
                codes::T025,
                Severity::Warning,
                "this pattern matches every value: `let assert` cannot fail, use `let`",
            )
            .with_span(span)
        } else {
            return;
        };
        if irrefutable {
            diagnostic = diagnostic.with_fix(|| {
                let end =
                    kw.end + u32::from(self.text.as_bytes().get(kw.end as usize) == Some(&b' '));
                let mut edits = vec![diagnostics::Edit {
                    span: Span::new(self.file, kw.start, end),
                    replacement: String::new(),
                }];
                // Only an assertion can have an `as "message"` suffix.
                if let Some(as_kw) = decl.child_tokens().find(|t| t.kind == K::AsKw)
                    && let Some(message) = decl.child_tokens().find(|t| t.kind == K::String)
                {
                    let start =
                        as_kw.start - u32::from(self.text[..as_kw.start as usize].ends_with(' '));
                    edits.push(diagnostics::Edit {
                        span: Span::new(self.file, start, message.end),
                        replacement: String::new(),
                    });
                }
                ("use `let`", edits)
            });
        } else if let Some(edit) = self.match_fix((pat, ty, domain), pattern, decl, value, rest) {
            diagnostic = diagnostic.with_fix(|| ("use `match`", vec![edit]));
        }
        self.diagnostics.push(diagnostic);
    }

    /// `let p = e` and the rest of its block become `match e with | p -> rest`,
    /// the rest one level deeper, then an arm `-> todo` for each value `p` misses.
    fn match_fix(
        &self,
        (pat, ty, domain): (&Pat, &Type, &Pat),
        pattern: &Node,
        decl: &Node,
        value: Option<&Node>,
        rest: &[&Node],
    ) -> Option<diagnostics::Edit> {
        let (start, end) = decl.range();
        let rest_end = rest.last()?.range().1;
        let line = self.text[..start as usize].rfind('\n').map_or(0, |i| i + 1);
        let indent = &self.text[line..start as usize];
        let value = &self.text[range(value?)];
        let after = &self.text[end as usize..rest_end as usize];
        // a type annotation has no place in an arm; moving a multiline string would change it
        let simple = indent.trim().is_empty()
            && let_parts(decl, self.text).header.is_none()
            && !value.contains('\n')
            && !after.contains("\"\"\"");
        if !simple {
            return None;
        }
        let mut text = format!(
            "match {value} with\n{indent}| {} ->",
            &self.text[range(pattern)]
        );
        let mut lines = after.split('\n');
        text.push_str(lines.next().unwrap_or_default());
        for l in lines {
            text.push('\n');
            if !l.trim().is_empty() {
                text.push_str("  ");
            }
            text.push_str(l);
        }
        // lists of every other length are not worth an arm each
        let tys = if *domain == Pat::Wild {
            &[][..]
        } else {
            slice::from_ref(ty)
        };
        let missing = match self.missing_at(vec![vec![pat.clone()]], tys, 1, domain) {
            (missing, true) => missing,
            (_, false) => vec!["_".to_owned()],
        };
        for m in missing {
            let _ = write!(text, "\n{indent}| {m} -> todo");
        }
        Some(diagnostics::Edit {
            span: Span::new(self.file, start, rest_end),
            replacement: text,
        })
    }

    /// `let [a, b] = [x, y]` becomes `let (a, b) = (x, y)`.
    fn tuple_fix(&self, pattern: &Node, block: Option<&Node>) -> Option<Vec<diagnostics::Edit>> {
        let [value] = block?.nodes().collect::<Vec<_>>()[..] else {
            return None;
        };
        let n = pattern.nodes().count();
        let fits = pattern.kind == K::ListPat
            && value.kind == K::ListExpr
            && n >= 2
            && value.nodes().count() == n
            && pattern.nodes().all(|c| c.kind != K::RestPat);
        if !fits {
            return None;
        }
        let edit = |at: u32, text: &str| diagnostics::Edit {
            span: Span::new(self.file, at, at + 1),
            replacement: text.to_owned(),
        };
        Some(
            [pattern, value]
                .iter()
                .flat_map(|n| {
                    let (start, end) = n.range();
                    [edit(start, "("), edit(end - 1, ")")]
                })
                .collect(),
        )
    }
}

fn range(node: &Node) -> Range<usize> {
    let (start, end) = node.range();
    start as usize..end as usize
}

#[cfg(test)]
#[path = "irrefutable_tests.rs"]
mod tests;
