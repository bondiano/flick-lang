//! A section or an application hole written as the explicit function it
//! stands for: `(_2 - _1)` becomes `fun a b -> b - a`, `(10 /)` becomes
//! `fun x -> 10 / x` and `f a _ c` becomes `fun x -> f a x c`. The checker
//! types and lowers each as exactly that function, so the rewrite keeps the
//! program's meaning; it lengthens the code, so it is never applied unasked.

use super::super::sections::{explicit, fun_body_uses, inner_owners, nested_function};
use super::super::{Ide, tree};
use super::{Action, edit};
use crate::diagnostics::codes;
use crate::source::FileId;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer;
use crate::types::{app_hole, format_section_text, section_placeable};

impl Ide<'_> {
    /// Shorten a `fun` around `offset` to an anonymous or numbered section
    /// (`(_2 - _1)`, `(if _1 > 0 then _1 else 0)`, `({ ..._1; a = _1.a + 1 })`)
    /// when `FLICK-T097` does not already offer a canonical quick fix for it.
    pub(super) fn shorten_to_section(&self, file: FileId, offset: u32) -> Option<Action> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let at = path.iter().rposition(|n| n.kind == K::FunExpr)?;
        let fun = path[at];
        let (fun_start, fun_end) = fun.range();
        let reported = (self.analysis.diagnostics.iter()).any(|d| {
            d.code == codes::T097
                && d.span
                    .is_some_and(|s| s.file == file && s.start <= fun_start && fun_end <= s.end)
        });
        if reported || fun.tokens().iter().any(|t| t.kind.is_comment()) {
            return None;
        }
        let (body, uses) = fun_body_uses(fun, text)?;
        if uses.is_empty()
            || uses.len() > 2
            || uses.iter().any(Vec::is_empty)
            || body.text(text).contains('\n')
            || uses.iter().flatten().any(|&r| r == body.range())
        {
            return None;
        }
        let anonymous =
            uses.len() == 1 && uses[0].len() == 1 && section_placeable(body, uses[0][0], true);
        if !anonymous
            && !uses
                .iter()
                .flatten()
                .all(|&r| section_placeable(body, r, false))
        {
            return None;
        }
        let replacement = format_section_text(text, body, &uses, anonymous);
        let target = path
            .get(at.wrapping_sub(1))
            .copied()
            .filter(|p| p.kind == K::ParenExpr && p.nodes().count() == 1)
            .unwrap_or(fun);
        let (start, end) = target.range();
        Some(Action {
            title: format!("shorten to section `{replacement}`"),
            kind: "refactor.rewrite",
            edits: vec![edit(file, start, end, replacement)],
        })
    }

    /// The innermost section or application with a hole around `offset`,
    /// written as a `fun` with parameters no name in scope has.
    pub(super) fn expand_section(&self, file: FileId, offset: u32) -> Option<Action> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let at = path.iter().rposition(|n| {
            matches!(n.kind, K::SectionExpr | K::OperatorSection) || app_hole(n).is_some()
        })?;
        let node = path[at];
        let taken: Vec<String> = (self.complete_names(file, offset, None).into_iter())
            .map(|c| c.label)
            .collect();
        let (params, body) = explicit(node, text, &taken)?;
        let function = format!("fun {} -> {body}", params.join(" "));
        // a section's parentheses stay; an application gets some unless it
        // has them already
        let grouped = node.kind == K::AppExpr
            && path
                .get(at.wrapping_sub(1))
                .is_some_and(|p| p.kind == K::ParenExpr);
        let replacement = if grouped {
            function
        } else {
            format!("({function})")
        };
        let (start, end) = node.range();
        let written = node.text(text);
        Some(Action {
            title: format!("write `{written}` as a function"),
            kind: "refactor.rewrite",
            edits: vec![edit(file, start, end, laid_out(&written, replacement))],
        })
    }

    /// The innermost section around `offset` and the sections inside it,
    /// each written as its `fun`: `(_1 + List.length (List.map (_ * 2) xs))`
    /// becomes `fun a -> a + List.length (List.map (fun x -> x * 2) xs)`.
    pub(super) fn expand_nested(&self, file: FileId, offset: u32) -> Option<Action> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let section = *path.iter().rev().find(|n| n.kind == K::SectionExpr)?;
        let mut inner = Vec::new();
        inner_owners(section, &mut inner);
        if inner.is_empty() {
            return None;
        }
        let mut taken: Vec<String> = (self.complete_names(file, offset, None).into_iter())
            .map(|c| c.label)
            .collect();
        let function = nested_function(section, text, &mut taken)?;
        let (start, end) = section.range();
        let written = section.text(text);
        Some(Action {
            title: format!("write `{written}` and the sections in it as functions"),
            kind: "refactor.rewrite",
            edits: vec![edit(
                file,
                start,
                end,
                laid_out(&written, format!("({function})")),
            )],
        })
    }
}

/// `replacement` for `written`, with each later line moved right as far as
/// the first line grew: what was laid out under the first line stays under
/// it, so the arms of a `catch` stay past the `fun` written before them.
/// A line inside a string or a block comment keeps its text.
fn laid_out(written: &str, replacement: String) -> String {
    let first = |s: &str| s.lines().next().map_or(0, |l| l.chars().count());
    let grown = first(&replacement).saturating_sub(first(written));
    if grown == 0 || !replacement.contains('\n') {
        return replacement;
    }
    let (tokens, _) = lexer::lex(&replacement, FileId::default());
    let quoted = |at: usize| {
        tokens.iter().any(|t| {
            matches!(
                t.kind,
                K::String | K::StringStart | K::StringMid | K::StringEnd | K::BlockComment
            ) && (t.start as usize) < at
                && at < t.end as usize
        })
    };
    let pad = " ".repeat(grown);
    let mut out = String::with_capacity(replacement.len() + pad.len());
    for (at, c) in replacement.char_indices() {
        out.push(c);
        // a blank line stays blank
        if c == '\n'
            && !matches!(
                replacement[at + 1..].chars().next(),
                None | Some('\n' | '\r')
            )
            && !quoted(at)
        {
            out.push_str(&pad);
        }
    }
    out
}
