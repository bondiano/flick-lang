//! Replace a match on a binding of the outer pattern by more specific arms.
//! The outer subject stays in place and the inner subject is just a local read.

use super::super::{Ide, tree};
use super::function_clauses::{only_child, pattern_rows, subject_binders, unparen};
use super::orelse::has_error;
use super::{Action, edit, indent_at, starts_line};
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

impl Ide<'_> {
    pub(super) fn collapse_match(&self, file: FileId, offset: u32) -> Option<Action> {
        let module = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&module.tree, offset);
        let (outer, arm, inner) = path
            .iter()
            .rev()
            .filter(|n| n.kind == K::MatchExpr)
            .find_map(|outer| {
                let (arm, inner) = selected(outer, offset)?;
                Some((*outer, arm, inner))
            })?;
        if has_error(outer) || self.has_error_in(file, outer.range()) {
            return None;
        }
        let mut children = inner.nodes();
        let subject = unparen(children.next()?, K::ParenExpr)?;
        let binders = subject_binders(module, subject, text)?;
        let arms: Vec<_> = children.collect();
        let pattern = arm.nodes().next()?;
        // An alternative can bind a different payload on a second attempt.
        // An alias or list rest is a binding site, not a pattern position.
        if pattern
            .tokens()
            .iter()
            .any(|t| matches!(t.kind, K::Pipe | K::AsKw | K::DotDotDot))
            || pattern.text(text).contains('\n')
            || arms.iter().any(|a| a.kind != K::MatchArm)
        {
            return None;
        }
        let rows = pattern_rows(arm, module, text, &[pattern], &binders, &arms)?;
        let (start, end) = arm.range();
        let replacement = render(text, arm, &arms, &rows)?;
        let edits = vec![edit(file, start, end, replacement)];
        if !self.checked_fix(file, &edits, edits[0].span) {
            return None;
        }
        Some(Action {
            title: "Collapse nested match".to_owned(),
            kind: "refactor.rewrite",
            edits,
        })
    }
}

/// A cursor on the outer match needs a unique nested match. On an arm or
/// its inner match header the cursor selects that arm directly.
fn selected(outer: &Node, offset: u32) -> Option<(&Node, &Node)> {
    let header = offset <= outer.child_tokens().find(|t| t.kind == K::WithKw)?.end;
    let mut choices = outer.nodes().filter_map(|arm| {
        if arm.kind != K::MatchArm
            || (!header && !(arm.range().0..=arm.range().1).contains(&offset))
        {
            return None;
        }
        // Duplicating an outer guard could evaluate it more than once.
        let block = arm.nodes().nth(1).filter(|n| n.kind == K::Block)?;
        let inner = unparen(only_child(block)?, K::ParenExpr)?;
        if inner.kind != K::MatchExpr
            || offset > inner.child_tokens().find(|t| t.kind == K::WithKw)?.end
        {
            return None;
        }
        Some((arm, inner))
    });
    let selected = choices.next()?;
    choices.next().is_none().then_some(selected)
}

/// Keep each guard and body verbatim apart from shifting the block. Reject
/// comments outside those slices and literals that span lines.
fn render(text: &str, arm: &Node, arms: &[&Node], rows: &[String]) -> Option<String> {
    let (start, end) = arm.range();
    let tails: Vec<_> = arms
        .iter()
        .map(|a| Some((a.nodes().next()?.range().1, a.range().1)))
        .collect::<Option<_>>()?;
    if arm.tokens().iter().any(|t| {
        (t.kind.is_comment()
            && start <= t.start
            && t.end <= end
            && !tails
                .iter()
                .any(|&(from, to)| from <= t.start && t.end <= to))
            || (!t.kind.is_trivia() && t.text(text).contains('\n'))
    }) {
        return None;
    }
    let indent = indent_at(text, start);
    let mut out = String::new();
    let eol = if text.contains("\r\n") { "\r\n" } else { "\n" };
    for ((child, row), (from, to)) in arms.iter().zip(rows).zip(tails) {
        if row.contains('\n') {
            return None;
        }
        if !out.is_empty() {
            if starts_line(text, start) {
                out.push_str(eol);
                out.push_str(indent);
            } else {
                out.push(' ');
            }
        }
        out.push_str("| ");
        out.push_str(row);
        let old = indent_at(text, child.range().0);
        let mut lines = text[from as usize..to as usize].split('\n');
        out.push_str(lines.next()?);
        for line in lines {
            out.push('\n');
            if line.trim().is_empty() {
                out.push_str(line);
            } else {
                out.push_str(indent);
                out.push_str(line.strip_prefix(old)?);
            }
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests;
