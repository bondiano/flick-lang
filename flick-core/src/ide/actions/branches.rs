//! Combine consecutive match arms or split their outermost or-pattern.

use std::iter;

use super::super::{Ide, tree};
use super::orelse::{has_comment, has_error};
use super::{Action, edit, indent_at, starts_line, to_u32};
use crate::diagnostics::codes;
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::patterns::binders;

/// Handlers and clause functions have different rules for alternatives.
fn selected(root: &Node, offset: u32) -> Option<(&Node, &Node)> {
    let path = tree::path_to(root, offset);
    let i = path.iter().rposition(|node| node.kind == K::MatchArm)?;
    let parent = path[i.checked_sub(1)?];
    let arm = path[i];
    (parent.kind == K::MatchExpr && offset <= arm.nodes().next()?.range().1)
        .then_some((parent, arm))
}

/// Retrying a failed guard on another alternative can change the result.
fn unguarded(arm: &Node) -> Option<(&Node, &Node)> {
    let mut parts = arm.nodes();
    let pattern = parts.next()?;
    let body = parts.next()?;
    (body.kind == K::Block && !has_error(arm)).then_some((pattern, body))
}

impl Ide<'_> {
    pub(super) fn merge_arms(&self, file: FileId, offset: u32) -> Option<Action> {
        let (owner, selected) = selected(&self.module(file)?.tree, offset)?;
        let text = self.text(file);
        let (_, body) = unguarded(selected)?;
        let body = body.text(text);
        let arms: Vec<_> = owner.nodes().filter(|n| n.kind == K::MatchArm).collect();
        let index = arms.iter().position(|a| a.range() == selected.range())?;
        let same = |arm: &Node| unguarded(arm).is_some_and(|(_, b)| b.text(text) == body);
        let mut first = index;
        let mut last = index;
        while first > 0 && same(arms[first - 1]) {
            first -= 1;
        }
        while last + 1 < arms.len() && same(arms[last + 1]) {
            last += 1;
        }
        if first == last {
            return None;
        }
        let start = arms[first].range().0;
        let end = arms[last].range().1;
        let mut patterns = Vec::new();
        for arm in &arms[first..=last] {
            let pattern = arm.nodes().next()?;
            let mut written = pattern.text(text);
            // An unused payload may be named differently in each arm. Only
            // discard a binder when the resolver proves that it is unread.
            let mut names = Vec::new();
            binders(pattern, &mut names);
            let base = pattern.range().0;
            for token in names.into_iter().rev() {
                if self.analysis.diagnostics.iter().any(|d| {
                    d.code == codes::R013
                        && d.span.is_some_and(|s| {
                            s.file == file && s.start == token.start && s.end == token.end
                        })
                }) {
                    written.replace_range(
                        (token.start - base) as usize..(token.end - base) as usize,
                        "_",
                    );
                }
            }
            patterns.push(written);
        }
        let tail = arms[last].nodes().next()?.range().1;
        let replacement = format!(
            "| {}{}",
            patterns.join(" | "),
            &text[tail as usize..end as usize]
        );
        self.branch_edit(file, (start, end), replacement, "Merge match arms")
    }

    pub(super) fn split_arm(&self, file: FileId, offset: u32) -> Option<Action> {
        let (_, arm) = selected(&self.module(file)?.tree, offset)?;
        let (pattern, body) = unguarded(arm)?;
        if pattern.kind != K::OrPat {
            return None;
        }
        let text = self.text(file);
        let (start, end) = arm.range();
        let tail = &text[pattern.range().1 as usize..end as usize];
        // An open-ended inner match or handler can consume the next bar.
        if iter::successors(Some(body), |n| {
            n.nodes().last().filter(|n| n.range().1 == end)
        })
        .any(|n| {
            matches!(
                n.kind,
                K::MatchExpr | K::ClauseFunExpr | K::TryExpr | K::CatchExpr
            )
        }) {
            return None;
        }
        let separator = if starts_line(text, start) {
            format!("\n{}", indent_at(text, start))
        } else {
            " ".to_owned()
        };
        let arms = pattern
            .nodes()
            .map(|p| format!("| {}{tail}", p.text(text)))
            .collect::<Vec<_>>();
        self.branch_edit(file, (start, end), arms.join(&separator), "Split match arm")
    }

    fn branch_edit(
        &self,
        file: FileId,
        (start, end): (u32, u32),
        replacement: String,
        title: &str,
    ) -> Option<Action> {
        let text = self.text(file);
        let after = &text[end as usize..];
        if has_comment(&text[start as usize..end as usize])
            || has_comment(after.lines().next().unwrap_or_default())
            || self.has_error_in(file, (start, end))
        {
            return None;
        }
        let mut candidate = text.to_owned();
        candidate.replace_range(start as usize..end as usize, &replacement);
        // Rechecking also ensures that shared binders have compatible types.
        if !self.candidate_checks(
            file,
            &candidate,
            Some((start, start + to_u32(replacement.len()))),
        ) {
            return None;
        }
        Some(Action {
            title: title.to_owned(),
            kind: "refactor.rewrite",
            edits: vec![edit(file, start, end, replacement)],
        })
    }
}

#[cfg(test)]
mod tests;
