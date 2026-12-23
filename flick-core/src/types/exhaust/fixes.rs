//! Source edits for missing match arms and function clauses.

use std::{fmt::Write, iter, slice};

use super::{Coverage, Ctor, Pat, Type, VariantRows, expand};
use crate::diagnostics::Edit;
use crate::source::Span;
use crate::syntax::ast::lower;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::lex;
use crate::syntax::parse;
use crate::types::Checker;
use crate::types::sections::section_holes;

/// Even when all the arms are guarded, a pattern identifies the family
/// of constructors to enumerate without covering any of them.
fn variant_head(pat: &Pat) -> Option<&Ctor> {
    match pat {
        Pat::Ctor(c @ Ctor::Variant { .. }, _) => Some(c),
        Pat::Or(alternatives) => alternatives.iter().find_map(variant_head),
        _ => None,
    }
}

impl Checker<'_> {
    /// Unmentioned constructors are disjoint, so collect them in declaration
    /// order in one pass. Keep the bounded witness search for partial payloads.
    pub(super) fn arm_patterns(
        &self,
        mut rows: Vec<Vec<Pat>>,
        arms: &[(Pat, bool, Span)],
        ty: &Type,
        arity: usize,
        domain: &Pat,
    ) -> (Vec<String>, bool) {
        if rows.iter().any(|r| matches!(r[0], Pat::Or(_))) {
            rows = rows.iter().flat_map(|r| expand(r)).collect();
        }
        let mut missing = Vec::new();
        if *domain == Pat::Wild
            && let Some(index) = VariantRows::new(&rows)
            && let Some(head) = arms.iter().find_map(|(pat, ..)| variant_head(pat))
            && let Some(variants) = self.constructors(head, ty)
        {
            let facts = Coverage::new(self);
            let uncovered: Vec<_> = variants
                .into_iter()
                .filter(|(ctor, n)| {
                    !index.contains(ctor) && self.columns_after(ctor, ty, *n, &[], &facts).is_some()
                })
                .collect();
            for (ctor, n) in uncovered {
                let pattern = Pat::Ctor(ctor, vec![Pat::Wild; n]);
                missing.push(self.show_pat(&pattern, false));
                rows.push(vec![pattern]);
            }
        }
        let (more, complete) = self.missing_at(rows, slice::from_ref(ty), arity, domain);
        missing.extend(more);
        (missing, complete)
    }

    /// Inserts `| pattern -> todo` for each pattern after the last arm, at
    /// its indentation.
    pub(super) fn missing_arms(&self, node: &Node, missing: &[String]) -> Option<Edit> {
        let last = node.nodes().filter(|n| n.kind == K::MatchArm).last()?;
        let (arm_start, end) = last.range();
        let line = self.text[..arm_start as usize]
            .rfind('\n')
            .map_or(0, |i| i + 1);
        let before = &self.text[line..arm_start as usize];
        let inline = !before.trim().is_empty();
        let indent = if inline {
            let lead = before.len() - before.trim_start().len();
            format!("{}  ", &before[..lead])
        } else {
            before.to_owned()
        };
        let after = self.after_arm_comment(end);
        let mut arms = String::new();
        for p in missing {
            let _ = write!(arms, "\n{indent}| {p} -> todo");
        }
        let mut edit = Edit {
            span: Span::new(self.file, after, after),
            replacement: arms,
        };
        if !inline {
            return Some(edit);
        }
        // A later pipe can continue the inner expression when both arm
        // lists begin on the same line. Close its list before appending.
        let tail = iter::successors(Some(last), |n| {
            n.nodes().last().filter(|n| n.range().1 == end)
        })
        .find(|n| {
            matches!(
                n.kind,
                K::ClauseFunExpr | K::MatchExpr | K::TryExpr | K::CatchExpr
            )
        });
        let Some(tail) = tail else {
            return Some(edit);
        };
        if tail.kind == K::ClauseFunExpr || section_holes(tail, self.text).is_empty() {
            let start = tail.range().0;
            let body = &self.text[start as usize..end as usize];
            let comments = &self.text[end as usize..after as usize];
            edit.span.start = start;
            edit.replacement = format!("({body}){comments}{}", edit.replacement);
            return Some(edit);
        }
        // Parentheses would take a hole from its enclosing section. Align
        // the existing row with the new ones, keeping its bytes intact.
        let row = &self.text[arm_start as usize..after as usize];
        let multiline = row.contains('\n');
        if multiline && self.preserves_arm_layout(node, &edit, missing.len()) {
            return Some(edit);
        }
        edit.span.start = u32::try_from(line + before.trim_end().len()).ok()?;
        edit.replacement = format!("\n{indent}{row}{}", edit.replacement);
        (!multiline || self.preserves_arm_layout(node, &edit, missing.len())).then_some(edit)
    }

    /// Keep a comment after a body on that arm, including a block comment
    /// that crosses a line. Leave the following code alone.
    fn after_arm_comment(&self, end: u32) -> u32 {
        let rest = &self.text[end as usize..];
        let next = rest.trim_start_matches([' ', '\t']);
        if !next.starts_with("//") && !next.starts_with("/*") {
            return end;
        }
        lex(rest, self.file)
            .0
            .into_iter()
            .take_while(|t| t.kind == K::Whitespace || t.kind.is_comment())
            .filter(|t| t.kind.is_comment())
            .last()
            .map_or(end, |t| end + t.end)
    }

    /// Moving an inline pipe can change the layout of its multiline body.
    /// Check that the existing rows still parse identically and every new
    /// row belongs to this match before offering that edit.
    fn preserves_arm_layout(&self, node: &Node, edit: &Edit, added: usize) -> bool {
        let mut text = self.text.to_owned();
        text.replace_range(edit.span.range(), &edit.replacement);
        let parsed = parse(&text, self.file);
        let mut owner = &parsed.tree;
        let start = node.range().0;
        while owner.kind != node.kind || owner.range().0 != start {
            let Some(child) = owner.nodes().find(|child| {
                let (lo, hi) = child.range();
                lo <= start && start < hi
            }) else {
                return false;
            };
            owner = child;
        }
        let mut after = owner.nodes().filter(|n| n.kind == K::MatchArm);
        for old in node.nodes().filter(|n| n.kind == K::MatchArm) {
            let Some(new) = after.next() else {
                return false;
            };
            if lower(old, self.text, &|_| None) != lower(new, &text, &|_| None) {
                return false;
            }
        }
        after.count() == added
    }
}
