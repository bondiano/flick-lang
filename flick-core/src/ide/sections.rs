//! Sections and application holes in the editor: the function each stands
//! for, the owner of a placeholder and its other uses. A placeholder is a
//! parameter of its innermost owner, as the checker reads it
//! (`types/sections.rs`), so a nested section's `_1` is another parameter.

mod explicit;

pub(super) use explicit::{explicit, fresh, fun_body_uses, inner_owners, nested_function};

use std::collections::HashMap;

use super::{Ide, tree};
use crate::diagnostics::{Safety, codes};
use crate::sort::{sort_strings, sort_strs};
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{Ref, app_hole, has_excluded_construct, is_compound_expr, section_holes};
use flick_ir::Dict;

/// A placeholder or hole and its owner.
pub(super) struct Owned<'t> {
    /// The section, operator section or application that owns it.
    pub owner: &'t Node,
    /// The hole's own range and its parameter, counted from 1.
    pub hole: ((u32, u32), u32),
    /// Every hole of the owner, each with its parameter.
    pub holes: Vec<((u32, u32), u32)>,
}

impl Ide<'_> {
    /// The placeholder or `_` at `offset` and the section or application
    /// that owns it.
    pub(super) fn hole_at<'t>(
        &self,
        path: &[&'t Node],
        file: FileId,
        offset: u32,
    ) -> Option<Owned<'t>> {
        let text = self.text(file);
        let at = path
            .iter()
            .rposition(|n| matches!(n.kind, K::PlaceholderExpr | K::HoleExpr))?;
        let range = path[at].range();
        if !(range.0 <= offset && offset <= range.1) {
            return None;
        }
        path[..at].iter().rev().find_map(|&owner| {
            let holes = match owner.kind {
                K::SectionExpr => section_holes(owner, text),
                _ if app_hole(owner).is_some_and(|h| h.range() == range) => vec![(range, 1)],
                _ => return None,
            };
            let &hole = holes.iter().find(|(r, _)| *r == range)?;
            Some(Owned { owner, hole, holes })
        })
    }

    /// The ranges of the parameter the placeholder at `offset` is, in its
    /// owner; a nested owner's placeholders are its own.
    pub fn placeholder_uses(&self, file: FileId, offset: u32) -> Option<Vec<(u32, u32)>> {
        let m = self.module(file)?;
        let path = tree::path_to(&m.tree, offset);
        let owned = self.hole_at(&path, file, offset)?;
        Some(
            (owned.holes.iter())
                .filter(|(_, i)| *i == owned.hole.1)
                .map(|&(r, _)| r)
                .collect(),
        )
    }

    /// Markdown for the placeholder at `offset`: its type, which parameter
    /// of its owner it is, the owner's type and the `fun` it stands for.
    pub(super) fn placeholder_hover(
        &self,
        file: FileId,
        offset: u32,
    ) -> Option<(String, (u32, u32))> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let owned = self.hole_at(&path, file, offset)?;
        let (range, index) = owned.hole;
        let written = &text[range.0 as usize..range.1 as usize];
        let (at, ty) = tree::innermost(m.typing.types.iter(), range.0)?;
        let taken: Vec<String> = (self.complete_names(file, offset, None).into_iter())
            .map(|c| c.label)
            .collect();
        let (params, body) = explicit(owned.owner, text, &taken)?;
        let section = owned.owner.text(text);
        let whole = (m.typing.types.get(&owned.owner.range())).map_or_else(String::new, |t| {
            format!(" : {}", m.typing.shown(owned.owner.range(), t))
        });
        let read = captures(owned.owner, &m.typing.names, text);
        let captured = if read.is_empty() {
            String::new()
        } else {
            format!("\n\ncaptures {}", read.join(", "))
        };
        let arity = params.len();
        let of = if arity == 1 {
            "the parameter".to_owned()
        } else {
            format!("parameter {index} of {arity}")
        };
        Some((
            format!(
                "```flick\n{written} : {}\n```\n\n{of} of\n\n```flick\n{section}{whole}\n// fun {} -> {body}\n```{captured}{}",
                m.typing.shown(at, ty),
                params.join(" "),
                instances(owned.owner.range(), &m.typing.dicts),
            ),
            range,
        ))
    }
}

impl Ide<'_> {
    /// Markdown for the operator of an operator section at `offset`: the
    /// section's type, the `fun` it stands for and which operand it gives.
    pub(super) fn operator_section_hover(
        &self,
        file: FileId,
        offset: u32,
    ) -> Option<(String, (u32, u32))> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let section = *path.last().filter(|n| n.kind == K::OperatorSection)?;
        let op = (section.child_tokens())
            .find(|t| t.kind.is_section_op() && t.start <= offset && offset <= t.end)?;
        let (params, body) = explicit(section, text, &[])?;
        let whole = (m.typing.types.get(&section.range())).map_or_else(String::new, |t| {
            format!(" : {}", m.typing.shown(section.range(), t))
        });
        let symbol = op.text(text);
        let note = match section.nodes().next() {
            None => format!("`{symbol}` itself: both operands are parameters, in order."),
            Some(operand) if operand.range().0 < op.start => format!(
                "Gives `{symbol}` its left operand, `{}`; the right one is the parameter.",
                operand.text(text)
            ),
            Some(operand) => format!(
                "Gives `{symbol}` its right operand, `{}`; the left one is the parameter.",
                operand.text(text)
            ),
        };
        Some((
            format!(
                "```flick\n{}{whole}\n// fun {} -> {body}\n```\n\n{note}{}",
                section.text(text),
                params.join(" "),
                instances(section.range(), &m.typing.dicts)
            ),
            (op.start, op.end),
        ))
    }

    /// Markdown for the `fun` keyword or the `(` of a function `FLICK-T097`
    /// shortens: the shorter form, the rule and the costs it saves.
    pub(super) fn rewrite_hover(&self, file: FileId, offset: u32) -> Option<(String, (u32, u32))> {
        let m = self.module(file)?;
        let path = tree::path_to(&m.tree, offset);
        let token = (path.last()?.child_tokens()).find(|t| {
            matches!(t.kind, K::FunKw | K::Backslash | K::LParen)
                && t.start <= offset
                && offset <= t.end
        })?;
        // the innermost report whose function the token begins: its `fun`,
        // or the `(` it starts with
        let (fix, rewrite) = (self.analysis.diagnostics.iter())
            .filter(|d| d.code == codes::T097)
            .filter_map(|d| Some((d, d.span.filter(|s| s.file == file)?)))
            .filter(|(_, s)| s.start <= token.start && token.end <= s.end)
            .filter(|(_, s)| token.kind != K::LParen || s.start == token.start)
            .min_by_key(|(_, s)| s.end - s.start)
            .and_then(|(d, _)| (d.fixes.iter()).find_map(|f| Some((f, f.rewrite.as_ref()?))))?;
        let form = &fix.edits.first()?.replacement;
        let [before, after] = rewrite.costs;
        let safety = match rewrite.safety {
            Safety::DesugaringEquivalent => "desugaring-equivalent",
            Safety::ProvenSafe => "proven-safe",
            Safety::ManualRefactoring => "manual refactoring",
            Safety::Unsupported => "unsupported",
        };
        Some((
            format!(
                "```flick\n{form}\n```\n\nThe same function, shorter: {} → {} tokens, rule `{}`, {safety}.",
                before.tokens, after.tokens, rewrite.rule
            ),
            (token.start, token.end),
        ))
    }
}

/// The instances the uses inside `range` select, as a hover line.
fn instances(range: (u32, u32), dicts: &HashMap<(u32, u32), Vec<Dict>>) -> String {
    let mut names: Vec<&str> = (dicts.iter())
        .filter(|&(&(s, e), _)| range.0 <= s && e <= range.1)
        .flat_map(|(_, ds)| ds)
        .filter_map(|d| match d {
            Dict::Instance { name, .. } => Some(name.as_str()),
            _ => None,
        })
        .collect();
    sort_strs(&mut names);
    names.dedup();
    if names.is_empty() {
        String::new()
    } else {
        format!(
            "\n\nuses the instance {}",
            names
                .iter()
                .map(|n| format!("`{n}`"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

impl Ide<'_> {
    /// Why `fun`, the function whose keyword `offset` is on, keeps its long
    /// form though `FLICK-T097` asks for shorter ones: a reason the lint
    /// checks, or `None` when it reports the function or has no such reason.
    pub(super) fn refusal_note(&self, file: FileId, offset: u32) -> Option<String> {
        let m = self.module(file)?;
        let text = self.text(file);
        let path = tree::path_to(&m.tree, offset);
        let fun = *path.last().filter(|n| n.kind == K::FunExpr)?;
        let keyword = fun
            .child_tokens()
            .find(|t| matches!(t.kind, K::FunKw | K::Backslash))?;
        if !(keyword.start <= offset && offset <= keyword.end) {
            return None;
        }
        let (start, end) = fun.range();
        let reported = (self.analysis.diagnostics.iter()).any(|d| {
            d.code == codes::T097
                && d.span
                    .is_some_and(|s| s.file == file && s.start <= start && end <= s.end)
        });
        if reported {
            return None;
        }
        let written = fun.text(text);
        let params: Vec<&Node> = fun.nodes().filter(|n| n.kind != K::Block).collect();
        let body = fun.nodes().find(|n| n.kind == K::Block)?;
        let names: Vec<String> = (params.iter())
            .filter(|p| p.kind == K::VarPat)
            .filter_map(|p| {
                p.child_tokens()
                    .find(|t| t.kind == K::Ident)
                    .map(|t| t.text(text).to_owned())
            })
            .collect();
        let reason = if written.contains("//") || written.contains("/*") {
            "a comment inside would be lost"
        } else if params.iter().any(|p| p.kind != K::VarPat) {
            "a parameter is a pattern, which no placeholder takes apart"
        } else if names.iter().any(|n| !mentions(body, n, text)) {
            "a parameter it does not read has no placeholder"
        } else if names.iter().any(|n| inside_owner(body, n, text, false)) {
            "a parameter is read inside another function or barrier, where a placeholder would belong to that one"
        } else if let Some((single_body, uses)) = fun_body_uses(fun, text) {
            if uses.len() > 2 {
                "more than two parameters keep their names"
            } else if uses.len() > 1 || uses.iter().any(|u| u.len() > 1) {
                "shortening it would require numbered placeholders (`_1`, `_2`), which stay opt-in"
            } else if has_excluded_construct(single_body)
                || uses
                    .first()
                    .and_then(|u| u.first())
                    .is_some_and(|&r| is_compound_expr(single_body, r))
            {
                "its body contains control flow, a record, or a compound expression, which keeps named parameters"
            } else {
                return None;
            }
        } else {
            return None;
        };
        Some(format!("\n\nIt keeps this form: {reason}."))
    }
}

/// Whether `node` reads the name `name`.
fn mentions(node: &Node, name: &str, text: &str) -> bool {
    node.kind == K::NameExpr && node.text(text) == name
        || node.nodes().any(|n| mentions(n, name, text))
}

/// Whether `node` reads `name` inside a function, section or barrier of its
/// own, `owned` when an enclosing one was crossed.
fn inside_owner(node: &Node, name: &str, text: &str, owned: bool) -> bool {
    if node.kind == K::NameExpr && node.text(text) == name {
        return owned;
    }
    let crosses = matches!(
        node.kind,
        K::FunExpr
            | K::ClauseFunExpr
            | K::SectionExpr
            | K::OperatorSection
            | K::LazyExpr
            | K::TaskExpr
    );
    node.nodes()
        .any(|n| inside_owner(n, name, text, owned || crosses))
}

/// The names `section` reads from around it: locals it does not bind.
fn captures(section: &Node, names: &HashMap<(u32, u32), Ref>, text: &str) -> Vec<String> {
    let (start, end) = section.range();
    let mut bound = Vec::new();
    let mut stack = vec![section];
    while let Some(node) = stack.pop() {
        if node.kind == K::VarPat {
            bound.extend(
                node.child_tokens()
                    .filter(|t| t.kind == K::Ident)
                    .map(|t| t.text(text)),
            );
        }
        stack.extend(node.nodes());
    }
    let mut out: Vec<String> = (names.iter())
        .filter(|&(&(s, e), r)| start <= s && e <= end && matches!(r, Ref::Local))
        .map(|(&(s, e), _)| text[s as usize..e as usize].to_owned())
        .filter(|name| !bound.contains(&name.as_str()) && !name.starts_with('_'))
        .collect();
    sort_strings(&mut out);
    out.dedup();
    out
}
