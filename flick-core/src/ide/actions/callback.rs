//! Write the continuation of a `use` as its final callback, or vice versa.

use super::super::{Ide, tree};
use super::orelse::has_error;
use super::{Action, edit, indent_at, starts_line};
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::sugar::use_parts;

impl Ide<'_> {
    pub(super) fn to_callback(&self, file: FileId, offset: u32) -> Option<Action> {
        let path = tree::path_to(&self.module(file)?.tree, offset);
        let stmt = *path.iter().rev().find(|n| n.kind == K::UseStmt)?;
        let parts = use_parts(stmt);
        let (value, body) = (parts.value?, parts.body?);
        let text = self.text(file);
        let (start, end) = stmt.range();
        if offset > value.range().1 || !starts_line(text, start) || !can_append(value) {
            return None;
        }
        let call = value.text(text);
        if call.contains('\n') || !movable(stmt, text) {
            return None;
        }
        let params = parameters(&parts.patterns, text)?;
        let params = if params.is_empty() { "()" } else { &params };
        let continuation = if body.text(text).contains('\n') {
            let indent = format!("{}  ", indent_at(text, start));
            format!("\n{}", reindent(body, text, &indent)?)
        } else {
            format!(" {}", body.text(text))
        };
        let replacement = format!("{call} (fun {params} ->{continuation})");
        self.callback_edit(file, (start, end), replacement, "Expand use to callback")
    }

    pub(super) fn to_use(&self, file: FileId, offset: u32) -> Option<Action> {
        let path = tree::path_to(&self.module(file)?.tree, offset);
        let i = path.iter().rposition(|n| n.kind == K::AppExpr)?;
        let call = path[i];
        let block = path[i.checked_sub(1)?];
        // The entire remainder of the block will belong to the callback.
        if block.kind != K::Block || block.nodes().last()?.range() != call.range() {
            return None;
        }
        let arg = call.nodes().last()?;
        if arg.kind != K::ParenExpr || arg.nodes().count() != 1 {
            return None;
        }
        let fun = arg.nodes().next()?;
        if fun.kind != K::FunExpr || !can_append(call) {
            return None;
        }
        let text = self.text(file);
        let mut parts = fun.nodes().collect::<Vec<_>>();
        let body = parts.pop()?;
        if body.kind != K::Block || offset > body.range().0 || !movable(call, text) {
            return None;
        }
        let params = parameters(&parts, text)?;
        let head = if params.is_empty() {
            "use".to_owned()
        } else {
            format!("use {params}")
        };
        let (mut start, end) = call.range();
        let value = text[start as usize..arg.range().0 as usize].trim_end();
        if value.contains('\n') {
            return None;
        }
        let mut indent = indent_at(text, start).to_owned();
        let mut prefix = String::new();
        if !starts_line(text, start) {
            // Inline `let f = call (fun …)` needs an indented block after '='.
            let decl = path[i.checked_sub(2)?];
            if decl.kind != K::LetDecl {
                return None;
            }
            let eq = decl.child_tokens().find(|t| t.kind == K::Eq)?;
            if !text[eq.end as usize..start as usize].trim().is_empty() {
                return None;
            }
            start = eq.end;
            indent.push_str("  ");
            prefix = format!("\n{indent}");
        }
        let continuation = reindent(body, text, &indent)?;
        let replacement = format!("{prefix}{head} <- {value}\n{continuation}");
        self.callback_edit(file, (start, end), replacement, "Convert callback to use")
    }

    fn callback_edit(
        &self,
        file: FileId,
        (start, end): (u32, u32),
        replacement: String,
        title: &str,
    ) -> Option<Action> {
        let mut candidate = self.text(file).to_owned();
        candidate.replace_range(start as usize..end as usize, &replacement);
        self.candidate_checks(file, &candidate, None)
            .then(|| Action {
                title: title.to_owned(),
                kind: "refactor.rewrite",
                edits: vec![edit(file, start, end, replacement)],
            })
    }
}

/// Match the direct applications in `syntax::sugar::use_application`. Holes
/// and child blocks need a separate parenthesized application.
fn can_append(value: &Node) -> bool {
    match value.kind {
        K::NameExpr | K::FieldExpr | K::IndexExpr | K::AccessorExpr | K::ParenExpr => true,
        K::AppExpr => !value
            .nodes()
            .any(|n| matches!(n.kind, K::HoleExpr | K::Children)),
        _ => false,
    }
}

fn parameters(patterns: &[&Node], text: &str) -> Option<String> {
    if matches!(patterns, [one] if one.kind == K::UnitPat) {
        return Some(String::new());
    }
    patterns
        .iter()
        .all(|p| matches!(p.kind, K::VarPat | K::WildcardPat))
        .then(|| {
            patterns
                .iter()
                .map(|p| p.text(text))
                .collect::<Vec<_>>()
                .join(" ")
        })
}

fn movable(node: &Node, text: &str) -> bool {
    !has_error(node)
        && !node
            .tokens()
            .iter()
            .any(|t| t.kind.is_comment() || (!t.kind.is_trivia() && t.text(text).contains('\n')))
}

/// Shift relative to the first statement, preserving indentation inside it.
fn reindent(body: &Node, text: &str, indent: &str) -> Option<String> {
    let source = body.text(text);
    let mut lines = source.split('\n');
    let mut out = format!("{indent}{}", lines.next()?);
    let old = indent_at(text, body.range().0);
    for line in lines {
        out.push('\n');
        if !line.trim().is_empty() {
            out.push_str(indent);
            out.push_str(line.strip_prefix(old)?);
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests;
