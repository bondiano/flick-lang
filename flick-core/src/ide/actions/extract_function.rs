//! Extract a single pure expression into a local function. Only its definition
//! moves: the call stays in the original branch and at the same evaluation point.

use super::super::{Ide, expect::type_of, hints::strip, tree};
use super::orelse::has_comment;
use super::{Action, edit, indent_at, lexical, starts_line, to_u32};
use crate::diagnostics::{Severity, codes};
use crate::project::Analyzed;
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{Range, Ref, ShortFunctions, Type, lang::Lang};

#[cfg(test)]
mod tests;

impl Ide<'_> {
    pub(super) fn extract_function(&self, file: FileId, start: u32, end: u32) -> Option<Action> {
        let text = self.text(file);
        let selected = text.get(start as usize..end as usize)?;
        let body = selected.trim();
        if body.is_empty() || body.contains(['\n', '\r']) || has_comment(body) {
            return None;
        }
        let start = start + to_u32(selected.len() - selected.trim_start().len());
        let end = start + to_u32(body.len());
        let m = self.module(file)?;
        let path = tree::path_to(&m.tree, start);
        let index = path.iter().rposition(|n| n.range() == (start, end))?;
        let expr = path[index];
        if !matches!(
            expr.kind,
            K::BinExpr | K::AppExpr | K::PrefixExpr | K::ParenExpr
        ) || self.unsafe_to_move(file, expr)
            || path[..index]
                .iter()
                .any(|n| matches!(n.kind, K::Guard | K::AssignStmt | K::MutExpr | K::ScopeExpr))
        {
            return None;
        }
        let (block, statement, at, indent) = insertion_site(&path[..=index], text)?;
        let stmt = statement.range().0;
        if lexical::captures_at_sites(self, m, expr, &[stmt], text) {
            return None;
        }
        let mut taken = lexical::taken_extract_names(self, m, block, statement, start, text);
        let name = lexical::pick_fresh_name("extracted", &taken);
        taken.insert(name.clone());
        let mut sites = Vec::new();
        parameters(m, expr, text, &mut sites)?;
        let mut args = Vec::new();
        let mut params = Vec::new();
        let mut rewritten = String::new();
        let mut cursor = start;
        for (local, (from, to)) in sites {
            let index = args.iter().position(|&n| n == local).unwrap_or_else(|| {
                let fresh = lexical::pick_fresh_name(local, &taken);
                taken.insert(fresh.clone());
                params.push(fresh);
                args.push(local);
                args.len() - 1
            });
            rewritten.push_str(text.get(cursor as usize..from as usize)?);
            rewritten.push_str(&params[index]);
            cursor = to;
        }
        rewritten.push_str(text.get(cursor as usize..end as usize)?);
        if args.is_empty() {
            args.push("()");
            params.push("()".to_owned());
        }
        let args = args.join(" ");
        let params = params.join(" ");
        let mut call = format!("{name} {args}");
        if !matches!(
            path[index - 1].kind,
            K::Block | K::ParenExpr | K::BinExpr | K::IfExpr | K::TupleExpr | K::ListExpr
        ) {
            call = format!("({call})");
        }
        let newline = if text.contains("\r\n") { "\r\n" } else { "\n" };
        let leading = if starts_line(text, stmt) {
            String::new()
        } else {
            format!("{newline}{indent}")
        };
        let before = &text[stmt as usize..start as usize];
        let mut replacement =
            format!("{leading}let {name} {params} = {rewritten}{newline}{indent}{before}{call}");
        self.check_helper(
            file,
            (at, end),
            at + to_u32(leading.len()),
            &mut replacement,
        )?;
        Some(Action {
            title: format!("extract function `{name}`"),
            kind: "refactor.extract",
            edits: vec![edit(file, at, end, replacement)],
        })
    }

    // A freshly written forwarding function can itself trigger T097. Use
    // only a checked shortening of this helper, leaving existing code alone.
    fn check_helper(
        &self,
        file: FileId,
        (at, end): Range,
        helper: u32,
        replacement: &mut String,
    ) -> Option<()> {
        let mut candidate = self.text(file).to_owned();
        candidate.replace_range(at as usize..end as usize, replacement);
        let mut shorter = None;
        self.check_with_short_functions(file, &candidate, ShortFunctions::Warn, &mut |d| {
            if d.code == codes::T097 && d.span.is_some_and(|s| s.file == file && s.start == helper)
            {
                let Some(fix) = d.fixes.iter().find(|f| f.safe && f.current(&candidate)) else {
                    return false;
                };
                let [edit] = fix.edits.as_slice() else {
                    return false;
                };
                shorter = Some(edit.clone());
            }
            d.severity != Severity::Error
        })
        .then_some(())?;
        if let Some(change) = shorter {
            let span = change.span;
            if span.file != file || span.start < helper || span.end > at + to_u32(replacement.len())
            {
                return None;
            }
            candidate.replace_range(span.range(), &change.replacement);
            if !self.candidate_checks(file, &candidate, None) {
                return None;
            }
            replacement.replace_range(
                (span.start - at) as usize..(span.end - at) as usize,
                &change.replacement,
            );
        }
        Some(())
    }
}

/// Prefer an existing line of a block. For `let f x = expr` the whitespace
/// after the equals sign becomes the start of an indented body.
fn insertion_site<'a>(path: &[&'a Node], text: &str) -> Option<(&'a Node, &'a Node, u32, String)> {
    for window in path.windows(3).rev() {
        let (parent, block, stmt) = (window[0], window[1], window[2]);
        if block.kind != K::Block {
            continue;
        }
        let at = stmt.range().0;
        if starts_line(text, at) {
            return Some((block, stmt, at, indent_at(text, at).to_owned()));
        }
        if parent.kind == K::LetDecl && starts_line(text, parent.range().0) {
            let eq = parent.child_tokens().find(|t| t.kind == K::Eq)?;
            if text.get(eq.end as usize..at as usize)?.trim().is_empty() {
                let indent = format!("{}  ", indent_at(text, parent.range().0));
                return Some((block, stmt, eq.end, indent));
            }
        }
    }
    None
}

// Keep the boundary first-order. Passing an affine, linear, region-bound or
// still-polymorphic local as an argument can change its ownership obligations.
fn scalar(ty: &Type) -> bool {
    let ty = strip(ty);
    [Lang::Int, Lang::Float, Lang::Bool, Lang::String]
        .into_iter()
        .any(|item| ty.is_lang(item))
}

fn parameters<'a>(
    m: &Analyzed,
    node: &Node,
    text: &'a str,
    out: &mut Vec<(&'a str, Range)>,
) -> Option<()> {
    let mut children = node.nodes();
    match node.kind {
        K::Literal | K::UnitExpr | K::ParenExpr | K::PrefixExpr | K::BinExpr => {}
        K::AppExpr => {
            let callee = children.next()?;
            if callee.kind != K::NameExpr
                || !matches!(m.typing.names.get(&callee.range()), Some(Ref::Value { .. }))
                || !scalar(type_of(m, node)?)
            {
                return None;
            }
        }
        K::NameExpr => {
            if !scalar(type_of(m, node)?) {
                return None;
            }
            match m.typing.names.get(&node.range())? {
                Ref::Local => {
                    let name = tree::name_of(node, K::Ident, text)?;
                    let binder = lexical::value_binding_at(m, node.range().0, name, text)?;
                    if m.typing
                        .binders
                        .get(&node.range())
                        .is_some_and(|&b| b != binder)
                    {
                        return None;
                    }
                    out.push((name, node.range()));
                }
                Ref::Value { .. } | Ref::Constructor(_) => {}
                _ => return None,
            }
        }
        _ => return None,
    }
    for child in children {
        parameters(m, child, text, out)?;
    }
    Some(())
}
