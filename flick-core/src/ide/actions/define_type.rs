//! Declare a missing type or add missing parameters to a type declaration.

use std::fmt::Write;

use super::super::{Ide, tree};
use super::{Action, edit, to_u32};
use crate::diagnostics::{Severity, codes};
use crate::source::{FileId, Span};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::is_type;

impl Ide<'_> {
    pub(in crate::ide) fn add_type_parameters(
        &self,
        path: &[&Node],
        target: Span,
    ) -> Option<Action> {
        let decl = path.iter().find(|n| n.kind == K::TypeDecl)?;
        // A constructor with an explicit result binds its own variables.
        // Adding a parameter would also change each such result's arity.
        if path.iter().any(|n| n.kind == K::InlineModuleDecl)
            || decl
                .nodes()
                .any(|n| n.kind == K::Variant && n.nodes().any(|c| c.kind == K::VariantResult))
        {
            return None;
        }
        let text = self.text(target.file);
        let mut at = decl.child_tokens().find(|t| t.kind == K::Con)?.end;
        let mut bound = Vec::new();
        let mut missing = Vec::new();
        for child in decl.nodes() {
            if child.kind == K::TypeParam {
                bound.push(tree::name_of(child, K::Ident, text)?);
                at = child.range().1;
            } else if child.kind == K::Variant || is_type(child.kind) {
                free_parameters(child, text, &mut bound, &mut missing);
            }
        }
        let selected = &text[target.range()];
        if !missing.contains(&selected) {
            return None;
        }
        let params = missing.join(" ");
        let edits = vec![edit(target.file, at, at, format!(" {params}"))];
        if !self.checked_fix(target.file, &edits, target) {
            return None;
        }
        let suffix = if missing.len() == 1 { "" } else { "s" };
        Some(Action {
            title: format!("add missing type parameter{suffix} `{params}`"),
            kind: "quickfix",
            edits,
        })
    }

    pub(in crate::ide) fn define_type(
        &self,
        file: FileId,
        path: &[&Node],
        name: &str,
    ) -> Option<Action> {
        if path.iter().any(|n| {
            matches!(
                n.kind,
                K::InlineModuleDecl | K::KindSignature | K::EffectAnnot
            )
        }) {
            return None;
        }
        let text = self.text(file);
        let newline = if text.contains("\r\n") { "\r\n" } else { "\n" };
        let separator = if text.ends_with('\n') { "" } else { newline };
        let mut declaration = format!("{separator}{newline}type {name}");
        for i in 0..arity(path) {
            let letter = char::from(b'a' + u8::try_from(i % 26).expect("< 26"));
            declaration.push(' ');
            declaration.push(letter);
            if i >= 26 {
                let _ = write!(declaration, "{}", i / 26);
            }
        }
        // Append after any trailing comments. Existing diagnostic spans stay
        // put, even if the buffer contains other unfinished declarations.
        if text.ends_with('\n') {
            declaration.push_str(newline);
        }
        let (start, end) = path.last()?.range();
        let target = Span::new(file, start, end);
        let candidate = format!("{text}{declaration}");
        if !self.check_edit(file, &candidate, &mut |d| {
            // Resolving `Page` in `Page User` can reveal an unknown `User`.
            d.severity != Severity::Error
                || (d.span != Some(target)
                    && (d.code == codes::T001
                        || self
                            .analysis
                            .diagnostics
                            .iter()
                            .any(|old| old.code == d.code && old.span == d.span)))
        }) {
            return None;
        }
        let at = to_u32(text.len());
        Some(Action {
            title: format!("define type `{name}`"),
            kind: "quickfix",
            edits: vec![edit(file, at, at, declaration)],
        })
    }
}

/// `List (Page a b)` gives two parameters for Page, as does `(Page a) b`.
fn arity(path: &[&Node]) -> usize {
    let mut count = 0;
    for pair in path.windows(2).rev() {
        if pair[0].kind == K::ParenType {
            continue;
        }
        let mut nodes = pair[0].nodes();
        if pair[0].kind != K::AppType
            || nodes
                .next()
                .is_none_or(|head| head.range() != pair[1].range())
        {
            break;
        }
        count += nodes.count();
    }
    count
}

/// Collect in source order. The checker can stop at an unknown head `f` in
/// `f a`, so its diagnostics alone need not include the argument `a`.
pub(super) fn free_parameters<'a>(
    node: &Node,
    text: &'a str,
    bound: &mut Vec<&'a str>,
    missing: &mut Vec<&'a str>,
) {
    if node.kind == K::NameType
        && !node.has_token(K::Dot)
        && let Some(name) = tree::name_of(node, K::Ident, text)
        && !bound.contains(&name)
        && !missing.contains(&name)
    {
        missing.push(name);
    }
    let mark = bound.len();
    if node.kind == K::ForallType {
        bound.extend(
            node.child_tokens()
                .filter(|t| t.kind == K::Ident)
                .map(|t| t.text(text)),
        );
        bound.extend(
            node.nodes()
                .filter(|n| n.kind == K::TypeParam)
                .filter_map(|n| tree::name_of(n, K::Ident, text)),
        );
    }
    for child in node.nodes().filter(|n| n.kind != K::TypeParam) {
        free_parameters(child, text, bound, missing);
    }
    bound.truncate(mark);
}
