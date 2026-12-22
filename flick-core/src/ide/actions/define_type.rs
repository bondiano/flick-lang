//! Declare an unknown type in the current module when it cannot be imported.

use std::fmt::Write;

use super::super::Ide;
use super::{Action, edit, to_u32};
use crate::diagnostics::{Severity, codes};
use crate::source::{FileId, Span};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

impl Ide<'_> {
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
