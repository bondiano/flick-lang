//! Offer explicit handling and early exit only when the replacement checks
//! in the original stage, with the original error row and ownership rules.

use super::super::{Ide, expect::type_of, hints::strip, tree};
use super::{Action, edit};
use crate::diagnostics::codes;
use crate::source::FileId;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::lang::Lang;

impl Ide<'_> {
    pub(super) fn unwrap_actions(&self, file: FileId, offset: u32) -> Vec<Action> {
        let mut actions = Vec::new();
        let Some(m) = self.module(file) else {
            return actions;
        };
        for d in &self.analysis.diagnostics {
            let Some(span) = d.span.filter(|s| {
                d.code == codes::T003 && s.file == file && s.start <= offset && offset <= s.end
            }) else {
                continue;
            };
            let path = tree::path_to(&m.tree, span.start);
            let Some(node) = path
                .iter()
                .rev()
                .find(|n| n.range() == (span.start, span.end))
            else {
                continue;
            };
            let Some(ty) = type_of(m, node) else { continue };
            let (head, args) = strip(ty).spine();
            let arms = match args[..] {
                [_] if head.is_lang(Lang::Option) => "Some value -> value | None -> todo",
                [_, _] if head.is_lang(Lang::Result) => "Ok value -> value | Err _ -> todo",
                _ => continue,
            };
            let text = self.text(file);
            let operand = &text[span.range()];
            let subject = match node.kind {
                K::NameExpr | K::FieldExpr | K::ParenExpr | K::IndexExpr => operand.to_owned(),
                _ => format!("({operand})"),
            };
            for (title, replacement) in [
                ("propagate with `?`", format!("{subject}?")),
                (
                    "handle with `match`",
                    format!("(match {subject} with | {arms})"),
                ),
            ] {
                let edits = vec![edit(file, span.start, span.end, replacement)];
                if self.checked_fix(file, &edits, span) {
                    actions.push(Action {
                        title: title.to_owned(),
                        kind: "quickfix",
                        edits,
                    });
                }
            }
            break;
        }
        actions
    }
}
