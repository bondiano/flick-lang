//! A section or an application hole written as the explicit function it
//! stands for: `(_2 - _1)` becomes `fun a b -> b - a`, `(10 /)` becomes
//! `fun x -> 10 / x` and `f a _ c` becomes `fun x -> f a x c`. The checker
//! types and lowers each as exactly that function, so the rewrite keeps the
//! program's meaning; it lengthens the code, so it is never applied unasked.

use super::super::sections::explicit;
use super::super::{Ide, tree};
use super::{Action, edit};
use crate::source::FileId;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::app_hole;

impl Ide<'_> {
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
        Some(Action {
            title: format!("write `{}` as a function", node.text(text)),
            kind: "refactor.rewrite",
            edits: vec![edit(file, start, end, &replacement)],
        })
    }
}
