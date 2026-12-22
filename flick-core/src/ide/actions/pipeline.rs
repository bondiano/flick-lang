//! Rewrite a single application step between `f a x` and `x |> f a`.

use super::super::{Ide, tree};
use super::extract::{ATOMIC, is_trivial_pure_value};
use super::orelse::{has_comment, has_error};
use super::{Action, edit};
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

fn pipeline(node: &Node) -> bool {
    node.kind == K::BinExpr && node.has_token(K::PipeGt)
}

fn written<'a>(node: &Node, text: &'a str) -> &'a str {
    let (start, end) = node.range();
    &text[start as usize..end as usize]
}

fn captures_argument(node: &Node) -> bool {
    matches!(node.kind, K::HoleExpr | K::PlaceholderExpr | K::Children)
        || node.nodes().any(captures_argument)
}

// A pipe evaluates the input *before* building the stage. Looking up an
// immutable function is inert, but even a pure partial application can
// diverge. In that case only move an already available value across it.
fn can_swap(input: &Node, stage: &[&Node]) -> bool {
    let Some((head, args)) = stage.split_first() else {
        return false;
    };
    head.kind == K::NameExpr
        && (args.is_empty()
            || (is_trivial_pure_value(input) && args.iter().all(|arg| is_trivial_pure_value(arg))))
}

impl Ide<'_> {
    pub(super) fn to_pipeline(&self, file: FileId, offset: u32) -> Option<Action> {
        let path = tree::path_to(&self.module(file)?.tree, offset);
        let at = path.iter().rposition(|n| n.kind == K::AppExpr)?;
        let call = path[at];
        let parent = path[at.checked_sub(1)?];
        let parts: Vec<_> = call.nodes().collect();
        let (&input, stage) = parts.split_last()?;
        if !ATOMIC.contains(&input.kind) || !can_swap(input, stage) {
            return None;
        }
        let text = self.text(file);
        let function = &text[call.range().0 as usize..stage.last()?.range().1 as usize];
        let mut replacement = format!("{} |> {function}", written(input, text));
        if pipeline(parent) {
            // The right side is already a stage, not a separate input.
            if parent.nodes().next()?.range() != call.range() {
                return None;
            }
        } else if !matches!(
            parent.kind,
            K::Block | K::ParenExpr | K::TupleExpr | K::ListExpr
        ) {
            replacement = format!("({replacement})");
        }
        self.pipeline_edit(file, call, replacement, "Convert call to pipeline")
    }

    pub(super) fn to_call(&self, file: FileId, offset: u32) -> Option<Action> {
        let path = tree::path_to(&self.module(file)?.tree, offset);
        let pipe = path.into_iter().rev().find(|n| pipeline(n))?;
        let mut parts = pipe.nodes();
        let input = parts.next()?;
        let function = parts.next()?;
        let stage = if function.kind == K::AppExpr {
            function.nodes().collect()
        } else {
            vec![function]
        };
        if !can_swap(input, &stage) {
            return None;
        }
        let text = self.text(file);
        let argument = written(input, text);
        let function = written(function, text);
        let replacement = if ATOMIC.contains(&input.kind) {
            format!("{function} {argument}")
        } else {
            format!("{function} ({argument})")
        };
        self.pipeline_edit(file, pipe, replacement, "Convert pipeline to call")
    }

    fn pipeline_edit(
        &self,
        file: FileId,
        node: &Node,
        replacement: String,
        title: &str,
    ) -> Option<Action> {
        let text = self.text(file);
        let (start, end) = node.range();
        if has_error(node)
            || captures_argument(node)
            || has_comment(written(node, text))
            || self.unsafe_to_move(file, node)
        {
            return None;
        }
        let mut candidate = text.to_owned();
        candidate.replace_range(start as usize..end as usize, &replacement);
        self.candidate_checks(file, &candidate, None)
            .then(|| Action {
                title: title.to_owned(),
                kind: "refactor.rewrite",
                edits: vec![edit(file, start, end, replacement)],
            })
    }
}

#[cfg(test)]
mod tests;
