//! Paths of fields: `user.address.city` is a left-nested `FieldExpr` per
//! step, and the accessor `.address.city` an `AccessorExpr` of
//! `AccessorStep`s. A step written `.?label` keeps its `?` as a token of
//! its own node, apart from the propagation `user?.city`, whose `?` is a
//! `QuestionExpr` below the step.

use super::cst::{Node, Token};
use super::kind::SyntaxKind as K;

/// Access mode declared on a record slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FieldMode {
    Plain,
    Mutable,
    Atomic,
}

/// The explicit mode and its source range, when present on a `RecordTypeField`.
pub fn mode_token(field: &Node) -> Option<Token> {
    field
        .child_tokens()
        .find(|t| matches!(t.kind, K::MutKw | K::AtomicKw))
}

pub fn mode(field: &Node) -> FieldMode {
    match mode_token(field).map(|t| t.kind) {
        Some(K::MutKw) => FieldMode::Mutable,
        Some(K::AtomicKw) => FieldMode::Atomic,
        _ => FieldMode::Plain,
    }
}

/// Whether `step`, a `FieldExpr` or an `AccessorStep`, is written `.?label`.
pub fn is_optional(step: &Node) -> bool {
    step.has_token(K::Question)
}

/// The steps of the rooted path ending at the `FieldExpr` `node`, root
/// first, and its root, which the parser may have left out: those of
/// `user.a.?b` are `.a` and `.?b`, its root `user`. Parentheses, a `?` and
/// an application end a path, as its root.
pub fn steps(node: &Node) -> (Option<&Node>, Vec<&Node>) {
    let mut steps = vec![node];
    let mut root = node.nodes().next();
    while let Some(lhs) = root.filter(|n| n.kind == K::FieldExpr) {
        steps.push(lhs);
        root = lhs.nodes().next();
    }
    steps.reverse();
    (root, steps)
}
