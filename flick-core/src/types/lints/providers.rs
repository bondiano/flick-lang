//! T141: a `provide` block whose body is only another `provide` block. The
//! parser builds the scopes of `provide a, b { body }` as those of
//! `provide a { provide b { body } }`, so the list is the same program
//! written once.

use super::super::{Checker, ProviderLists};
use super::canonical::parent_of;
use super::single;
use crate::diagnostics::{Diagnostic, Edit, Severity, codes};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

impl Checker<'_> {
    /// The chain of blocks that starts at the `provide` block `node`, from
    /// its outermost block only: an inner one joins the outer one's list.
    pub(super) fn provider_lists(&mut self, node: &Node) {
        let level = self.options.thresholds.provider_lists;
        if level == ProviderLists::Off
            || node.range().0 >= self.generated
            || !node.has_token(K::ProvideKw)
            || self.joins_outer(node)
        {
            return;
        }
        let mut heads = vec![node];
        let mut edits = Vec::new();
        while let Some((inner, joints)) = self.nested(heads[heads.len() - 1]) {
            heads.push(inner);
            edits.extend(joints);
        }
        let [outer, inner @ ..] = &heads[..] else {
            return;
        };
        if inner.is_empty() {
            return;
        }
        let severity = if level == ProviderLists::Require {
            Severity::Error
        } else {
            Severity::Warning
        };
        let message = "a `provide` block that holds only another one is one provider list";
        let mut diagnostic =
            Diagnostic::new(codes::T141, severity, message).with_span(self.keyword(outer));
        for block in inner {
            let label = "its providers join the outer list";
            diagnostic = diagnostic.with_related(self.keyword(block), label);
        }
        let diagnostic = diagnostic.with_safe_fix(|| ("write the providers as one list", edits));
        self.diagnostic(diagnostic);
    }

    /// Whether the `provide` block `node` is all that a `provide` block it
    /// sits in holds, so that it joins that block's list.
    fn joins_outer(&self, node: &Node) -> bool {
        let Some(root) = self.root else {
            return false;
        };
        parent_of(root, node).is_some_and(|block| {
            parent_of(root, block)
                .is_some_and(|outer| outer.kind == K::ProvideExpr && self.nested(outer).is_some())
        })
    }

    /// The `provide` block that the block of `head`'s list holds alone,
    /// with the edits that join its providers to that list. A comment
    /// between the list's last provider and the inner `provide` keyword, or
    /// between the closing braces, has no place in one list.
    fn nested<'n>(&self, head: &'n Node) -> Option<(&'n Node, [Edit; 2])> {
        let (last, block, end) = shared_block(head)?;
        let inner =
            single(block).filter(|n| n.kind == K::ProvideExpr && n.has_token(K::ProvideKw))?;
        let first = inner.nodes().next()?;
        let open = (last.range().1, first.range().0);
        let close = (inner.range().1, end);
        let code = |(start, end): (u32, u32)| -> String {
            self.text[start as usize..end as usize]
                .split_whitespace()
                .collect()
        };
        if !matches!(code(open).as_str(), "{provide" | ",{provide") || code(close) != "}" {
            return None;
        }
        let edits = [
            self.edit(open.0, open.1, ", "),
            self.edit(close.0, close.1, ""),
        ];
        Some((inner, edits))
    }

    fn keyword(&self, node: &Node) -> Span {
        node.child_tokens()
            .find(|t| t.kind == K::ProvideKw)
            .map_or_else(|| self.span(node), |t| self.token_span(t))
    }
}

/// The last provider of the list `head` starts, the block it shares and
/// the end of that block's closing brace.
fn shared_block(head: &Node) -> Option<(&Node, &Node, u32)> {
    let mut at = head;
    loop {
        let mut children = at.nodes();
        let (provider, body) = (children.next()?, children.next()?);
        match body.kind {
            K::ProvideExpr => at = body,
            K::Block => return Some((provider, body, at.range().1)),
            _ => return None,
        }
    }
}
