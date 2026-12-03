//! Expressions with a shorter form: T053 two string literals joined with
//! `++`. T052, a `fun` that only passes its parameter on, is retired: T097
//! reports that `fun` with the form that keeps when it runs
//! (`canonical/forwarding.rs`).

use super::super::Checker;
use crate::diagnostics::codes;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

impl Checker<'_> {
    pub(super) fn hygiene_lints(&mut self, node: &Node) {
        if node.kind == K::BinExpr && node.has_token(K::PlusPlus) {
            self.joined_literals(node);
        }
    }

    /// T053: `"a" ++ "b"` is `"ab"`.
    fn joined_literals(&mut self, node: &Node) {
        let parts: Vec<&Node> = node.nodes().collect();
        let [lhs, rhs] = parts[..] else {
            return;
        };
        let plain = |n: &Node| {
            let s = self.source_of(n).trim();
            n.kind == K::Literal
                && s.len() >= 2
                && s.starts_with('"')
                && !s.starts_with("\"\"\"")
                && !s.contains('\n')
        };
        // literals on lines of their own wrap a long text
        if !plain(lhs) || !plain(rhs) || !self.one_line(node) {
            return;
        }
        self.lint(
            codes::T053,
            "two string literals joined with `++`: one literal says it".to_owned(),
            self.span(node),
            |this| {
                let (left, right) = (this.source_of(lhs).trim(), this.source_of(rhs).trim());
                let joined = format!("{}{}", &left[..left.len() - 1], &right[1..]);
                ("write one literal", vec![this.replace(node, &joined)], true)
            },
        );
    }
}

#[cfg(test)]
#[path = "hygiene_tests.rs"]
mod tests;
