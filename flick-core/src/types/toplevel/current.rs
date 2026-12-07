//! The item being checked and declaration neighbor helpers.

use super::TopLevel;
use crate::syntax::cst::{Node, foreign_words};
use crate::syntax::kind::SyntaxKind as K;

impl<'a> TopLevel<'a> {
    /// The declaration of the top-level item being checked.
    pub(in crate::types) fn current_decl(&self) -> Option<&'a Node> {
        self.current
            .and_then(|j| self.items.get(j))
            .map(|item| item.decl)
    }
}

pub(in crate::types) fn foreign_name<'t>(decl: &Node, text: &'t str) -> Option<&'t str> {
    foreign_words(decl).1.map(|t| t.text(text))
}

pub(super) fn prev_non_attr<'a>(decls: &[&'a Node], i: usize) -> Option<&'a Node> {
    decls[..i]
        .iter()
        .rev()
        .copied()
        .find(|n| n.kind != K::Attribute)
}

pub(in crate::types) fn next_non_attr<'a>(decls: &[&'a Node], i: usize) -> Option<&'a Node> {
    decls[i + 1..]
        .iter()
        .copied()
        .find(|n| n.kind != K::Attribute)
}
