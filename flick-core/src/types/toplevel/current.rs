//! The item being checked and declaration neighbor helpers.

use super::TopLevel;
use crate::syntax::cst::{Node, foreign_words};
use crate::syntax::kind::SyntaxKind as K;
use crate::types::sugar_lints::unparen;

impl<'a> TopLevel<'a> {
    /// Match the exact node of a top-level function, never a local with
    /// the same name or an unrelated lambda inside its body.
    pub(in crate::types) fn parameter_limit(
        &self,
        module: &str,
        text: &str,
        node: &Node,
    ) -> Option<u32> {
        self.max_params_by_function
            .iter()
            .find_map(|(qualified, limit)| {
                let (owner, name) = qualified.rsplit_once('.')?;
                if owner != module {
                    return None;
                }
                let decl = self.items[*self.by_name.get(name)?].decl;
                if decl.range() == node.range() {
                    return Some(*limit);
                }
                if decl.kind == K::LetDecl
                    && matches!(node.kind, K::FunExpr | K::ClauseFunExpr | K::SectionExpr)
                {
                    let parts = super::let_parts(decl, text);
                    let mut statements = parts.body?.nodes();
                    if parts.params.is_empty()
                        && unparen(statements.next()?).range() == node.range()
                        && statements.next().is_none()
                    {
                        return Some(*limit);
                    }
                }
                None
            })
    }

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
