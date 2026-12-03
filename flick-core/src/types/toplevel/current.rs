//! The item being checked, for what is reported against the item as a
//! whole.

use super::TopLevel;
use crate::syntax::cst::Node;

impl<'a> TopLevel<'a> {
    /// The declaration of the top-level item being checked.
    pub(in crate::types) fn current_decl(&self) -> Option<&'a Node> {
        self.current
            .and_then(|j| self.items.get(j))
            .map(|item| item.decl)
    }
}
