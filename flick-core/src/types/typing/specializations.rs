//! The ordinary and pure bodies share declarations and dictionary symbols.
//! Each has its own typing facts indexed by the same source ranges.

use std::mem;

use super::Typing;
use crate::syntax::cst::Node;

impl Typing {
    /// Source references always use the general name. Only a declaration
    /// and the IR that implements it need the specialized symbol.
    pub(crate) fn implementation_name<'a>(&'a self, decl: &Node, written: &'a str) -> &'a str {
        if self.specializations.is_empty() {
            return written;
        }
        self.specializations
            .get(&decl.range())
            .map_or(written, String::as_str)
    }

    /// The module emits one copy of each dictionary, including those
    /// discovered only while checking a specialized body.
    pub(in crate::types) fn take_instances_from(&mut self, from: &mut Self) {
        self.dict_coercions = mem::take(&mut from.dict_coercions);
        self.all_fields_instances = mem::take(&mut from.all_fields_instances);
        self.default_instances = mem::take(&mut from.default_instances);
    }
}
