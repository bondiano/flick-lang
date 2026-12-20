//! Small syntax/type helpers shared across `bindings`.

use crate::syntax::cst::Node;
use crate::syntax::patterns;
use crate::types::ty::{Binder, Type};

/// The binders of a scheme's outer `forall`.
pub(super) fn binders(scheme: &Type) -> Vec<Binder> {
    match scheme {
        Type::Forall { vars, body, .. } => vars.iter().cloned().chain(binders(body)).collect(),
        _ => Vec::new(),
    }
}

/// The names a top-level pattern binds, a field pun among them.
pub(in crate::types) fn pattern_names(pattern: &Node, text: &str, out: &mut Vec<String>) {
    let mut names = Vec::new();
    patterns::binders(pattern, &mut names);
    out.extend(names.iter().map(|name| name.text(text).to_owned()));
}
