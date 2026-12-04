//! A cycle of `type let`s without `rec`, through each other or through a
//! transparent alias, is reported before any of them can expand.

use super::{Checker, Form, K, Node};
use crate::diagnostics::codes;
use crate::resolve::{alias_names, shortest_cycle};

impl Checker<'_> {
    /// The `type let`s on a cycle: one without `rec` would never finish
    /// unfolding into the others.
    pub(super) fn cyclic_type_functions(&mut self, decls: &[&Node]) -> Vec<(u32, u32)> {
        let definitions: Vec<_> = decls
            .iter()
            .filter_map(|&node| {
                let name = self.con_token(node)?;
                let def = self.env.type_def(&self.env.module, &name)?;
                let relevant = match node.kind {
                    K::TypeDecl => matches!(def.form, Form::Alias { .. }),
                    K::TypeLetDecl => !node.has_token(K::RecKw),
                    _ => false,
                };
                relevant.then_some((name, node))
            })
            .collect();
        let edges: Vec<Vec<usize>> = definitions
            .iter()
            .map(|(_, node)| {
                alias_names(node, self.text)
                    .iter()
                    .filter_map(|name| definitions.iter().position(|(id, _)| id == name))
                    .collect()
            })
            .collect();
        let mut cyclic = Vec::new();
        for (i, (name, node)) in definitions.iter().enumerate() {
            if node.kind == K::TypeLetDecl && shortest_cycle(i, &edges).is_some() {
                cyclic.push(node.range());
                self.error(
                    codes::T096,
                    self.signature_name_span(node),
                    format!("type-level function `{name}` has a cyclic definition"),
                );
            }
        }
        cyclic
    }
}
