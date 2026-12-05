//! A cycle of `type let`s, through each other or through a transparent
//! alias, is reported before any of them can expand. A `type let` without
//! `rec` never finishes unfolding into the others; one with `rec` may call
//! only itself, which [`super::termination`] checks.

use super::{Checker, Form, K, Node};
use crate::diagnostics::{Diagnostic, codes};
use crate::resolve::{alias_names, shortest_cycle};

impl Checker<'_> {
    /// The `type let`s on a cycle, which keep their calls.
    pub(super) fn cyclic_type_functions(&mut self, decls: &[&Node]) -> Vec<(u32, u32)> {
        let definitions: Vec<_> = decls
            .iter()
            .filter_map(|&node| {
                let name = self.con_token(node)?;
                let def = self.env.type_def(&self.env.module, &name)?;
                let relevant = match node.kind {
                    K::TypeDecl => matches!(def.form, Form::Alias { .. }),
                    K::TypeLetDecl => true,
                    _ => false,
                };
                relevant.then_some((name, node))
            })
            .collect();
        let edges: Vec<Vec<usize>> = definitions
            .iter()
            .enumerate()
            .map(|(i, (_, node))| {
                alias_names(node, self.text)
                    .iter()
                    .filter_map(|name| definitions.iter().position(|(id, _)| id == name))
                    // a `type let rec` calling itself is the recursion check's
                    .filter(|&j| j != i || !node.has_token(K::RecKw))
                    .collect()
            })
            .collect();
        let mut cyclic = Vec::new();
        for (i, (name, node)) in definitions.iter().enumerate() {
            if node.kind != K::TypeLetDecl {
                continue;
            }
            let Some(path) = shortest_cycle(i, &edges) else {
                continue;
            };
            cyclic.push(node.range());
            let at = self.signature_name_span(node);
            match path.get(1).map(|&j| &definitions[j]) {
                Some((other, with)) if node.has_token(K::RecKw) => {
                    let related = self.signature_name_span(with);
                    self.diagnostic(
                        Diagnostic::error(
                            codes::T104,
                            format!(
                                "`{name}` is recursive with `{other}`: a `type let rec` may call only itself"
                            ),
                            at,
                        )
                        .with_related(related, format!("`{other}` is declared here")),
                    );
                }
                _ => self.error(
                    codes::T096,
                    at,
                    format!("type-level function `{name}` has a cyclic definition"),
                ),
            }
        }
        cyclic
    }
}
