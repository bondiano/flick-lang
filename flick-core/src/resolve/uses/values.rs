//! Resolve free names and references in value expressions.

use super::{Local, Namespace, OpenedValue, Reference, Walker};
use crate::source::{FileId, Span};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

/// Unqualified values used by the body of this definition. Bind its parameters
/// and nested locals as usual, leaving the definition itself visible as an edge
/// even when the author wrote an explicit recursion marker.
pub(crate) fn free_values(
    decl: &Node,
    text: &str,
    file: FileId,
    generated: u32,
    opened_value: OpenedValue<'_>,
) -> impl Iterator<Item = String> {
    let mut walker = Walker::new(text, file, generated);
    walker.opened_value = Some(opened_value);
    for params in decl.nodes().filter(|n| n.kind == K::Params) {
        walker.bind_patterns(params);
    }
    for body in decl.nodes().filter(|n| n.kind == K::Block) {
        walker.walk(body);
    }
    walker
        .out
        .into_iter()
        .filter(|r| r.namespace == Namespace::Value && r.qualifier.is_none())
        .map(|r| r.name)
}

impl Walker<'_> {
    /// A generated module open can shadow an otherwise free function name.
    pub(super) fn open_expr(&mut self, node: &Node) {
        let Some(body) = node.nodes().last() else {
            return;
        };
        let module = node
            .child_tokens()
            .filter(|t| t.kind == K::Con)
            .map(|t| t.text(self.text))
            .collect::<Vec<_>>()
            .join(".");
        let first = self.out.len();
        self.walk(body);
        for r in &mut self.out[first..] {
            if r.qualifier.is_none()
                && r.namespace == Namespace::Value
                && self
                    .opened_value
                    .is_some_and(|exports| exports(&module, &r.name))
            {
                r.qualifier = Some(module.clone());
            }
        }
    }

    pub(super) fn reference(&mut self, node: &Node, con_namespace: Namespace) {
        let tokens: Vec<_> = node
            .child_tokens()
            .take_while(|t| matches!(t.kind, K::Con | K::Ident | K::Dot))
            .filter(|t| t.kind != K::Dot)
            .collect();
        let (Some(first), Some(last)) = (tokens.first(), tokens.last()) else {
            return;
        };
        let span = Span::new(self.file, first.start, last.end);
        let parts: Vec<&str> = tokens.iter().map(|t| t.text(self.text)).collect();
        let Some((&name, qualifier)) = parts.split_last() else {
            return;
        };
        if qualifier
            .first()
            .is_some_and(|name| self.module_locals.contains(name))
        {
            return;
        }
        // a companion `T$schema` of generated code is a value, its token one
        let namespace = if last.kind == K::Con {
            con_namespace
        } else if con_namespace == Namespace::Type {
            return;
        } else {
            Namespace::Value
        };
        if qualifier.is_empty() {
            if self.is_rule(name, first.start >= self.generated) {
                return;
            }
            // every binder of the name in scope counts as used: the branches
            // of an or-pattern bind it once each
            let mut found = false;
            let generated = first.start >= self.generated;
            let seen = |l: &&mut Local| l.name == name && l.generated == generated;
            for local in self.locals.iter_mut().filter(seen) {
                local.used = true;
                found = true;
            }
            if found {
                return;
            }
        }
        self.out.push(Reference {
            namespace,
            qualifier: (!qualifier.is_empty()).then(|| qualifier.join(".")),
            name: name.to_owned(),
            span,
            top: self.top,
        });
    }
}
