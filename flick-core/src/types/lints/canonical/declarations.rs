//! The declaration forms of T097: `let f x = x + 1` as `let f = (+ 1)`. A
//! declaration is checked against a type of its own that a value checks
//! against the same way, a local one's or a top-level one's plain
//! signature, so a method, an operation or a function of another module
//! may stand for its body. An argument may expect a type such as
//! `forall t. a^{t} -> b`, which checks a value apart from a `fun`.

use super::super::super::Checker;
use super::super::single;
use super::{Function, forwarding};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

impl Checker<'_> {
    /// `let f x = x + 1` as `let f = (+ 1)`: a private or local declaration
    /// with plain parameters, keeping its name, signature and documentation.
    pub(super) fn shorten_declaration(&mut self, decl: &Node, top: bool) {
        let Some(params) = decl.nodes().find(|n| n.kind == K::Params) else {
            return;
        };
        // a result annotation, `rec`, a contract, an attribute or a native
        // body is written on the parameters, and a public declaration keeps
        // its own
        let written_form = decl.has_token(K::Colon)
            || self.typing.stays_recursive(decl.range())
            || decl.has_token(K::MutKw)
            || decl.has_token(K::LazyKw)
            || decl.has_token(K::AssertKw)
            || decl
                .nodes()
                .any(|n| matches!(n.kind, K::Contract | K::Attribute | K::NativeOverride));
        let name = decl.nodes().next().map_or("", |n| self.source_of(n).trim());
        if written_form || (top && self.exposes(name)) {
            return;
        }
        let Some(body) = decl.nodes().find(|n| n.kind == K::Block) else {
            return;
        };
        let params: Vec<&Node> = params.nodes().collect();
        let function = single(body)
            .and_then(|b| self.function_of(&params, b))
            .map(|f| Function {
                declaration: true,
                own_type: !top
                    || self
                        .signed_type(name)
                        .is_some_and(|t| forwarding::plain(&t)),
                ..f
            });
        let (start, _) = params.first().map_or((0, 0), |p| p.range());
        let (_, end) = body.range();
        self.shorten(decl, function, Some((start, end)));
    }

    /// Whether the module's `exposing` names `name`, or exposes everything.
    pub(super) fn exposes(&self, name: &str) -> bool {
        let Some(root) = self.root else { return true };
        root.nodes()
            .filter(|n| n.kind == K::ModuleHeader)
            .flat_map(|h| h.nodes().filter(|n| n.kind == K::Exposing))
            .any(|exposing| {
                exposing.has_token(K::DotDot)
                    || exposing.nodes().any(|item| {
                        let text = self.source_of(item).trim();
                        text == ".." || text == name
                    })
            })
    }
}
