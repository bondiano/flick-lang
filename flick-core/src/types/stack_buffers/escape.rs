//! Escape, closure-capture, suspension, tail-call and foreign-boundary checks
//! for `Buffer.Stack` handles (`FLICK-T150`, `#2038`).

use std::collections::HashSet;

use super::Refusal;
use super::layout::{preorder, unparen};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::typing::{Ref, StackBufferCallKind};

impl Checker<'_> {
    pub(super) fn check_callback_safety<'n>(
        &self,
        raw_cb: &'n Node,
        enclosing_fn: &str,
        foreign_names: &HashSet<String>,
    ) -> Result<(), Refusal<'n>> {
        let cb = unparen(raw_cb);
        if cb.kind != K::FunExpr {
            return Err((
                cb,
                "a host stack buffer callback must be an inline `fun buf -> ...` so escapes and suspension can be verified"
                    .into(),
            ));
        }
        let mut param_name = None;
        let mut body_node = None;
        for child in cb.nodes() {
            if param_name.is_none()
                && matches!(child.kind, K::VarPat | K::WildcardPat | K::ParenPat)
            {
                param_name = first_ident_text(child, self.text);
            } else {
                body_node = Some(child);
            }
        }
        let Some(body) = body_node else {
            return Ok(());
        };
        if let Some(ref handle) = param_name {
            self.check_handle_scope(body, handle, enclosing_fn, foreign_names, true)?;
        } else {
            self.check_no_suspension(body)?;
        }
        Ok(())
    }

    pub(super) fn check_block_make_escapes(
        &self,
        block: &Node,
        enclosing_fn: &str,
        foreign_names: &HashSet<String>,
        errors: &mut Vec<(Span, String)>,
    ) {
        let stmts: Vec<&Node> = block.nodes().collect();
        for (i, stmt) in stmts.iter().enumerate() {
            if stmt.kind != K::LetDecl {
                continue;
            }
            let Some(val) = stmt.nodes().last() else {
                continue;
            };
            let is_make = unparen(val).kind == K::AppExpr
                && unparen(val).nodes().next().and_then(|h| self.stack_ctor(h))
                    == Some(StackBufferCallKind::Make);
            if !is_make {
                continue;
            }
            let Some(handle) = stmt
                .nodes()
                .next()
                .and_then(|p| first_ident_text(p, self.text))
            else {
                continue;
            };
            for (j, later) in stmts.iter().enumerate().skip(i + 1) {
                let is_tail = j + 1 == stmts.len();
                if let Err((err_node, msg)) =
                    self.check_handle_scope(later, &handle, enclosing_fn, foreign_names, is_tail)
                {
                    errors.push((self.span(err_node), msg));
                }
            }
        }
    }

    fn check_handle_scope<'n>(
        &self,
        node: &'n Node,
        handle: &str,
        enclosing_fn: &str,
        foreign_names: &HashSet<String>,
        in_tail: bool,
    ) -> Result<(), Refusal<'n>> {
        self.check_no_suspension(node)?;
        if in_tail && self.expr_returns_handle(node, handle) {
            return Err((
                node,
                format!("host stack buffer `{handle}` cannot escape its owning stack frame"),
            ));
        }
        self.check_handle_uses(node, handle, enclosing_fn, foreign_names)
    }

    fn check_no_suspension<'n>(&self, node: &'n Node) -> Result<(), Refusal<'n>> {
        for node in preorder(node) {
            if matches!(node.kind, K::TaskExpr | K::LazyExpr) {
                return Err((
                    node,
                    "a host stack buffer cannot cross a `task` or `lazy` suspension boundary"
                        .into(),
                ));
            }
            if node.kind == K::PrefixExpr && node.child_tokens().any(|t| t.kind == K::AwaitKw) {
                return Err((
                    node,
                    "a host stack buffer cannot stay live across `await` suspension".into(),
                ));
            }
            if self.typing.suspends.contains(&node.range()) || self.is_concurrent_call(node) {
                return Err((
                    node,
                    "a host stack buffer cannot stay live across an async, fiber, or suspending effect boundary"
                        .into(),
                ));
            }
        }
        Ok(())
    }

    fn check_handle_uses<'n>(
        &self,
        node: &'n Node,
        handle: &str,
        enclosing_fn: &str,
        foreign_names: &HashSet<String>,
    ) -> Result<(), Refusal<'n>> {
        let mut pending = vec![node];
        while let Some(node) = pending.pop() {
            if matches!(node.kind, K::FunExpr | K::ClauseFunExpr) {
                if mentions_ident(node, handle, self.text) {
                    return Err((
                        node,
                        format!(
                            "closure cannot capture host stack buffer `{handle}`; pass values copied out instead"
                        ),
                    ));
                }
                continue;
            }
            if node.kind == K::AppExpr {
                let children: Vec<&Node> = node.nodes().collect();
                if let Some((head, args)) = children.split_first() {
                    let passes_handle = args.iter().any(|a| mentions_ident(a, handle, self.text));
                    if passes_handle
                        && let Some(Ref::Value { module, name }) =
                            self.typing.names.get(&head.range())
                    {
                        if module == &self.env.module && name == enclosing_fn {
                            return Err((
                                node,
                                format!(
                                    "host stack buffer `{handle}` cannot be passed across a recursive or frame-invalidating tail call to `{name}`"
                                ),
                            ));
                        }
                        if self.is_foreign_or_transfer(module, name, foreign_names) {
                            return Err((
                                node,
                                format!(
                                    "host stack buffer `{handle}` cannot be passed to foreign or transfer operation `{module}.{name}`"
                                ),
                            ));
                        }
                    }
                }
            }
            let below = pending.len();
            pending.extend(node.nodes());
            pending[below..].reverse();
        }
        Ok(())
    }

    fn is_foreign_or_transfer(
        &self,
        module: &str,
        name: &str,
        foreign_names: &HashSet<String>,
    ) -> bool {
        if name == "transfer" || module == "Transfer" {
            return true;
        }
        module == self.env.module && foreign_names.contains(name)
    }

    fn expr_returns_handle(&self, node: &Node, handle: &str) -> bool {
        let node = unparen(node);
        match node.kind {
            K::Block => node
                .nodes()
                .last()
                .is_some_and(|last| self.expr_returns_handle(last, handle)),
            K::TupleExpr | K::ListExpr | K::RecordExpr | K::RecordField => {
                node.nodes().any(|c| self.expr_returns_handle(c, handle))
            }
            K::IfExpr => node
                .nodes()
                .skip(1)
                .any(|branch| self.expr_returns_handle(branch, handle)),
            K::MatchExpr => node
                .nodes()
                .filter(|c| c.kind == K::MatchArm)
                .filter_map(|arm| arm.nodes().last())
                .any(|body| self.expr_returns_handle(body, handle)),
            K::AppExpr => {
                let mut kids = node.nodes();
                let head = kids.next();
                let is_ctor = head.is_some_and(|h| {
                    matches!(
                        self.typing.names.get(&h.range()),
                        Some(Ref::Constructor { .. })
                    )
                });
                is_ctor && kids.any(|a| self.expr_returns_handle(a, handle))
            }
            _ => {
                node.nodes().next().is_none()
                    && node
                        .child_tokens()
                        .any(|t| t.kind == K::Ident && t.text(self.text) == handle)
            }
        }
    }
}

fn first_ident_text(node: &Node, text: &str) -> Option<String> {
    let node = unparen(node);
    if let Some(tok) = node.child_tokens().find(|t| t.kind == K::Ident) {
        return Some(tok.text(text).to_owned());
    }
    for child in node.nodes() {
        if let Some(found) = first_ident_text(child, text) {
            return Some(found);
        }
    }
    None
}

fn mentions_ident(node: &Node, target: &str, text: &str) -> bool {
    preorder(node).any(|n| {
        n.child_tokens()
            .any(|t| t.kind == K::Ident && t.text(text) == target)
    })
}
