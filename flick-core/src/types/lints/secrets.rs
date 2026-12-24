//! T143: a value `Redacted.reveal` let out that reaches the message of a
//! `Log` call: directly, through `let`s of this function, `++` or a string's
//! holes. What another function does with it is not followed.

use std::collections::HashSet;

use super::super::Checker;
use super::super::interpolation::holes;
use super::super::let_parts;
use super::super::sugar_lints::unparen;
use super::super::typing::Ref;
use super::collections::applied;
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::locals;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

/// The way from a secret to a use of it.
#[derive(Default)]
struct Flow {
    /// The call that reveals it, then each `let` that binds it on.
    path: Vec<Span>,
    /// The `let`s looked at, each once: a name may occur many times.
    seen: HashSet<(u32, u32)>,
}

impl Checker<'_> {
    pub(super) fn secret_logged(&mut self, node: &Node) {
        let Some((call, message)) = self.log_message(node) else {
            return;
        };
        let mut flow = Flow::default();
        if node.range().0 >= self.generated || !self.reveals(message, &mut flow) {
            return;
        }
        let text =
            format!("a secret that `Redacted.reveal` let out is written to the log by `{call}`");
        let mut warning =
            Diagnostic::new(codes::T143, Severity::Warning, text).with_span(self.span(message));
        for (i, at) in flow.path.into_iter().enumerate() {
            let label = if i == 0 {
                "it is revealed here"
            } else {
                "it is bound here"
            };
            warning = warning.with_related(at, label);
        }
        let help = "log `show` of the `Redacted` value, which prints `<redacted>`, or leave it out";
        self.diagnostic(warning.with_fix(|| (help, Vec::new())));
    }

    /// The function of `Log` that `node` calls, and the message it is given.
    fn log_message<'n>(&self, node: &'n Node) -> Option<(String, &'n Node)> {
        let (head, args) = applied(node)?;
        let (name, at) = match self.typing.names.get(&unparen(head).range())? {
            Ref::Value { module, name } if module == "Log" => match name.as_str() {
                "info" | "warn" | "error" | "debug" => (name, 0),
                _ => return None,
            },
            Ref::Operation { service, name, .. } if service == "Log.Log" && name == "write" => {
                (name, 1)
            }
            _ => return None,
        };
        Some((format!("Log.{name}"), args.get(at)?))
    }

    /// Whether the text of `node` holds what a call of `Redacted.reveal` gave.
    fn reveals(&self, node: &Node, flow: &mut Flow) -> bool {
        let mut node = unparen(node);
        // a chain of `++` is as deep as it is long
        while node.kind == K::BinExpr && node.has_token(K::PlusPlus) {
            let mut operands = node.nodes();
            let (Some(left), Some(right)) = (operands.next(), operands.next()) else {
                return false;
            };
            if self.reveals(right, flow) {
                return true;
            }
            node = unparen(left);
        }
        match node.kind {
            K::InterpExpr => (holes(node).into_iter()).any(|(_, hole)| self.reveals(hole, flow)),
            K::Block => (node.nodes().last()).is_some_and(|value| self.reveals(value, flow)),
            K::NameExpr => self.bound_secret(node, flow),
            _ => {
                let revealed = applied(node).is_some_and(|(head, _)| {
                    matches!(
                        self.typing.names.get(&unparen(head).range()),
                        Some(Ref::Value { module, name }) if module == "Redacted" && name == "reveal"
                    )
                });
                if revealed {
                    flow.path.push(self.span(node));
                }
                revealed
            }
        }
    }

    /// Whether the local `name` is a `let` of a revealed secret.
    fn bound_secret(&self, name: &Node, flow: &mut Flow) -> bool {
        if !matches!(self.typing.names.get(&name.range()), Some(Ref::Local)) {
            return false;
        }
        let Some(root) = self.root else {
            return false;
        };
        let text = self.source_of(name).trim();
        let Some(at) = locals::binder(root, name.range().0, text, self.text) else {
            return false;
        };
        if !flow.seen.insert(at) {
            return false;
        }
        let Some(body) = bound_to(root, at, self.text) else {
            return false;
        };
        let revealed = self.reveals(body, flow);
        if revealed {
            flow.path.push(Span::new(self.file, at.0, at.1));
        }
        revealed
    }
}

/// What the name at `at` is bound to, when an immutable `let` binds it alone.
fn bound_to<'n>(root: &'n Node, at: (u32, u32), text: &str) -> Option<&'n Node> {
    let mut node = root;
    loop {
        if node.kind == K::LetDecl {
            let parts = let_parts(node, text);
            if parts
                .pattern
                .is_some_and(|p| p.kind == K::VarPat && p.range() == at)
            {
                let value = parts.params.is_empty() && !parts.rec && !node.has_token(K::MutKw);
                return parts.body.filter(|_| value);
            }
        }
        node = (node.nodes()).find(|n| n.range().0 <= at.0 && at.1 <= n.range().1)?;
    }
}

#[cfg(test)]
#[path = "secrets_tests.rs"]
mod tests;
