//! Reject a direct call only when its arguments make a requirement false.
//! This pass is also available without the optional proof engine.

use super::super::Checker;
use super::super::bindings::let_parts;
use super::super::const_eval::Value;
use super::super::sugar_lints::{applied, unparen};
use super::super::typing::{Range, Ref};
use crate::consteval::Const;
use crate::diagnostics::{Diagnostic, codes};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

struct Call<'a, 'n> {
    decl: &'a Node,
    args: Vec<&'n Node>,
}

impl<'a> Checker<'a> {
    pub(super) fn check_preconditions(&mut self, decls: &[&Node]) {
        let mut pending = decls.to_vec();
        while let Some(node) = pending.pop() {
            if matches!(node.kind, K::Contract | K::ProofDecl | K::LawDecl) {
                continue;
            }
            if matches!(node.kind, K::AppExpr | K::BinExpr)
                && let Some(error) = self.violated_precondition(node)
            {
                self.diagnostic(error);
            }
            pending.extend(node.nodes());
        }
    }

    fn local_call<'n>(&self, node: &'n Node) -> Option<Call<'a, 'n>> {
        let (mut head, mut args) = applied(node)?;
        let supplied = if node.kind == K::BinExpr {
            1
        } else {
            args.len()
        };
        // Parenthesized partial applications can supply earlier arguments.
        while unparen(head).kind == K::AppExpr {
            let (inner, mut prefix) = applied(unparen(head))?;
            prefix.append(&mut args);
            args = prefix;
            head = inner;
        }
        let Ref::Value { module, name } = self.typing.names.get(&unparen(head).range())? else {
            return None;
        };
        if module != &self.env.module || self.typing.gathered.contains_key(&node.range()) {
            return None;
        }
        let decl = self.value_decl(name)?;
        let arity = self.written_params(name);
        // Check the application that completes the declaration's parameters
        // exactly once. Further arguments belong to the returned function.
        if decl.kind != K::LetDecl || arity <= args.len() - supplied || arity > args.len() {
            return None;
        }
        args.truncate(arity);
        Some(Call { decl, args })
    }

    fn violated_precondition(&self, node: &Node) -> Option<Diagnostic> {
        let Call { decl, args } = self.local_call(node)?;
        let contract = decl.nodes().find(|n| n.kind == K::Contract)?;
        let parts = let_parts(decl, self.text);
        let bindings = self.constant_bindings(&parts.params, &args, &[])?;
        let resolve = |expr: &Node| match expr.kind {
            K::AppExpr => self.eval_predicate(expr, &bindings),
            _ => self.bound_constant(expr, &bindings),
        };
        for entry in contract.nodes().filter(|n| n.kind == K::Requires) {
            let Some(predicate) = entry.nodes().next() else {
                continue;
            };
            if self.eval_typed(predicate, &resolve) != Some(Value::Const(Const::Bool(false))) {
                continue;
            }
            let name = parts.name?;
            let values = parts
                .params
                .iter()
                .zip(&bindings)
                .filter_map(|(param, (_, value))| {
                    let Value::Int(i) = value else { return None };
                    Some(format!("{} = {i}", self.text_of(param)))
                })
                .collect::<Vec<_>>();
            let condition = self.text_of(entry);
            let message = if values.is_empty() {
                format!("call to `{name}` violates `{condition}`")
            } else {
                format!(
                    "call to `{name}` violates `{condition}` with {}",
                    values.join(", ")
                )
            };
            return Some(
                Diagnostic::error(codes::T148, message, self.span(node))
                    .with_related(self.span(entry), "precondition declared here"),
            );
        }
        None
    }

    /// Resolve by binder range, never by the spelling in the caller.
    fn bound_constant(&self, expr: &Node, bindings: &[(Range, Value)]) -> Option<Value> {
        let at = self.typing.binders.get(&expr.range())?;
        bindings
            .iter()
            .find(|(param, _)| param == at)
            .map(|(_, v)| v.clone())
    }

    fn constant_bindings(
        &self,
        params: &[&Node],
        args: &[&Node],
        outer: &[(Range, Value)],
    ) -> Option<Vec<(Range, Value)>> {
        if params.iter().any(|p| p.kind != K::VarPat) {
            return None;
        }
        params
            .iter()
            .zip(args)
            .map(|(param, arg)| {
                let value = self.eval_typed(arg, &|expr| self.bound_constant(expr, outer))?;
                Some((param.range(), value))
            })
            .collect()
    }

    /// Allow a single layer of local predicate helpers. Their arguments and
    /// bodies can read parameters, but cannot call other functions or recurse.
    fn eval_predicate(&self, node: &Node, outer: &[(Range, Value)]) -> Option<Value> {
        let Call { decl, args } = self.local_call(node)?;
        if self.typing.runtime.contains(&node.range())
            || self.typing.sync.contains(&node.range())
            || decl.nodes().any(|n| n.kind == K::NativeOverride)
        {
            return None;
        }
        let parts = let_parts(decl, self.text);
        let bindings = self.constant_bindings(&parts.params, &args, outer)?;
        self.eval_typed(parts.body?, &|expr| self.bound_constant(expr, &bindings))
    }
}
