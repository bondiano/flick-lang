//! Warnings about the shape of code: the size and branching of a function
//! ([`structure`]), conditions that say more than they need
//! ([`conditions`]), list and option code a library function says
//! directly ([`collections`]), expressions with a shorter form
//! ([`hygiene`]), functions with a shorter equivalent form ([`canonical`]),
//! nested `provide` blocks one provider list says ([`providers`]), names
//! and arms that hide something ([`scope`]) and secrets written to a log
//! ([`secrets`]). They run once the module is solved, beside `sugar_lints`.

pub(crate) mod canonical;
mod collections;
mod conditions;
mod const_eval;
mod hygiene;
mod providers;
mod scope;
mod secrets;
mod structure;

use super::Checker;
use super::typing::{Range, Ref};
use crate::diagnostics::{Code, Diagnostic, Edit, Severity};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

impl Checker<'_> {
    /// The lints of `node` itself; the caller walks its children.
    pub(super) fn shape_lints(&mut self, node: &Node) {
        if self.builtin {
            return;
        }
        match node.kind {
            K::SourceFile => self.scope_lints(node),
            K::LetDecl => self.structure(node),
            K::FunExpr | K::ClauseFunExpr | K::UseStmt | K::SectionExpr => {
                self.anonymous_parameters(node);
            }
            K::IfExpr => self.if_lints(node),
            K::BinExpr => self.comparison_lints(node),
            K::MatchExpr => self.bool_match(node),
            K::ProvideExpr => self.provider_lists(node),
            _ => {}
        }
        self.collection_lints(node);
        self.hygiene_lints(node);
        self.canonical_lints(node);
        self.secret_logged(node);
    }

    /// A warning with the fix `fix` of `edits`, safe when `safe`.
    fn lint<M: Into<String>>(
        &mut self,
        code: Code,
        message: String,
        at: Span,
        fix: impl FnOnce(&Self) -> (M, Vec<Edit>, bool),
    ) {
        let warning = Diagnostic::new(code, Severity::Warning, message).with_span(at);
        let warning = {
            let (help, edits, safe) = fix(self);
            if safe {
                warning.with_safe_fix(|| (help, edits))
            } else {
                warning.with_fix(|| (help, edits))
            }
        };
        self.diagnostic(warning);
    }

    /// The edit that writes `replacement` over `node`.
    fn replace(&self, node: &Node, replacement: &str) -> Edit {
        let (start, end) = node.range();
        self.edit(start, end, replacement)
    }

    /// `node` as written, in parentheses unless it is one operand already.
    fn operand(&self, node: &Node) -> String {
        let source = self.source_of(node).trim();
        if atomic(node) {
            source.to_owned()
        } else {
            format!("({source})")
        }
    }

    fn has_purity_overlay(&self, range: Range) -> bool {
        self.typing.mutable_reads.contains(&range)
            || self.typing.coercions.contains_key(&range)
            || self.typing.lifts.contains_key(&range)
            || self.typing.data_lifts.contains_key(&range)
            || self.typing.dicts.contains_key(&range)
            || self.typing.givens.contains_key(&range)
            || self.typing.siblings.contains_key(&range)
            || self.typing.through.contains_key(&range)
            || self.typing.runtime.contains(&range)
            || self.typing.sync.contains(&range)
    }

    /// Whether `node` can be evaluated eagerly and moved before another
    /// expression without running effects, calls, coercions, or mutable reads.
    pub(super) fn is_pure_value(&self, node: &Node) -> bool {
        let range = node.range();
        if self.has_purity_overlay(range) {
            return false;
        }
        match node.kind {
            K::ParenExpr => node
                .nodes()
                .next()
                .is_some_and(|inner| self.is_pure_value(inner)),
            K::Literal => !self.typing.generic_numeric.contains(&range),
            K::NameExpr => matches!(
                self.typing.names.get(&range),
                Some(
                    Ref::Local
                        | Ref::PackedField { .. }
                        | Ref::Value { .. }
                        | Ref::Constructor(_)
                        | Ref::ServiceTag(_)
                )
            ),
            K::FieldExpr => {
                let mut children = node.nodes();
                children
                    .next()
                    .is_some_and(|receiver| self.is_pure_value(receiver))
                    && children.next().is_none()
            }
            _ => false,
        }
    }

    /// Whether `node` is a unary predicate provably free of effects, calls to
    /// unknown code, assertions, panics, or non-termination, so short-circuiting
    /// it preserves program behavior.
    pub(super) fn is_total_predicate(&self, node: &Node) -> bool {
        let range = node.range();
        if self.has_purity_overlay(range) {
            return false;
        }
        match node.kind {
            K::ParenExpr => node
                .nodes()
                .next()
                .is_some_and(|inner| self.is_total_predicate(inner)),
            K::AccessorExpr => node
                .nodes()
                .all(|step| !self.has_purity_overlay(step.range())),
            K::FunExpr => {
                let parts: Vec<&Node> = node.nodes().collect();
                let [param, body] = parts[..] else {
                    return false;
                };
                matches!(param.kind, K::VarPat | K::WildcardPat)
                    && single(body).is_some_and(|expr| self.is_total_pure_expr(expr))
            }
            // a section is the `fun` it stands for
            K::SectionExpr => {
                !node.has_token(K::Comma)
                    && node
                        .nodes()
                        .next()
                        .is_some_and(|body| self.is_total_pure_expr(body))
            }
            K::OperatorSection => {
                node.child_tokens()
                    .find(|t| t.kind.is_section_op())
                    .is_some_and(|op| self.total_operator(op.kind, range))
                    && node.nodes().all(|operand| self.is_total_pure_expr(operand))
            }
            _ => false,
        }
    }

    /// Whether the binary operator `op`, typed at `range`, never fails.
    fn total_operator(&self, op: K, range: Range) -> bool {
        match op {
            K::AndAnd
            | K::OrOr
            | K::EqEq
            | K::NotEq
            | K::Lt
            | K::Le
            | K::Gt
            | K::Ge
            | K::PlusPlus
            | K::OrElse => true,
            // Exclude `**` because `BigInt` negative exponents throw.
            K::Plus | K::Minus | K::Star | K::Slash | K::Percent => {
                self.typing.numeric.contains_key(&range)
            }
            _ => false,
        }
    }

    fn is_total_pure_expr(&self, node: &Node) -> bool {
        let range = node.range();
        if self.has_purity_overlay(range)
            || self.typing.generic_numeric.contains(&range)
            || self.typing.generic_ordered.contains(&range)
            || self.typing.generic_eq.contains(&range)
        {
            return false;
        }
        match node.kind {
            K::ParenExpr => node
                .nodes()
                .next()
                .is_some_and(|inner| self.is_total_pure_expr(inner)),
            K::Block => single(node).is_some_and(|only| self.is_total_pure_expr(only)),
            // a hole is the section's parameter, a value
            K::Literal | K::UnitExpr | K::HoleExpr | K::PlaceholderExpr => true,
            K::NameExpr => self.is_pure_value(node),
            K::FieldExpr => {
                let mut children = node.nodes();
                children
                    .next()
                    .is_some_and(|receiver| self.is_total_pure_expr(receiver))
                    && children.next().is_none()
            }
            K::PrefixExpr => {
                let Some(op) = node.child_tokens().next().map(|t| t.kind) else {
                    return false;
                };
                let ok = match op {
                    K::NotKw => true,
                    K::Minus => self.typing.numeric.contains_key(&range),
                    _ => false,
                };
                ok && node
                    .nodes()
                    .next()
                    .is_some_and(|operand| self.is_total_pure_expr(operand))
            }
            K::BinExpr => {
                let Some(op) = node
                    .child_tokens()
                    .find(|t| t.kind.is_binary_op())
                    .map(|t| t.kind)
                else {
                    return false;
                };
                if !self.total_operator(op, range) {
                    return false;
                }
                let parts: Vec<&Node> = node.nodes().collect();
                matches!(
                    parts[..],
                    [lhs, rhs] if self.is_total_pure_expr(lhs) && self.is_total_pure_expr(rhs)
                )
            }
            K::IfExpr => {
                let parts: Vec<&Node> = node.nodes().collect();
                matches!(
                    parts[..],
                    [c, t, e]
                        if self.is_total_pure_expr(c)
                            && self.is_total_pure_expr(t)
                            && self.is_total_pure_expr(e)
                )
            }
            K::TupleExpr => node.nodes().all(|c| self.is_total_pure_expr(c)),
            _ => false,
        }
    }

    fn one_line(&self, node: &Node) -> bool {
        !self.source_of(node).trim().contains('\n')
    }
}

/// The only statement of a block, when it is an expression.
fn single(node: &Node) -> Option<&Node> {
    if node.kind != K::Block {
        return Some(node);
    }
    let mut statements = node.nodes();
    let only = statements.next()?;
    (statements.next().is_none() && !matches!(only.kind, K::LetDecl | K::Signature)).then_some(only)
}

/// Whether `node` stays one argument/operand wherever it is written (so a
/// function application `f x` is excluded: it splits in argument position,
/// and a field access inherits the atomicity of its receiver).
fn atomic(node: &Node) -> bool {
    match node.kind {
        K::NameExpr
        | K::ParenExpr
        | K::AnnotExpr
        | K::Literal
        | K::TupleExpr
        | K::UnitExpr
        | K::ListExpr
        | K::RecordExpr
        | K::SectionExpr
        | K::OperatorSection
        | K::ProjectionExpr
        | K::AccessorExpr => true,
        K::FieldExpr | K::IndexExpr => node.nodes().next().is_some_and(atomic),
        _ => false,
    }
}
