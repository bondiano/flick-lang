//! Bounded integer arithmetic expressions captured from bindings and updates,
//! and lowered into [`RelDomain`] once numeric operators settle
//! (`docs/formal/refinements.md` §10, `#2761`). Each operator and literal node
//! records its source range so discharge admits it only when type settling
//! confirmed primitive signed 32-bit `Int` arithmetic (never overloaded
//! `Numeric`).

use super::Checker;
use super::formula::{Atom, Literal, Value};
use super::interval::{Bound, Op};
use super::logic::Knowledge;
use super::rel::{RelDomain, RelOp};
use crate::numeric::Num;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::sugar_lints::unparen;
use crate::types::typing::Range;

/// Maximum AST nodes read per arithmetic expression; larger ones stay opaque.
const MAX_ARITH_NODES: u32 = 32;

/// Maximum indirection steps when resolving a constant `Int` divisor.
const MAX_CONST_DEPTH: u8 = 4;

/// Primitive `Int` binary arithmetic operations admitted by the relational solver.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub(in crate::types) enum ArithOp {
    Add,
    Sub,
    Div,
}

impl ArithOp {
    pub(in crate::types) fn from_token(kind: K) -> Option<Self> {
        match kind {
            K::Plus => Some(ArithOp::Add),
            K::Minus => Some(ArithOp::Sub),
            K::Slash => Some(ArithOp::Div),
            _ => None,
        }
    }
}

/// A bounded arithmetic tree defining a local or SSA version.
#[derive(Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub(in crate::types) enum ArithExpr {
    Val(Value),
    IntLit(i32, Range),
    Bin {
        op: ArithOp,
        lhs: Box<ArithExpr>,
        rhs: Box<ArithExpr>,
        /// Source range of the `BinExpr` (or `AssignStmt` for `+=`/`-=`/`/=`).
        at: Range,
    },
}

impl Checker<'_> {
    /// Parses a bounded `+`/`-`/`/` expression in the current proof state.
    pub(in crate::types) fn proof_arith_expr(&self, node: &Node) -> Option<ArithExpr> {
        if !self.proofs.enabled() {
            return None;
        }
        let mut budget = MAX_ARITH_NODES;
        self.parse_arith(node, &mut budget)
    }

    fn parse_arith(&self, node: &Node, budget: &mut u32) -> Option<ArithExpr> {
        if *budget == 0 {
            return None;
        }
        *budget -= 1;
        let node = unparen(node);
        let children: Vec<&Node> = node.nodes().collect();
        match (node.kind, children.as_slice()) {
            (K::Block, [only]) => self.parse_arith(only, budget),
            (K::BinExpr, [lhs, rhs]) => {
                let op_tok = node.child_tokens().find(|t| t.kind.is_binary_op())?;
                let op = ArithOp::from_token(op_tok.kind)?;
                let lhs = Box::new(self.parse_arith(lhs, budget)?);
                let rhs = Box::new(self.parse_arith(rhs, budget)?);
                Some(ArithExpr::Bin {
                    op,
                    lhs,
                    rhs,
                    at: node.range(),
                })
            }
            _ => {
                if let Some(val) = self.proof_value(node) {
                    return Some(ArithExpr::Val(val));
                }
                if let Some(Literal::Number(bits)) = self.proof_literal(node) {
                    return exact_i32_from_bits(bits).map(|k| ArithExpr::IntLit(k, node.range()));
                }
                None
            }
        }
    }

    /// Builds and closes a [`RelDomain`] from settled `Int` facts in `knowledge`
    /// plus verified primitive `Int` arithmetic definitions reachable from
    /// `subjects` and those facts.
    pub(super) fn build_rel_domain(
        &self,
        knowledge: &Knowledge<Atom>,
        subjects: &[&Value],
    ) -> RelDomain {
        let mut rel = RelDomain::new();
        for (atom, result) in knowledge.atoms() {
            match atom {
                Atom::Compare {
                    value,
                    op,
                    bound: Bound::Int(k),
                } => rel.learn_compare(value, *op, *k, *result),
                Atom::Order {
                    left,
                    op: Op::Lt,
                    right,
                } => rel.learn_order(left, right, *result),
                _ => {}
            }
        }
        for &subject in subjects {
            if !self.value_muts_are_int(subject) {
                continue;
            }
            let int_relevant = matches!(
                subject,
                Value::Length(_, _) | Value::Lit(Literal::Number(_))
            ) || self.find_arith_def(subject).is_some();
            if int_relevant {
                let _ = rel.intern(subject);
            }
        }
        // Expand arithmetic definitions transitively over interned values; each
        // slot is visited at most once and bounded by `MAX_VARS`.
        let mut cursor = 0;
        while cursor < rel.var_count() {
            let val = rel.var_value(cursor).clone();
            if self.value_muts_are_int(&val)
                && let Some(expr) = self.find_arith_def(&val)
            {
                let dst = cursor + 1;
                self.lower_arith_into(dst, expr, &mut rel);
            }
            cursor += 1;
        }
        rel.close();
        rel
    }

    fn find_arith_def(&self, value: &Value) -> Option<&ArithExpr> {
        self.proofs
            .arith_defs
            .iter()
            .rev()
            .find(|(v, _)| v == value)
            .map(|(_, expr)| expr)
    }

    fn is_primitive_int_range(&self, at: Range) -> bool {
        self.typing.numeric.get(&at) == Some(&Num::Int)
            && !self.typing.generic_numeric.contains(&at)
    }

    fn resolve_int_const(&self, expr: &ArithExpr, depth: u8) -> Option<i64> {
        if depth == 0 {
            return None;
        }
        match expr {
            ArithExpr::IntLit(k, at) => self.is_primitive_int_range(*at).then_some(i64::from(*k)),
            ArithExpr::Val(Value::Lit(Literal::Number(bits))) => {
                exact_i32_from_bits(*bits).map(i64::from)
            }
            ArithExpr::Val(v) if self.value_muts_are_int(v) => {
                let def = self.find_arith_def(v)?;
                self.resolve_int_const(def, depth - 1)
            }
            _ => None,
        }
    }

    fn lower_arith_into(&self, dst: usize, expr: &ArithExpr, rel: &mut RelDomain) {
        match expr {
            ArithExpr::IntLit(k, at) => {
                if self.is_primitive_int_range(*at) {
                    let k = i64::from(*k);
                    rel.add_ge_const(dst, k);
                    rel.add_le_const(dst, k);
                }
            }
            ArithExpr::Val(v) => {
                if self.value_muts_are_int(v)
                    && let Some(src) = rel.intern(v)
                {
                    rel.add_diff(dst, src, 0);
                    rel.add_diff(src, dst, 0);
                }
            }
            ArithExpr::Bin { op, lhs, rhs, at } => {
                if !self.is_primitive_int_range(*at) {
                    return;
                }
                match op {
                    ArithOp::Div => {
                        let Some(divisor) = self
                            .resolve_int_const(rhs, MAX_CONST_DEPTH)
                            .filter(|&k| k >= 1)
                        else {
                            return;
                        };
                        let Some(lhs_var) = self.lower_arith_operand(lhs, rel) else {
                            return;
                        };
                        rel.add_op(RelOp::DivConst {
                            dst,
                            lhs: lhs_var,
                            divisor,
                        });
                    }
                    ArithOp::Add => {
                        let Some(lhs_var) = self.lower_arith_operand(lhs, rel) else {
                            return;
                        };
                        let Some(rhs_var) = self.lower_arith_operand(rhs, rel) else {
                            return;
                        };
                        rel.add_op(RelOp::Add {
                            dst,
                            lhs: lhs_var,
                            rhs: rhs_var,
                        });
                    }
                    ArithOp::Sub => {
                        let Some(lhs_var) = self.lower_arith_operand(lhs, rel) else {
                            return;
                        };
                        let Some(rhs_var) = self.lower_arith_operand(rhs, rel) else {
                            return;
                        };
                        rel.add_op(RelOp::Sub {
                            dst,
                            lhs: lhs_var,
                            rhs: rhs_var,
                        });
                    }
                }
            }
        }
    }

    fn lower_arith_operand(&self, expr: &ArithExpr, rel: &mut RelDomain) -> Option<usize> {
        match expr {
            ArithExpr::Val(v) => self.value_muts_are_int(v).then(|| rel.intern(v)).flatten(),
            ArithExpr::IntLit(k, at) => self
                .is_primitive_int_range(*at)
                .then(|| rel.intern_lit(*k))
                .flatten(),
            ArithExpr::Bin { op, lhs, rhs, at } => {
                if !self.is_primitive_int_range(*at) {
                    return None;
                }
                match op {
                    ArithOp::Div => {
                        let divisor = self
                            .resolve_int_const(rhs, MAX_CONST_DEPTH)
                            .filter(|&k| k >= 1)?;
                        let lhs_var = self.lower_arith_operand(lhs, rel)?;
                        let tmp = rel.fresh_temp()?;
                        rel.add_op(RelOp::DivConst {
                            dst: tmp,
                            lhs: lhs_var,
                            divisor,
                        });
                        Some(tmp)
                    }
                    ArithOp::Add => {
                        let lhs_var = self.lower_arith_operand(lhs, rel)?;
                        let rhs_var = self.lower_arith_operand(rhs, rel)?;
                        let tmp = rel.fresh_temp()?;
                        rel.add_op(RelOp::Add {
                            dst: tmp,
                            lhs: lhs_var,
                            rhs: rhs_var,
                        });
                        Some(tmp)
                    }
                    ArithOp::Sub => {
                        let lhs_var = self.lower_arith_operand(lhs, rel)?;
                        let rhs_var = self.lower_arith_operand(rhs, rel)?;
                        let tmp = rel.fresh_temp()?;
                        rel.add_op(RelOp::Sub {
                            dst: tmp,
                            lhs: lhs_var,
                            rhs: rhs_var,
                        });
                        Some(tmp)
                    }
                }
            }
        }
    }
}

/// Converts a finite IEEE binary64 bit pattern to an exact `i32`, returning
/// `None` for non-integers or out-of-range values.
#[allow(
    clippy::cast_possible_truncation,
    clippy::float_cmp,
    reason = "exact integral range check before i32 conversion"
)]
pub(super) fn exact_i32_from_bits(bits: u64) -> Option<i32> {
    let n = f64::from_bits(bits);
    if n.is_finite() && n.fract() == 0.0 && (f64::from(i32::MIN)..=f64::from(i32::MAX)).contains(&n)
    {
        Some(n as i32)
    } else {
        None
    }
}
