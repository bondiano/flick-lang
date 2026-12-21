//! Typed `*big.Int` arithmetic emission with in-place reuse of unnamed
//! expression temporaries (`#1046`).
//!
//! Safety invariant: an operand may be reused as the destination buffer (`dst`)
//! of a `*BigInto*` helper **only** when that operand is itself an unnamed
//! rvalue `BigInt` arithmetic expression (`ExprKind::Binary(BinOp::Arith(_,
//! Num::BigInt), ..)` or `ExprKind::Neg(Num::BigInt, ..)`). Every such child
//! returns a uniquely owned `*big.Int` allocated via `newBig()` (or mutated
//! along a single chain of `*BigInto*` calls), so named locals, parameters,
//! `once` literals (`K_...`), field reads, conditionals, and FFI return values
//! are never mutated.

use std::mem;

use flick_ir::{Arith, BinOp, Expr, ExprKind, Num};
use flick_pretty::docvec;

use super::Gen;
use super::arith::{Native, arith_name};
use super::chains::LEFT_SPINE_SPILL_DEPTH;
use super::go_type::{GoType, Typed, Want};
use super::layout::call;

/// Whether `e` directly emits a fresh, uniquely owned `*big.Int` arithmetic
/// temporary with no aliases anywhere else in the program.
pub(super) fn is_fresh_bigint_temp(e: &Expr) -> bool {
    matches!(
        &e.kind,
        ExprKind::Binary(BinOp::Arith(_, Num::BigInt), _, _) | ExprKind::Neg(Num::BigInt, _)
    )
}

impl<'a> Gen<'a> {
    pub(super) fn bigint_neg(&mut self, inner: &Expr) -> Typed<'a> {
        let a = self.a;
        let fresh = is_fresh_bigint_temp(inner);
        let v = self.expr_into(inner, Some(&GoType::Scalar(Native::BigInt)));
        let fn_name = if fresh {
            "flickrt.NegBigInto"
        } else {
            "flickrt.NegBig"
        };
        Typed {
            code: call(a, fn_name, [v.doc]).into(),
            ty: Some(GoType::Scalar(Native::BigInt)),
        }
    }

    pub(super) fn bigint_binary(&mut self, arith: Arith, lhs: &Expr, rhs: &Expr) -> Typed<'a> {
        let a = self.a;
        let mut spine = vec![(self.conv.span, arith, rhs)];
        let mut first = lhs;
        while let ExprKind::Binary(BinOp::Arith(inner, Num::BigInt), l, r) = &first.kind {
            spine.push((Some(first.span), *inner, r.as_ref()));
            first = l;
        }
        if spine.len() > LEFT_SPINE_SPILL_DEPTH {
            let gt = GoType::Scalar(Native::BigInt);
            let mut fresh_acc = is_fresh_bigint_temp(first);
            let saved_depth = mem::replace(&mut self.expr_depth, 0);
            let init = self.eval(first, Want::Exact(&gt));
            let acc = self.temp();
            self.emit(docvec![a, "var ", acc, " *big.Int = ", init.code]);
            while let Some((span, op, r)) = spine.pop() {
                self.conv.span = span;
                let fresh_r = is_fresh_bigint_temp(r);
                let rv = self.eval(r, Want::Exact(&gt));
                let suffix = if fresh_acc {
                    "BigIntoL"
                } else if fresh_r {
                    "BigIntoR"
                } else {
                    "Big"
                };
                let f = docvec![a, "flickrt.", arith_name(op), suffix];
                self.emit(docvec![
                    a,
                    acc,
                    " = ",
                    call(a, f, [a.text(acc), rv.code.doc])
                ]);
                fresh_acc = true;
            }
            self.expr_depth = saved_depth;
            return Typed {
                code: self.code(acc),
                ty: Some(gt),
            };
        }
        let fresh_l = is_fresh_bigint_temp(lhs);
        let fresh_r = is_fresh_bigint_temp(rhs);
        let operands = self.operands(lhs, rhs, Native::BigInt);
        let suffix = if fresh_l {
            "BigIntoL"
        } else if fresh_r {
            "BigIntoR"
        } else {
            "Big"
        };
        let f = docvec![a, "flickrt.", arith_name(arith), suffix];
        Typed {
            code: call(a, f, operands).into(),
            ty: Some(GoType::Scalar(Native::BigInt)),
        }
    }
}
