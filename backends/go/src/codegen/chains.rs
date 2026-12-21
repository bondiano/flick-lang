//! Deep left-nested operator and concatenation chains (`#2382`).
//!
//! Single-use `let` chains inlined in release builds produce deep left-nested
//! binary trees. Chains longer than [`LEFT_SPINE_SPILL_DEPTH`] accumulate into
//! a single typed Go local (`var t T = first; t = op(t, r1); ...`) so output
//! size and expression nesting depth stay linear and well within Go's parser
//! nesting limit while short expressions keep their exact inline layout.

use std::mem;

use flick_ir::{Arith, BinOp, Expr, ExprKind, Lit, Num};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::arith::{Native, arith_name};
use super::go_type::{GoType, Typed, Want};
use super::layout::call;

/// Left-nested binary/application spine length beyond which codegen accumulates
/// into a reusable typed local instead of nesting calls (`#2382`).
pub(super) const LEFT_SPINE_SPILL_DEPTH: usize = 8;

impl<'a> Gen<'a> {
    pub(super) fn arith_binary(
        &mut self,
        arith: Arith,
        num: Num,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Typed<'a> {
        if num == Num::BigInt {
            return self.bigint_binary(arith, lhs, rhs);
        }
        // single-use lets inlined into one expression nest operators on the
        // left as deep as the chain is long: they compile innermost first with
        // a stack of their own, in the order and under the spans recursion would
        let mut spine = vec![(self.conv.span, arith, lhs, rhs)];
        let mut first = lhs;
        while let ExprKind::Binary(BinOp::Arith(inner, m), l, r) = &first.kind
            && *m == num
        {
            spine.push((Some(first.span), *inner, l.as_ref(), r.as_ref()));
            first = l;
        }
        let gt = GoType::Scalar(Native::of_num(num));
        if spine.len() > LEFT_SPINE_SPILL_DEPTH {
            let n = Native::of_num(num);
            let a = self.a;
            let saved_depth = mem::replace(&mut self.expr_depth, 0);
            let init = self.eval(first, Want::Exact(&gt));
            let acc = self.temp();
            self.emit(docvec![a, "var ", acc, " ", n.go(), " = ", init.code]);
            while let Some((span, arith, _, rhs)) = spine.pop() {
                self.conv.span = span;
                let step = self.arith_step_doc(arith, num, a.text(acc), rhs);
                self.emit(docvec![a, acc, " = ", step]);
            }
            self.expr_depth = saved_depth;
            return Typed {
                code: self.code(acc),
                ty: Some(gt),
            };
        }
        let mut l = self.eval(first, Want::Exact(&gt));
        while let Some((span, arith, lhs, rhs)) = spine.pop() {
            self.conv.span = span;
            l = self.arith_operator(arith, num, lhs, rhs, l);
        }
        l
    }

    /// One arithmetic step `acc arith rhs` where `acc` is an already-evaluated
    /// local accumulator, so `rhs` compiles directly without rescanning the
    /// left spine.
    fn arith_step_doc(
        &mut self,
        arith: Arith,
        num: Num,
        acc_doc: Document<'a>,
        rhs: &Expr,
    ) -> Document<'a> {
        let a = self.a;
        let n = Native::of_num(num);
        if matches!(arith, Arith::Div | Arith::Rem)
            && let Some(divisor) = const_safe_int_divisor(num, rhs)
        {
            let go_op = if arith == Arith::Div { " / " } else { " % " };
            return docvec![a, "(", acc_doc, go_op, a.text(a.alloc_str(&divisor)), ")"];
        }
        let gt = GoType::Scalar(n);
        let r = self.eval(rhs, Want::Exact(&gt));
        let f = docvec![a, "flickrt.", arith_name(arith), n.name()];
        call(a, f, [acc_doc, r.code.doc])
    }

    /// The operator `lhs arith rhs`, with `lhs` compiled to `l`.
    fn arith_operator(
        &mut self,
        arith: Arith,
        num: Num,
        lhs: &Expr,
        rhs: &Expr,
        l: Typed<'a>,
    ) -> Typed<'a> {
        let a = self.a;
        let n = Native::of_num(num);
        if matches!(arith, Arith::Div | Arith::Rem)
            && let Some(divisor) = const_safe_int_divisor(num, rhs)
        {
            let go_op = if arith == Arith::Div { " / " } else { " % " };
            return Typed {
                code: docvec![
                    a,
                    "(",
                    l.code.doc,
                    go_op,
                    a.text(a.alloc_str(&divisor)),
                    ")"
                ]
                .into(),
                ty: Some(GoType::Scalar(n)),
            };
        }
        // through the runtime's functions, so that operands Go knows
        // are constants are not folded with Go's rules
        let gt = Some(GoType::Scalar(n));
        let go = self.ordered_typed(Some(l), &[lhs, rhs], &[gt.clone(), gt]);
        let f = docvec![a, "flickrt.", arith_name(arith), n.name()];
        Typed {
            code: call(a, f, [go[0].code.doc, go[1].code.doc]).into(),
            ty: Some(GoType::Scalar(n)),
        }
    }

    /// String concatenation (`++`), spilling deep left-nested chains into a
    /// single local accumulator (`#2382`).
    pub(super) fn concat_binary(&mut self, lhs: &Expr, rhs: &Expr) -> Typed<'a> {
        let a = self.a;
        let mut spine = vec![(self.conv.span, rhs)];
        let mut first = lhs;
        while let ExprKind::Binary(BinOp::Concat, l, r) = &first.kind {
            spine.push((Some(first.span), r.as_ref()));
            first = l;
        }
        if spine.len() > LEFT_SPINE_SPILL_DEPTH {
            let str_ty = Some(GoType::Scalar(Native::String));
            let all_string = self.predict_go_type(first, &[]) == str_ty
                && spine
                    .iter()
                    .all(|(_, r)| self.predict_go_type(r, &[]) == str_ty);
            let saved_depth = mem::replace(&mut self.expr_depth, 0);
            let acc = self.temp();
            let out = if all_string {
                let str_gt = GoType::Scalar(Native::String);
                let init = self.eval(first, Want::Exact(&str_gt));
                self.emit(docvec![a, "var ", acc, " string = ", init.code]);
                while let Some((span, r)) = spine.pop() {
                    self.conv.span = span;
                    let step = if let Some(int_arg) = self.show_int_arg(r) {
                        let n = self.eval(int_arg, Want::Exact(&GoType::Scalar(Native::Int)));
                        call(a, "flickrt.ConcatStringInt", [a.text(acc), n.code.doc])
                    } else {
                        let rv = self.eval(r, Want::Exact(&str_gt));
                        call(a, "flickrt.ConcatString", [a.text(acc), rv.code.doc])
                    };
                    self.emit(docvec![a, acc, " = ", step]);
                }
                Typed {
                    code: self.code(acc),
                    ty: Some(str_gt),
                }
            } else {
                let init = self.expr(first);
                self.emit(docvec![a, "var ", acc, " flickrt.Value = ", init]);
                while let Some((span, r)) = spine.pop() {
                    self.conv.span = span;
                    let rv = self.expr(r);
                    let step = call(a, "flickrt.Concat", [a.text(acc), rv.doc]);
                    self.emit(docvec![a, acc, " = ", step]);
                }
                Typed {
                    code: self.code(acc),
                    ty: None,
                }
            };
            self.expr_depth = saved_depth;
            return out;
        }
        if self.predict_go_type(lhs, &[]) == Some(GoType::Scalar(Native::String))
            && self.predict_go_type(rhs, &[]) == Some(GoType::Scalar(Native::String))
        {
            if let Some(int_arg) = self.show_int_arg(rhs) {
                let vals = self.ordered_into(
                    &[lhs, int_arg],
                    &[
                        Some(GoType::Scalar(Native::String)),
                        Some(GoType::Scalar(Native::Int)),
                    ],
                );
                return Typed {
                    code: call(a, "flickrt.ConcatStringInt", [vals[0].doc, vals[1].doc]).into(),
                    ty: Some(GoType::Scalar(Native::String)),
                };
            }
            let operands = self.operands(lhs, rhs, Native::String);
            return Typed {
                code: call(a, "flickrt.ConcatString", operands).into(),
                ty: Some(GoType::Scalar(Native::String)),
            };
        }
        let go = self.ordered(&[lhs, rhs]);
        Typed {
            code: call(a, "flickrt.Concat", [go[0].doc, go[1].doc]).into(),
            ty: None,
        }
    }

    /// List concatenation (`++`), spilling deep left-nested chains into a
    /// single local accumulator (`#2382`).
    pub(super) fn list_concat_binary(&mut self, lhs: &Expr, rhs: &Expr) -> Typed<'a> {
        let a = self.a;
        let mut spine = vec![(self.conv.span, rhs)];
        let mut first = lhs;
        while let ExprKind::Binary(BinOp::ListConcat, l, r) = &first.kind {
            spine.push((Some(first.span), r.as_ref()));
            first = l;
        }
        if spine.len() > LEFT_SPINE_SPILL_DEPTH {
            let elem = self
                .list_elem_of(lhs.ty.as_deref())
                .or_else(|| self.list_elem_of(rhs.ty.as_deref()))
                .or_else(|| self.list_elem_of(first.ty.as_deref()))
                .or_else(|| match self.predict_go_type(first, &[]) {
                    Some(GoType::List(e)) => Some(*e),
                    _ => None,
                })
                .or_else(|| {
                    spine
                        .iter()
                        .find_map(|(_, r)| match self.predict_go_type(r, &[]) {
                            Some(GoType::List(e)) => Some(*e),
                            _ => None,
                        })
                });
            let saved_depth = mem::replace(&mut self.expr_depth, 0);
            let acc = self.temp();
            let out = if let Some(elem) = elem {
                self.register_go_type(&elem);
                let list_gt = GoType::List(Box::new(elem.clone()));
                let ty_name = self.go_type_name(Some(&list_gt));
                let init = self.eval(first, Want::Exact(&list_gt));
                self.emit(docvec![a, "var ", acc, " ", ty_name, " = ", init.code]);
                while let Some((span, r)) = spine.pop() {
                    self.conv.span = span;
                    let step = if let ExprKind::List(items) = &r.kind
                        && items.len() == 1
                    {
                        let item = self.eval(&items[0], Want::Exact(&elem));
                        call(a, "flickrt.ListAppendSlice", [item.code.doc, a.text(acc)])
                    } else {
                        let rv = self.eval(r, Want::Exact(&list_gt));
                        call(a, "flickrt.ListConcatSlice", [a.text(acc), rv.code.doc])
                    };
                    self.emit(docvec![a, acc, " = ", step]);
                }
                Typed {
                    code: self.code(acc),
                    ty: Some(list_gt),
                }
            } else {
                let init = self.expr(first);
                self.emit(docvec![a, "var ", acc, " flickrt.Value = ", init]);
                while let Some((span, r)) = spine.pop() {
                    self.conv.span = span;
                    let rv = self.expr(r);
                    let step = call(a, "flickrt.ListConcat", [a.text(acc), rv.doc]);
                    self.emit(docvec![a, acc, " = ", step]);
                }
                Typed {
                    code: self.code(acc),
                    ty: None,
                }
            };
            self.expr_depth = saved_depth;
            return out;
        }
        if let Some(typed) = self.list_concat_typed(lhs, rhs) {
            return typed;
        }
        let go = self.ordered(&[lhs, rhs]);
        Typed {
            code: call(a, "flickrt.ListConcat", [go[0].doc, go[1].doc]).into(),
            ty: None,
        }
    }
}

/// Returns the typed Go divisor literal (`int32(c)`, `uint64(c)`, etc.) when
/// `rhs` is a constant integer literal safe for native Go `/` and `%`: non-zero
/// for all integer widths, and not `-1` for signed integer widths (preserving
/// `MinInt / -1` wrapping semantics and avoiding Go constant-overflow errors).
fn const_safe_int_divisor(num: Num, rhs: &Expr) -> Option<String> {
    let (neg, lit) = match &rhs.kind {
        ExprKind::Lit(l) => (false, l),
        ExprKind::Neg(n, inner) if *n == num => match &inner.kind {
            ExprKind::Lit(l) => (true, l),
            _ => return None,
        },
        _ => return None,
    };
    match (num, lit) {
        (Num::Int, Lit::Int(v)) => {
            let c = if neg { v.wrapping_neg() } else { *v };
            (c != 0 && c != -1).then(|| format!("int32({c})"))
        }
        (Num::Int8, Lit::Int8(v)) => {
            let c = if neg { v.wrapping_neg() } else { *v };
            (c != 0 && c != -1).then(|| format!("int8({c})"))
        }
        (Num::Int16, Lit::Int16(v)) => {
            let c = if neg { v.wrapping_neg() } else { *v };
            (c != 0 && c != -1).then(|| format!("int16({c})"))
        }
        (Num::Int64, Lit::Int64(v)) => {
            let c = if neg { v.wrapping_neg() } else { *v };
            (c != 0 && c != -1).then(|| format!("int64({c})"))
        }
        (Num::UInt8, Lit::UInt8(v)) if !neg => (*v != 0).then(|| format!("uint8({v})")),
        (Num::UInt16, Lit::UInt16(v)) if !neg => (*v != 0).then(|| format!("uint16({v})")),
        (Num::UInt32, Lit::UInt32(v)) if !neg => (*v != 0).then(|| format!("uint32({v})")),
        (Num::UInt64, Lit::UInt64(v)) if !neg => (*v != 0).then(|| format!("uint64({v})")),
        _ => None,
    }
}
