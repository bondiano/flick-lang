//! Allocation-free element-wise lowering for `==`, `!=`, `compare`, and `Ord`
//! comparisons between fixed-length list literals (`[l0, ...]`, `[r0, ...]`).
//!
//! Element evaluation order is preserved strictly left-to-right (all LHS
//! elements, then all RHS elements) before any short-circuiting comparison.

use std::cmp::Ordering;

use flick_ir::{BinOp, Expr, ExprKind};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::adt::AdtOps;
use super::arith::Native;
use super::derive_ops::{TypedMethod, TypedTarget};
use super::go_type::{GoType, OptCon, Typed, Want};
use super::layout::{Code, block, call, conjunction, statement};
use super::list_typed::{list_cmp_doc, list_eq_doc};
use super::scalar_ops::ScalarMethod;
use super::slot_ops::opt_cmp_expr;

/// Largest list literal length lowered inline without allocating a Go slice.
const MAX_INLINE_LIST_LIT_CMP: usize = 16;

impl<'a> Gen<'a> {
    /// Lowers `==` / `!=` between two fixed-length list literals directly into
    /// element-wise comparisons without allocating Go slices.
    pub(super) fn try_list_lit_eq(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Option<Typed<'a>> {
        let elem = self.compared_list(lhs, rhs).or_else(|| {
            self.list_elem_go_type(lhs.ty.as_deref())
                .filter(|gt| self.list_elem_go_type(rhs.ty.as_deref()).as_ref() == Some(gt))
        });
        self.try_list_lit_eq_typed(op, lhs, rhs, elem.as_ref())
    }

    /// Lowers `==` / `!=` between two fixed-length list literals with a known
    /// optional element `GoType` (`None` compares elements as `flickrt.Value`).
    pub(super) fn try_list_lit_eq_typed(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        elem: Option<&GoType>,
    ) -> Option<Typed<'a>> {
        let (ExprKind::List(l_items), ExprKind::List(r_items)) = (&lhs.kind, &rhs.kind) else {
            return None;
        };
        if l_items.len() > MAX_INLINE_LIST_LIT_CMP || r_items.len() > MAX_INLINE_LIST_LIT_CMP {
            return None;
        }
        let a = self.a;
        let is_neq = op == BinOp::NotEq;
        if l_items.len() != r_items.len() {
            for item in l_items.iter().chain(r_items) {
                self.discard(item);
            }
            return Some(Typed {
                code: self.code(if is_neq { "true" } else { "false" }),
                ty: Some(GoType::Scalar(Native::Bool)),
            });
        }
        if l_items.is_empty() {
            return Some(Typed {
                code: self.code(if is_neq { "false" } else { "true" }),
                ty: Some(GoType::Scalar(Native::Bool)),
            });
        }
        if let Some(gt) = elem {
            self.register_go_type(gt);
        }
        if l_items.len() == 1 {
            let want = elem.cloned();
            let go = self.ordered_into(&[&l_items[0], &r_items[0]], &[want.clone(), want]);
            let eq = self.elem_eq_doc(go[0].doc, go[1].doc, elem);
            let doc = if is_neq { docvec![a, "!", eq] } else { eq };
            return Some(Typed {
                code: doc.into(),
                ty: Some(GoType::Scalar(Native::Bool)),
            });
        }
        let l_vals = self.eval_spill_list_items(l_items, elem);
        let r_vals = self.eval_spill_list_items(r_items, elem);
        let conds: Vec<Document<'a>> = l_vals
            .into_iter()
            .zip(r_vals)
            .map(|(l, r)| self.elem_eq_doc(l, r, elem))
            .collect();
        let joined = conjunction(a, conds);
        let doc = if is_neq {
            docvec![a, "!(", joined, ")"]
        } else {
            docvec![a, "(", joined, ")"]
        };
        Some(Typed {
            code: doc.into(),
            ty: Some(GoType::Scalar(Native::Bool)),
        })
    }

    /// Lowers verified `TypedMethod` list `eq`, `compare`, or `Ord` comparison
    /// operators between two fixed-length list literals without allocating slices.
    pub(super) fn try_typed_list_lit_method(
        &mut self,
        method: &TypedMethod,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Option<Typed<'a>> {
        match method {
            TypedMethod::Eq(TypedTarget::List(elem)) => {
                self.try_list_lit_eq_typed(BinOp::Eq, lhs, rhs, Some(elem))
            }
            TypedMethod::Compare(TypedTarget::List(elem)) => self.try_list_lit_cmp(lhs, rhs, elem),
            TypedMethod::OrdCmp(TypedTarget::List(elem), op) => {
                let ord = self.try_list_lit_cmp(lhs, rhs, elem)?;
                let a = self.a;
                Some(Typed {
                    code: docvec![a, "(", ord.code.doc, " ", *op, ")"].into(),
                    ty: Some(GoType::Scalar(Native::Bool)),
                })
            }
            _ => None,
        }
    }

    /// Lowers canonical `compare` between two fixed-length list literals with
    /// element type `elem` into short-circuiting element-wise `int8` comparisons.
    pub(super) fn try_list_lit_cmp(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        elem: &GoType,
    ) -> Option<Typed<'a>> {
        if elem.contains_value() {
            return None;
        }
        let (ExprKind::List(l_items), ExprKind::List(r_items)) = (&lhs.kind, &rhs.kind) else {
            return None;
        };
        if l_items.len() > MAX_INLINE_LIST_LIT_CMP || r_items.len() > MAX_INLINE_LIST_LIT_CMP {
            return None;
        }
        let a = self.a;
        let common = l_items.len().min(r_items.len());
        let len_tie = match l_items.len().cmp(&r_items.len()) {
            Ordering::Less => Some("int8(-1)"),
            Ordering::Equal => None,
            Ordering::Greater => Some("int8(1)"),
        };
        if common == 0 {
            for item in l_items.iter().chain(r_items) {
                self.discard(item);
            }
            return Some(Typed {
                code: self.code(len_tie.unwrap_or("int8(0)")),
                ty: Some(GoType::Ordering),
            });
        }
        self.register_go_type_ops(elem, AdtOps::ORD);
        if l_items.len() == 1 && r_items.len() == 1 {
            let want = Some(elem.clone());
            let go = self.ordered_into(&[&l_items[0], &r_items[0]], &[want.clone(), want]);
            let cmp = self.elem_cmp_doc(go[0].doc, go[1].doc, elem);
            return Some(Typed {
                code: Code::call(cmp),
                ty: Some(GoType::Ordering),
            });
        }
        let l_vals = self.eval_spill_list_items(&l_items[..common], Some(elem));
        for extra in &l_items[common..] {
            self.discard(extra);
        }
        let r_vals = self.eval_spill_list_items(&r_items[..common], Some(elem));
        for extra in &r_items[common..] {
            self.discard(extra);
        }
        let t_ord = self.temp();
        let first_cmp = self.elem_cmp_doc(l_vals[0], r_vals[0], elem);
        self.emit(docvec![a, "var ", t_ord, " int8 = ", first_cmp]);
        self.emit_guard(t_ord);
        for (l, r) in l_vals[1..].iter().zip(&r_vals[1..]) {
            let step = self.elem_cmp_doc(*l, *r, elem);
            let assign = statement(a, docvec![a, t_ord, " = ", step]);
            self.emit(docvec![a, "if ", t_ord, " == 0 ", block(a, [assign])]);
        }
        if let Some(tie) = len_tie {
            let assign = statement(a, docvec![a, t_ord, " = ", tie]);
            self.emit(docvec![a, "if ", t_ord, " == 0 ", block(a, [assign])]);
        }
        Some(Typed {
            code: self.code(t_ord),
            ty: Some(GoType::Ordering),
        })
    }

    fn eval_spill_list_items(
        &mut self,
        items: &[Expr],
        elem: Option<&GoType>,
    ) -> Vec<Document<'a>> {
        let mut out = Vec::with_capacity(items.len());
        for item in items {
            let v = self.eval(item, Want::of(elem));
            let is_const_none =
                matches!(&item.kind, ExprKind::Con(c) if self.opt_con(c) == Some(OptCon::None));
            let code = if is_const_none {
                v.code
            } else {
                self.spill_typed(v).code
            };
            out.push(code.doc);
        }
        out
    }

    fn elem_eq_doc(
        &mut self,
        lhs: Document<'a>,
        rhs: Document<'a>,
        elem: Option<&GoType>,
    ) -> Document<'a> {
        let a = self.a;
        match elem {
            Some(GoType::Scalar(n)) => {
                self.scalar_method_call(ScalarMethod::Eq(*n), &[lhs.into(), rhs.into()])
                    .code
                    .doc
            }
            Some(GoType::Ordering) => docvec![a, "(", lhs, " == ", rhs, ")"],
            Some(GoType::Opt(repr)) => repr.eq_doc(a, lhs, rhs),
            Some(GoType::Record(r)) => r.eq_doc(a, lhs, rhs),
            Some(GoType::Adt(s)) => s.eq_doc(a, lhs, rhs),
            Some(GoType::Tuple(t)) => t.eq_doc(a, lhs, rhs),
            Some(GoType::List(inner)) => list_eq_doc(self, lhs, rhs, inner).doc,
            None | Some(GoType::Fun(_)) => call(a, "flickrt.Equals", [lhs, rhs]),
        }
    }

    fn elem_cmp_doc(
        &mut self,
        lhs: Document<'a>,
        rhs: Document<'a>,
        elem: &GoType,
    ) -> Document<'a> {
        let a = self.a;
        match elem {
            GoType::Scalar(n) => call(a, docvec![a, "flickrt.Ord", n.name()], [lhs, rhs]),
            GoType::Ordering => call(a, "flickrt.OrdOrdering", [lhs, rhs]),
            GoType::Opt(repr) => {
                let ls = lhs.to_pretty_string(usize::MAX / 2);
                let rs = rhs.to_pretty_string(usize::MAX / 2);
                a.text(a.alloc_str(&opt_cmp_expr(&ls, &rs, repr)))
            }
            GoType::Record(r) => call(a, a.alloc_str(&r.cmp_fn()), [lhs, rhs]),
            GoType::Adt(s) => call(a, a.alloc_str(&s.cmp_fn()), [lhs, rhs]),
            GoType::Tuple(t) => call(a, a.alloc_str(&t.cmp_fn()), [lhs, rhs]),
            GoType::List(inner) => list_cmp_doc(self, lhs, rhs, inner).doc,
            GoType::Fun(_) => unreachable!("functions do not have Ord"),
        }
    }
}
