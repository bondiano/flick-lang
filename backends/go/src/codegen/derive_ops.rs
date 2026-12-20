//! Direct lowering of verified `Eq`, `Ord`, `Hash`, `Show`, and `Ord`
//! comparison operators over typed non-scalar `GoType` values (`Ordering`,
//! concrete `Option`, closed `Record`, closed `Adt`, and concrete `Tuple`).

use flick_ir::{BinOp, Dict, Expr, ExprKind, IrType, Lang, Stage};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::adt::{AdtOps, AdtShape};
use super::adt_derive::{
    DerivedInstances, dict_matches_adt, dict_matches_list, dict_matches_opt, dict_matches_ordering,
    dict_matches_record, dict_matches_tuple,
};
use super::arith::Native;
use super::closures::{Call, returning};
use super::go_type::{GoType, OptRepr, Typed, unfold_head};
use super::layout::{Code, call, closure};
use super::list_typed::{list_cmp_doc, list_eq_doc, list_hash_doc, list_show_doc};
use super::record::RecordShape;
use super::scalar_ops::{ScalarMethod, scalar_instance_head};
use super::slot_ops::{opt_cmp_expr, opt_hash_expr, opt_show_expr};
use super::tuple::{OrdCon, TupleShape};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum TypedTarget {
    Ordering,
    Opt(OptRepr),
    Record(RecordShape),
    Adt(AdtShape),
    Tuple(TupleShape),
    List(Box<GoType>),
}

impl TypedTarget {
    pub(super) fn to_go_type(&self) -> GoType {
        match self {
            TypedTarget::Ordering => GoType::Ordering,
            TypedTarget::Opt(r) => GoType::Opt(r.clone()),
            TypedTarget::Record(r) => GoType::Record(r.clone()),
            TypedTarget::Adt(s) => GoType::Adt(s.clone()),
            TypedTarget::Tuple(t) => GoType::Tuple(t.clone()),
            TypedTarget::List(elem) => GoType::List(elem.clone()),
        }
    }
}

/// A verified built-in/derived method or `Ord` comparison lowered directly on a `TypedTarget`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum TypedMethod {
    Eq(TypedTarget),
    Compare(TypedTarget),
    OrdCmp(TypedTarget, &'static str),
    Hash(TypedTarget),
    Show(TypedTarget),
}

impl TypedMethod {
    pub(super) fn arity(&self) -> usize {
        match self {
            TypedMethod::Eq(_) | TypedMethod::Compare(_) | TypedMethod::OrdCmp(_, _) => 2,
            TypedMethod::Hash(_) | TypedMethod::Show(_) => 1,
        }
    }

    pub(super) fn operand_go_type(&self) -> GoType {
        match self {
            TypedMethod::Eq(t)
            | TypedMethod::Compare(t)
            | TypedMethod::OrdCmp(t, _)
            | TypedMethod::Hash(t)
            | TypedMethod::Show(t) => t.to_go_type(),
        }
    }

    pub(super) fn result(&self) -> GoType {
        match self {
            TypedMethod::Eq(_) | TypedMethod::OrdCmp(_, _) => GoType::Scalar(Native::Bool),
            TypedMethod::Compare(_) => GoType::Ordering,
            TypedMethod::Hash(_) => GoType::Scalar(Native::Int),
            TypedMethod::Show(_) => GoType::Scalar(Native::String),
        }
    }
}

pub(super) fn target_of_go_type(gt: &GoType) -> Option<TypedTarget> {
    match gt {
        GoType::Ordering => Some(TypedTarget::Ordering),
        GoType::Opt(r) if !r.contains_value() => Some(TypedTarget::Opt(r.clone())),
        GoType::Record(r) if !r.contains_value() => Some(TypedTarget::Record(r.clone())),
        GoType::Adt(s) if !s.contains_value() => Some(TypedTarget::Adt(s.clone())),
        GoType::Tuple(t) if !t.contains_value() => Some(TypedTarget::Tuple(t.clone())),
        GoType::List(elem) if !elem.contains_value() => Some(TypedTarget::List(elem.clone())),
        GoType::Scalar(_)
        | GoType::Opt(_)
        | GoType::Record(_)
        | GoType::Adt(_)
        | GoType::Tuple(_)
        | GoType::List(_)
        | GoType::Fun(_) => None,
    }
}

pub(super) fn matches_target(
    dict: &Dict,
    class: Lang,
    target: &TypedTarget,
    lang: &flick_backend_support::Known<'_>,
    derived: &DerivedInstances,
) -> bool {
    match target {
        TypedTarget::Ordering => dict_matches_ordering(dict, class, lang, derived),
        TypedTarget::Opt(r) => dict_matches_opt(dict, class, r, lang, derived),
        TypedTarget::Record(r) => dict_matches_record(dict, class, r, lang, derived),
        TypedTarget::Adt(s) => dict_matches_adt(dict, class, s, lang, derived),
        TypedTarget::Tuple(t) => dict_matches_tuple(dict, class, t, lang, derived),
        TypedTarget::List(elem) => dict_matches_list(dict, class, elem, lang, derived),
    }
}

/// Whether a saturated `eq`, `compare`, or `hash` method call on `dict` at
/// concrete `call_ty` lowers directly through `TypedMethod` without a runtime
/// dictionary or specialized wrapper call.
pub(crate) fn is_native_derived_eq_ord_hash(
    dict: &Dict,
    method: &str,
    call_ty: Option<&IrType>,
    lang: &flick_backend_support::Known<'_>,
    decls: &super::go_type::TypeDecls<'_>,
    derived: &DerivedInstances,
) -> bool {
    let class = match method {
        "eq" => Lang::Eq,
        "compare" => Lang::Ord,
        "hash" => Lang::Hash,
        _ => return false,
    };
    let Some(ty) = call_ty else {
        return false;
    };
    let (params, _) = ty.fun_stages();
    let Some((first_param, _)) = params.first() else {
        return false;
    };
    let Some(gt) = GoType::of(lang, decls, Some(first_param)) else {
        return false;
    };
    let Some(target) = target_of_go_type(&gt) else {
        return false;
    };
    matches_target(dict, class, &target, lang, derived)
}

impl<'a> Gen<'a> {
    /// Recognizes a verified `Eq`/`Ord`/`Hash`/`Show` method or `Ord` comparison
    /// operator over a concrete non-scalar `GoType` operand.
    pub(super) fn typed_method_head(
        &self,
        head: &Expr,
        operand: Option<&Expr>,
        operand_ty: Option<&GoType>,
    ) -> Option<TypedMethod> {
        let derived = self.derived?;
        let lang = self.input.lang;
        let resolved_ty = if let Some(gt) = operand_ty {
            gt.clone()
        } else {
            let op = operand?;
            self.predict_go_type(op, &[])
                .or_else(|| self.go_type_of(op.ty.as_deref()))?
        };
        let target = target_of_go_type(&resolved_ty)?;
        match &head.kind {
            ExprKind::Method { dict, name, .. } => {
                let (class, method) = if name == "eq" {
                    (Lang::Eq, TypedMethod::Eq(target.clone()))
                } else if name == "compare" {
                    (Lang::Ord, TypedMethod::Compare(target.clone()))
                } else if name == "hash" {
                    (Lang::Hash, TypedMethod::Hash(target.clone()))
                } else if lang.get(Lang::ShowMethod).is_some_and(|(_, m)| m == name) {
                    (Lang::Show, TypedMethod::Show(target.clone()))
                } else {
                    return None;
                };
                matches_target(dict, class, &target, lang, derived).then_some(method)
            }
            ExprKind::Dicts(inner, dicts) if dicts.len() == 1 => {
                let ExprKind::Global { module, name, .. } = &inner.kind else {
                    return None;
                };
                let op = if lang.is(Lang::OrdLt, module, name) {
                    "< 0"
                } else if lang.is(Lang::OrdLe, module, name) {
                    "<= 0"
                } else if lang.is(Lang::OrdGt, module, name) {
                    "> 0"
                } else if lang.is(Lang::OrdGe, module, name) {
                    ">= 0"
                } else {
                    return None;
                };
                matches_target(&dicts[0], Lang::Ord, &target, lang, derived)
                    .then_some(TypedMethod::OrdCmp(target, op))
            }
            _ => None,
        }
    }

    fn register_target_ops(&mut self, target: &TypedTarget, ops: Option<AdtOps>) {
        match target {
            TypedTarget::Ordering => {}
            TypedTarget::Opt(r) => match ops {
                Some(o) => self.register_go_type_ops(&GoType::Opt(r.clone()), o),
                None => self.register_go_type(&GoType::Opt(r.clone())),
            },
            TypedTarget::Record(r) => match ops {
                Some(o) => self.register_record_ops(r, o),
                None => self.register_shape(r),
            },
            TypedTarget::Adt(s) => match ops {
                Some(o) => self.register_adt_ops(s, o),
                None => self.register_adt(s),
            },
            TypedTarget::Tuple(t) => match ops {
                Some(o) => self.register_tuple_ops(t, o),
                None => self.register_tuple(t),
            },
            TypedTarget::List(elem) => match ops {
                Some(o) => self.register_go_type_ops(elem, o),
                None => self.register_go_type(elem),
            },
        }
    }

    pub(super) fn target_cmp_doc(
        &mut self,
        target: &TypedTarget,
        lhs: Document<'a>,
        rhs: Document<'a>,
    ) -> Document<'a> {
        let a = self.a;
        self.register_target_ops(target, Some(AdtOps::ORD));
        match target {
            TypedTarget::Ordering => call(a, "flickrt.OrdOrdering", [lhs, rhs]),
            TypedTarget::Opt(r) => {
                let lhs_s = lhs.to_pretty_string(usize::MAX / 2);
                let rhs_s = rhs.to_pretty_string(usize::MAX / 2);
                a.text(a.alloc_str(&opt_cmp_expr(&lhs_s, &rhs_s, r)))
            }
            TypedTarget::Record(r) => call(a, a.alloc_str(&r.cmp_fn()), [lhs, rhs]),
            TypedTarget::Adt(s) => call(a, a.alloc_str(&s.cmp_fn()), [lhs, rhs]),
            TypedTarget::Tuple(t) => call(a, a.alloc_str(&t.cmp_fn()), [lhs, rhs]),
            TypedTarget::List(elem) => list_cmp_doc(self, lhs, rhs, elem).doc,
        }
    }

    pub(super) fn typed_method_call(
        &mut self,
        method: &TypedMethod,
        all: &[Code<'a>],
    ) -> Typed<'a> {
        let a = self.a;
        let code = match method {
            TypedMethod::Eq(target) => {
                self.register_target_ops(target, None);
                match target {
                    TypedTarget::Ordering => {
                        docvec![a, "(", all[0].doc, " == ", all[1].doc, ")"].into()
                    }
                    TypedTarget::Opt(r) => r.eq_doc(a, all[0].doc, all[1].doc).into(),
                    TypedTarget::Record(r) => r.eq_doc(a, all[0].doc, all[1].doc).into(),
                    TypedTarget::Adt(s) => s.eq_doc(a, all[0].doc, all[1].doc).into(),
                    TypedTarget::Tuple(t) => t.eq_doc(a, all[0].doc, all[1].doc).into(),
                    TypedTarget::List(elem) => list_eq_doc(self, all[0].doc, all[1].doc, elem),
                }
            }
            TypedMethod::Compare(target) => {
                Code::call(self.target_cmp_doc(target, all[0].doc, all[1].doc))
            }
            TypedMethod::OrdCmp(TypedTarget::Ordering, op) => {
                let go_op = op.trim_end_matches(" 0");
                docvec![a, "(", all[0].doc, " ", go_op, " ", all[1].doc, ")"].into()
            }
            TypedMethod::OrdCmp(target, op) => {
                let c = self.target_cmp_doc(target, all[0].doc, all[1].doc);
                docvec![a, "(", c, " ", *op, ")"].into()
            }
            TypedMethod::Hash(target) => {
                self.register_target_ops(target, Some(AdtOps::HASH));
                match target {
                    TypedTarget::Ordering => {
                        Code::call(call(a, "flickrt.HashOrdering", [all[0].doc]))
                    }
                    TypedTarget::Opt(r) => {
                        let arg = all[0].doc.to_pretty_string(usize::MAX / 2);
                        Code::call(a.text(a.alloc_str(&opt_hash_expr(&arg, r))))
                    }
                    TypedTarget::Record(r) => {
                        Code::call(call(a, a.alloc_str(&r.hash_fn()), [all[0].doc]))
                    }
                    TypedTarget::Adt(s) => {
                        Code::call(call(a, a.alloc_str(&s.hash_fn()), [all[0].doc]))
                    }
                    TypedTarget::Tuple(t) => {
                        Code::call(call(a, a.alloc_str(&t.hash_fn()), [all[0].doc]))
                    }
                    TypedTarget::List(elem) => list_hash_doc(self, all[0].doc, elem),
                }
            }
            TypedMethod::Show(target) => {
                self.register_target_ops(target, Some(AdtOps::SHOW));
                match target {
                    TypedTarget::Ordering => {
                        Code::call(call(a, "flickrt.ShowOrdering", [all[0].doc]))
                    }
                    TypedTarget::Opt(r) => {
                        let arg = all[0].doc.to_pretty_string(usize::MAX / 2);
                        Code::call(a.text(a.alloc_str(&opt_show_expr(&arg, r))))
                    }
                    TypedTarget::Record(r) => {
                        Code::call(call(a, a.alloc_str(&r.show_fn()), [all[0].doc]))
                    }
                    TypedTarget::Adt(s) => {
                        Code::call(call(a, a.alloc_str(&s.show_fn()), [all[0].doc]))
                    }
                    TypedTarget::Tuple(t) => {
                        Code::call(call(a, a.alloc_str(&t.show_fn()), [all[0].doc]))
                    }
                    TypedTarget::List(elem) => list_show_doc(self, all[0].doc, elem),
                }
            }
        };
        Typed {
            code,
            ty: Some(method.result()),
        }
    }

    pub(super) fn compared_ordering(&self, lhs: &Expr, rhs: &Expr) -> bool {
        let is_ord = |e: &Expr| {
            self.predict_go_type(e, &[]) == Some(GoType::Ordering)
                || self.go_type_of(e.ty.as_deref()) == Some(GoType::Ordering)
        };
        is_ord(lhs) && is_ord(rhs)
    }

    fn expr_ord_con(&self, e: &Expr) -> Option<OrdCon> {
        match &e.kind {
            ExprKind::Con(c) => self.ord_con(c),
            _ => None,
        }
    }

    pub(super) fn compare_ordering(&mut self, is_neq: bool, lhs: &Expr, rhs: &Expr) -> Typed<'a> {
        let a = self.a;
        let pair = self
            .expr_ord_con(rhs)
            .map(|oc| (lhs, oc))
            .or_else(|| self.expr_ord_con(lhs).map(|oc| (rhs, oc)));
        if let Some((cmp_expr, oc)) = pair
            && !matches!(
                cmp_expr.kind,
                ExprKind::App {
                    arg_first: true,
                    ..
                }
            )
        {
            let (head, args) = cmp_expr.spine();
            if args.len() == 2
                && args.iter().all(|(_, s)| *s == Stage::Pure)
                && let Some(ScalarMethod::Compare(n)) = self.scalar_method_head(head)
                && matches!(
                    n,
                    Native::Int
                        | Native::Int8
                        | Native::Int16
                        | Native::Int64
                        | Native::UInt8
                        | Native::UInt16
                        | Native::UInt32
                        | Native::UInt64
                )
            {
                let go_op = match (is_neq, oc) {
                    (false, OrdCon::Lt) => " < ",
                    (true, OrdCon::Lt) => " >= ",
                    (false, OrdCon::Eq) => " == ",
                    (true, OrdCon::Eq) => " != ",
                    (false, OrdCon::Gt) => " > ",
                    (true, OrdCon::Gt) => " <= ",
                };
                let operands = self.operands(args[0].0, args[1].0, n);
                return Typed {
                    code: docvec![a, "(", operands[0], go_op, operands[1], ")"].into(),
                    ty: Some(GoType::Scalar(Native::Bool)),
                };
            }
        }
        let go = self.ordered_into(
            &[lhs, rhs],
            &[Some(GoType::Ordering), Some(GoType::Ordering)],
        );
        let cmp = if is_neq { " != " } else { " == " };
        Typed {
            code: docvec![a, "(", go[0].doc, cmp, go[1].doc, ")"].into(),
            ty: Some(GoType::Scalar(Native::Bool)),
        }
    }

    pub(super) fn compared_tuple(&self, lhs: &Expr, rhs: &Expr) -> Option<TupleShape> {
        let known = |e: &Expr| match self.predict_go_type(e, &[]) {
            Some(GoType::Tuple(s)) => Some(s),
            _ => self.tuple_shape_of(e.ty.as_deref()),
        };
        known(lhs).filter(|s| known(rhs).as_ref() == Some(s))
    }

    pub(super) fn compare_tuple(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        shape: &TupleShape,
    ) -> Typed<'a> {
        let a = self.a;
        self.register_tuple(shape);
        let want = Some(GoType::Tuple(shape.clone()));
        let go = self.ordered_into(&[lhs, rhs], &[want.clone(), want]);
        let eq = shape.eq_doc(a, go[0].doc, go[1].doc);
        let doc = if op == BinOp::NotEq {
            docvec![a, "!", eq]
        } else {
            eq
        };
        Typed {
            code: doc.into(),
            ty: Some(GoType::Scalar(Native::Bool)),
        }
    }

    pub(super) fn try_list_sort_call(
        &mut self,
        dict: &Dict,
        first_arg: Option<&Expr>,
        e_ty: Option<&IrType>,
    ) -> Option<Call<'a>> {
        let a = self.a;
        let lang = self.input.lang;
        if let Some((class, n)) = scalar_instance_head(dict, lang)
            && lang.get(Lang::Ord).is_some_and(|(_, c)| c == class)
        {
            let ua = n.unbox(a, a.text("a"));
            let ub = n.unbox(a, a.text("b"));
            let body = if matches!(
                n,
                Native::Float | Native::Float32 | Native::String | Native::Bool | Native::BigInt
            ) {
                let c = call(a, docvec![a, "flickrt.Ord", n.name()], [ua, ub]);
                docvec![a, "(", c, " < 0)"]
            } else {
                docvec![a, "(", ua, " < ", ub, ")"]
            };
            let less = closure(a, "func(a, b flickrt.Value) bool", returning(a, body));
            return Some(Box::new(move |_, args: &[Code<'a>]| {
                Code::call(call(a, "flickrt.ListSortLess", [args[0].doc, less]))
            }));
        }
        let decls = self.decls?;
        let derived = self.derived?;
        let list_ty = first_arg.and_then(|x| x.ty.as_deref()).or(e_ty)?;
        let unfolded = unfold_head(decls, list_ty).ok()?;
        let IrType::Named { module, name, args } = &*unfolded else {
            return None;
        };
        if !lang.is(Lang::List, module, name) || args.len() != 1 {
            return None;
        }
        let elem_gt = GoType::of(lang, decls, Some(&args[0]))?;
        let target = target_of_go_type(&elem_gt)?;
        if !matches_target(dict, Lang::Ord, &target, lang, derived) {
            return None;
        }
        self.register_go_type(&elem_gt);
        let ua = elem_gt.unbox_doc(a, a.text("a"));
        let ub = elem_gt.unbox_doc(a, a.text("b"));
        let body = if target == TypedTarget::Ordering {
            docvec![a, "(", ua, " < ", ub, ")"]
        } else {
            let c = self.target_cmp_doc(&target, ua, ub);
            docvec![a, "(", c, " < 0)"]
        };
        let less = closure(a, "func(a, b flickrt.Value) bool", returning(a, body));
        Some(Box::new(move |_, args: &[Code<'a>]| {
            Code::call(call(a, "flickrt.ListSortLess", [args[0].doc, less]))
        }))
    }
}
