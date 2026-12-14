//! Layout, boundary boxing/unboxing, and structural operations for typed Go
//! slices `[]T` (`GoType::List`).

use flick_backend_support::Known;
use flick_ir::{BinOp, Expr, ExprKind, IrType, Lang};
use flick_pretty::{Document, DocumentArena, docvec};

use super::Gen;
use super::adt::AdtOps;
use super::arith::Native;
use super::go_type::{
    GoType, MAX_LAYOUT_DEPTH, OptPayload, OptRepr, TypeDecls, Typed, unfold_head,
};
use super::layout::{Code, call};
use super::slot_opt_ops::{
    opt_box_expr, opt_cmp_expr, opt_eq_expr, opt_equal_with_expr, opt_hash_expr, opt_show_expr,
    opt_unbox_expr,
};

pub(super) fn list_of_depth(
    lang: &Known,
    decls: &TypeDecls,
    ty: &IrType,
    depth: usize,
) -> Option<GoType> {
    if depth >= MAX_LAYOUT_DEPTH {
        return None;
    }
    let unfolded = unfold_head(decls, ty).ok()?;
    let IrType::Named { module, name, args } = &*unfolded else {
        return None;
    };
    if !lang.is(Lang::List, module, name) || args.len() != 1 {
        return None;
    }
    let elem = GoType::of_depth(lang, decls, Some(&args[0]), depth + 1)?;
    Some(GoType::List(Box::new(elem)))
}

pub(super) fn list_box_expr(expr: &str, elem: &GoType) -> String {
    match elem {
        GoType::Scalar(Native::Int) => format!("flickrt.BoxListInt({expr})"),
        GoType::Scalar(Native::Float) => format!("flickrt.BoxListFloat({expr})"),
        GoType::Scalar(Native::Bool) => format!("flickrt.BoxListBool({expr})"),
        GoType::Scalar(Native::String) => format!("flickrt.BoxListString({expr})"),
        GoType::Scalar(_) | GoType::Record(_) => format!("flickrt.BoxListDirect({expr})"),
        GoType::Ordering => format!("flickrt.BoxListOrdering({expr})"),
        GoType::Adt(a) => format!("flickrt.ListFromGo({expr}, {})", a.box_fn()),
        GoType::Tuple(t) => format!("flickrt.ListFromGo({expr}, {})", t.box_fn()),
        GoType::Opt(repr) => {
            let ty = repr.go_type();
            let body = opt_box_expr("v", repr);
            format!("flickrt.ListFromGo({expr}, func(v {ty}) flickrt.Value {{ return {body} }})")
        }
        GoType::List(inner) => {
            let ty = elem.go_type();
            let body = list_box_expr("v", inner);
            format!("flickrt.ListFromGo({expr}, func(v {ty}) flickrt.Value {{ return {body} }})")
        }
    }
}

pub(super) fn list_unbox_expr(expr: &str, elem: &GoType, nil_safe: bool) -> String {
    let helper = if nil_safe {
        "flickrt.FieldListToGo"
    } else {
        "flickrt.ListToGo"
    };
    match elem {
        GoType::Scalar(Native::Int) => {
            if nil_safe {
                format!("flickrt.FieldListInt({expr})")
            } else {
                format!("flickrt.AsListInt({expr})")
            }
        }
        GoType::Scalar(Native::Float) => {
            if nil_safe {
                format!("flickrt.FieldListFloat({expr})")
            } else {
                format!("flickrt.AsListFloat({expr})")
            }
        }
        GoType::Scalar(Native::Bool) => {
            if nil_safe {
                format!("flickrt.FieldListBool({expr})")
            } else {
                format!("flickrt.AsListBool({expr})")
            }
        }
        GoType::Scalar(Native::String) => {
            if nil_safe {
                format!("flickrt.FieldListString({expr})")
            } else {
                format!("flickrt.AsListString({expr})")
            }
        }
        GoType::Scalar(n) => {
            if nil_safe {
                format!("flickrt.FieldListCast[{}]({expr})", n.go())
            } else {
                format!("flickrt.AsListCast[{}]({expr})", n.go())
            }
        }
        GoType::Ordering => {
            if nil_safe {
                format!("flickrt.FieldListOrdering({expr})")
            } else {
                format!("flickrt.AsListOrdering({expr})")
            }
        }
        GoType::Record(r) => format!("{helper}({expr}, {})", r.unbox_fn()),
        GoType::Adt(a) => format!("{helper}({expr}, {})", a.unbox_fn()),
        GoType::Tuple(t) => format!("{helper}({expr}, {})", t.unbox_fn()),
        GoType::Opt(repr) => {
            let ty = repr.go_type();
            let body = opt_unbox_expr("v", repr);
            format!("{helper}({expr}, func(v flickrt.Value) {ty} {{ return {body} }})")
        }
        GoType::List(inner) => {
            let ty = elem.go_type();
            let body = list_unbox_expr("v", inner, false);
            format!("{helper}({expr}, func(v flickrt.Value) {ty} {{ return {body} }})")
        }
    }
}

pub(super) fn list_eq_expr(lhs: &str, rhs: &str, elem: &GoType) -> String {
    if elem.is_go_comparable() {
        return format!("flickrt.EqListComparable({lhs}, {rhs})");
    }
    let fn_expr = elem_eq_fn_expr(elem);
    format!("flickrt.EqList({lhs}, {rhs}, {fn_expr})")
}

pub(super) fn list_equal_with_expr(lhs: &str, rhs: &str, elem: &GoType) -> String {
    if elem.is_go_comparable() {
        return format!("flickrt.EqListComparable({lhs}, {rhs})");
    }
    let ty = elem.go_type();
    let body = elem_equal_with_body("x", "y", elem);
    format!(
        "flickrt.EqualWithList({lhs}, {rhs}, strictZero, func(x, y {ty}, strictZero bool) bool {{ return {body} }})"
    )
}

pub(super) fn list_cmp_expr(lhs: &str, rhs: &str, elem: &GoType) -> String {
    let fn_expr = elem_cmp_fn_expr(elem);
    format!("flickrt.CmpList({lhs}, {rhs}, {fn_expr})")
}

pub(super) fn list_hash_expr(expr: &str, elem: &GoType) -> String {
    let fn_expr = elem_hash_fn_expr(elem);
    format!("flickrt.HashList({expr}, {fn_expr})")
}

pub(super) fn list_show_expr(expr: &str, elem: &GoType) -> String {
    let fn_expr = elem_show_fn_expr(elem);
    format!("flickrt.ShowList({expr}, {fn_expr})")
}

pub(super) fn elem_eq_fn_expr(elem: &GoType) -> String {
    match elem {
        GoType::Scalar(Native::Float) => "flickrt.EqFloat".to_owned(),
        GoType::Scalar(Native::Float32) => "flickrt.EqFloat32".to_owned(),
        GoType::Scalar(Native::BigInt) => "flickrt.EqBigInt".to_owned(),
        GoType::Record(r) if !r.is_go_comparable() => r.eq_fn(),
        GoType::Adt(a) if !a.is_go_comparable() => a.eq_fn(),
        GoType::Tuple(t) if !t.is_go_comparable() => t.eq_fn(),
        GoType::Scalar(_)
        | GoType::Ordering
        | GoType::Record(_)
        | GoType::Adt(_)
        | GoType::Tuple(_) => {
            let ty = elem.go_type();
            format!("func(a, b {ty}) bool {{ return a == b }}")
        }
        GoType::Opt(repr) => {
            let ty = repr.go_type();
            let body = opt_eq_expr("a", "b", repr);
            format!("func(a, b {ty}) bool {{ return {body} }}")
        }
        GoType::List(inner) => {
            let ty = elem.go_type();
            let body = list_eq_expr("a", "b", inner);
            format!("func(a, b {ty}) bool {{ return {body} }}")
        }
    }
}

fn elem_equal_with_body(lhs: &str, rhs: &str, elem: &GoType) -> String {
    match elem {
        GoType::Scalar(Native::Float) => format!("flickrt.EqualFloat({lhs}, {rhs}, strictZero)"),
        GoType::Scalar(Native::Float32) => {
            format!("flickrt.EqualFloat32({lhs}, {rhs}, strictZero)")
        }
        GoType::Scalar(Native::BigInt) => format!("flickrt.EqBigInt({lhs}, {rhs})"),
        GoType::Scalar(_) | GoType::Ordering => format!("{lhs} == {rhs}"),
        GoType::Record(r) => {
            if r.is_go_comparable() {
                format!("{lhs} == {rhs}")
            } else {
                format!("flickrt.EqualWith({lhs}, {rhs}, strictZero)")
            }
        }
        GoType::Adt(a) => {
            if a.is_go_comparable() {
                format!("{lhs} == {rhs}")
            } else {
                format!("{}({lhs}, {rhs}, strictZero)", a.equal_with_fn())
            }
        }
        GoType::Tuple(t) => {
            if t.is_go_comparable() {
                format!("{lhs} == {rhs}")
            } else {
                format!("{}({lhs}, {rhs}, strictZero)", t.equal_with_fn())
            }
        }
        GoType::Opt(repr) => opt_equal_with_expr(lhs, rhs, repr),
        GoType::List(inner) => list_equal_with_expr(lhs, rhs, inner),
    }
}

pub(super) fn elem_cmp_fn_expr(elem: &GoType) -> String {
    match elem {
        GoType::Scalar(n) => format!("flickrt.Ord{}", n.name()),
        GoType::Ordering => "flickrt.OrdOrdering".to_owned(),
        GoType::Record(r) => r.cmp_fn(),
        GoType::Adt(a) => a.cmp_fn(),
        GoType::Tuple(t) => t.cmp_fn(),
        GoType::Opt(repr) => {
            let ty = repr.go_type();
            let body = opt_cmp_expr("a", "b", repr);
            format!("func(a, b {ty}) int8 {{ return {body} }}")
        }
        GoType::List(inner) => {
            let ty = elem.go_type();
            let body = list_cmp_expr("a", "b", inner);
            format!("func(a, b {ty}) int8 {{ return {body} }}")
        }
    }
}

pub(super) fn elem_hash_fn_expr(elem: &GoType) -> String {
    match elem {
        GoType::Scalar(n) => format!("flickrt.Hash{}", n.name()),
        GoType::Ordering => "flickrt.HashOrdering".to_owned(),
        GoType::Record(r) => r.hash_fn(),
        GoType::Adt(a) => a.hash_fn(),
        GoType::Tuple(t) => t.hash_fn(),
        GoType::Opt(repr) => {
            let ty = repr.go_type();
            let body = opt_hash_expr("x", repr);
            format!("func(x {ty}) int32 {{ return {body} }}")
        }
        GoType::List(inner) => {
            let ty = elem.go_type();
            let body = list_hash_expr("x", inner);
            format!("func(x {ty}) int32 {{ return {body} }}")
        }
    }
}

pub(super) fn elem_show_fn_expr(elem: &GoType) -> String {
    match elem {
        GoType::Scalar(n) => format!("flickrt.Show{}", n.name()),
        GoType::Ordering => "flickrt.ShowOrdering".to_owned(),
        GoType::Record(r) => r.show_fn(),
        GoType::Adt(a) => a.show_fn(),
        GoType::Tuple(t) => t.show_fn(),
        GoType::Opt(repr) => {
            let ty = repr.go_type();
            let body = opt_show_expr("x", repr);
            format!("func(x {ty}) string {{ return {body} }}")
        }
        GoType::List(inner) => {
            let ty = elem.go_type();
            let body = list_show_expr("x", inner);
            format!("func(x {ty}) string {{ return {body} }}")
        }
    }
}

pub(super) fn list_box_doc<'a>(
    a: &'a DocumentArena<'a>,
    doc: Document<'a>,
    elem: &GoType,
) -> Code<'a> {
    match elem {
        GoType::Scalar(Native::Int) => Code::call(call(a, "flickrt.BoxListInt", [doc])),
        GoType::Scalar(Native::Float) => Code::call(call(a, "flickrt.BoxListFloat", [doc])),
        GoType::Scalar(Native::Bool) => Code::call(call(a, "flickrt.BoxListBool", [doc])),
        GoType::Scalar(Native::String) => Code::call(call(a, "flickrt.BoxListString", [doc])),
        GoType::Scalar(_) | GoType::Record(_) => {
            Code::call(call(a, "flickrt.BoxListDirect", [doc]))
        }
        GoType::Ordering => Code::call(call(a, "flickrt.BoxListOrdering", [doc])),
        GoType::Adt(s) => Code::call(call(
            a,
            "flickrt.ListFromGo",
            [doc, a.text(a.alloc_str(&s.box_fn()))],
        )),
        GoType::Tuple(t) => Code::call(call(
            a,
            "flickrt.ListFromGo",
            [doc, a.text(a.alloc_str(&t.box_fn()))],
        )),
        GoType::Opt(repr) => {
            let fn_s = format!(
                "func(v {}) flickrt.Value {{ return {} }}",
                repr.go_type(),
                opt_box_expr("v", repr)
            );
            Code::call(call(
                a,
                "flickrt.ListFromGo",
                [doc, a.text(a.alloc_str(&fn_s))],
            ))
        }
        GoType::List(inner) => {
            let fn_s = format!(
                "func(v {}) flickrt.Value {{ return {} }}",
                elem.go_type(),
                list_box_expr("v", inner)
            );
            Code::call(call(
                a,
                "flickrt.ListFromGo",
                [doc, a.text(a.alloc_str(&fn_s))],
            ))
        }
    }
}

pub(super) fn list_unbox_doc<'a>(
    a: &'a DocumentArena<'a>,
    doc: Document<'a>,
    elem: &GoType,
) -> Code<'a> {
    match elem {
        GoType::Scalar(Native::Int) => Code::call(call(a, "flickrt.AsListInt", [doc])),
        GoType::Scalar(Native::Float) => Code::call(call(a, "flickrt.AsListFloat", [doc])),
        GoType::Scalar(Native::Bool) => Code::call(call(a, "flickrt.AsListBool", [doc])),
        GoType::Scalar(Native::String) => Code::call(call(a, "flickrt.AsListString", [doc])),
        GoType::Scalar(n) => {
            let fn_name = a.alloc_str(&format!("flickrt.AsListCast[{}]", n.go()));
            Code::call(call(a, fn_name, [doc]))
        }
        GoType::Ordering => Code::call(call(a, "flickrt.AsListOrdering", [doc])),
        GoType::Record(r) => Code::call(call(
            a,
            "flickrt.ListToGo",
            [doc, a.text(a.alloc_str(&r.unbox_fn()))],
        )),
        GoType::Adt(s) => Code::call(call(
            a,
            "flickrt.ListToGo",
            [doc, a.text(a.alloc_str(&s.unbox_fn()))],
        )),
        GoType::Tuple(t) => Code::call(call(
            a,
            "flickrt.ListToGo",
            [doc, a.text(a.alloc_str(&t.unbox_fn()))],
        )),
        GoType::Opt(repr) => {
            let fn_s = format!(
                "func(v flickrt.Value) {} {{ return {} }}",
                repr.go_type(),
                opt_unbox_expr("v", repr)
            );
            Code::call(call(
                a,
                "flickrt.ListToGo",
                [doc, a.text(a.alloc_str(&fn_s))],
            ))
        }
        GoType::List(inner) => {
            let fn_s = format!(
                "func(v flickrt.Value) {} {{ return {} }}",
                elem.go_type(),
                list_unbox_expr("v", inner, false)
            );
            Code::call(call(
                a,
                "flickrt.ListToGo",
                [doc, a.text(a.alloc_str(&fn_s))],
            ))
        }
    }
}

pub(super) fn list_eq_doc<'a>(
    g: &mut Gen<'a>,
    lhs: Document<'a>,
    rhs: Document<'a>,
    elem: &GoType,
) -> Code<'a> {
    g.register_go_type(elem);
    let a = g.a;
    if elem.is_go_comparable() {
        return Code::call(call(a, "flickrt.EqListComparable", [lhs, rhs]));
    }
    if elem.contains_value() {
        let bl = list_box_doc(a, lhs, elem);
        let br = list_box_doc(a, rhs, elem);
        return Code::call(call(a, "flickrt.Equals", [bl.doc, br.doc]));
    }
    let fn_s = elem_eq_fn_expr(elem);
    Code::call(call(
        a,
        "flickrt.EqList",
        [lhs, rhs, a.text(a.alloc_str(&fn_s))],
    ))
}

pub(super) fn list_cmp_doc<'a>(
    g: &mut Gen<'a>,
    lhs: Document<'a>,
    rhs: Document<'a>,
    elem: &GoType,
) -> Code<'a> {
    g.register_go_type_ops(elem, AdtOps::ORD);
    let a = g.a;
    let fn_s = elem_cmp_fn_expr(elem);
    Code::call(call(
        a,
        "flickrt.CmpList",
        [lhs, rhs, a.text(a.alloc_str(&fn_s))],
    ))
}

pub(super) fn list_hash_doc<'a>(g: &mut Gen<'a>, doc: Document<'a>, elem: &GoType) -> Code<'a> {
    g.register_go_type_ops(elem, AdtOps::HASH);
    let a = g.a;
    let fn_s = elem_hash_fn_expr(elem);
    Code::call(call(
        a,
        "flickrt.HashList",
        [doc, a.text(a.alloc_str(&fn_s))],
    ))
}

pub(super) fn list_show_doc<'a>(g: &mut Gen<'a>, doc: Document<'a>, elem: &GoType) -> Code<'a> {
    g.register_go_type_ops(elem, AdtOps::SHOW);
    let a = g.a;
    let fn_s = elem_show_fn_expr(elem);
    Code::call(call(
        a,
        "flickrt.ShowList",
        [doc, a.text(a.alloc_str(&fn_s))],
    ))
}

impl<'a> Gen<'a> {
    pub(super) fn register_go_type_ops(&mut self, ty: &GoType, ops: AdtOps) {
        self.register_go_type(ty);
        match ty {
            GoType::Record(r) => self.register_record_ops(r, ops),
            GoType::Adt(a) => self.register_adt_ops(a, ops),
            GoType::Tuple(t) => self.register_tuple_ops(t, ops),
            GoType::Opt(repr) => register_opt_ops(self, repr, ops),
            GoType::List(inner) => self.register_go_type_ops(inner, ops),
            GoType::Scalar(_) | GoType::Ordering => {}
        }
    }

    pub(super) fn try_typed_eq(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr) -> Option<Typed<'a>> {
        if let Some(repr) = self.compared_opt(lhs, rhs) {
            return Some(self.compare_opt(op, lhs, rhs, &repr));
        }
        if let Some(shape) = self.compared_record(lhs, rhs) {
            return Some(self.compare_record(op, lhs, rhs, &shape));
        }
        if let Some(shape) = self.compared_adt(lhs, rhs) {
            return Some(self.compare_adt(op, lhs, rhs, &shape));
        }
        if let Some(shape) = self.compared_tuple(lhs, rhs) {
            return Some(self.compare_tuple(op, lhs, rhs, &shape));
        }
        if matches!(
            (&lhs.kind, &rhs.kind),
            (ExprKind::List(_), ExprKind::List(_))
        ) && let Some(typed) = self.try_list_lit_eq(op, lhs, rhs)
        {
            return Some(typed);
        }
        if let Some(elem) = self.compared_list(lhs, rhs) {
            return Some(self.compare_list(op, lhs, rhs, &elem));
        }
        if self.specialized {
            return self.try_specialized_list_eq(op, lhs, rhs);
        }
        None
    }

    pub(super) fn compared_list(&self, lhs: &Expr, rhs: &Expr) -> Option<GoType> {
        let known = |e: &Expr| match self
            .predict_go_type(e, &[])
            .or_else(|| self.go_type_of(e.ty.as_deref()))
        {
            Some(GoType::List(elem)) => Some((*elem).clone()),
            _ => None,
        };
        match (known(lhs), known(rhs)) {
            (Some(a), Some(b)) if a == b => Some(a),
            (Some(a), None) if matches!(rhs.kind, ExprKind::List(ref items) if items.is_empty()) => {
                Some(a)
            }
            (None, Some(b)) if matches!(lhs.kind, ExprKind::List(ref items) if items.is_empty()) => {
                Some(b)
            }
            _ => None,
        }
    }

    pub(super) fn compare_list(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        elem: &GoType,
    ) -> Typed<'a> {
        let want = Some(GoType::List(Box::new(elem.clone())));
        let go = self.ordered_into(&[lhs, rhs], &[want.clone(), want]);
        let eq = list_eq_doc(self, go[0].doc, go[1].doc, elem);
        let a = self.a;
        let code = if op == BinOp::NotEq {
            docvec![a, "!", eq.doc].into()
        } else {
            eq
        };
        Typed {
            code,
            ty: Some(GoType::Scalar(Native::Bool)),
        }
    }
}

fn register_opt_ops(g: &mut Gen<'_>, repr: &OptRepr, ops: AdtOps) {
    match repr {
        OptRepr::Flag(OptPayload::Adt(a)) => g.register_adt_ops(a, ops),
        OptRepr::Flag(OptPayload::Record(r)) => g.register_record_ops(r, ops),
        OptRepr::Flag(OptPayload::Tuple(t)) => g.register_tuple_ops(t, ops),
        OptRepr::Flag(OptPayload::List(elem)) => g.register_go_type_ops(elem, ops),
        OptRepr::Flag(OptPayload::Nested(inner)) => register_opt_ops(g, inner, ops),
        OptRepr::BoolSentinel | OptRepr::RefSentinel | OptRepr::Flag(_) => {}
    }
}

pub(super) fn empty_list_doc<'a>(a: &'a DocumentArena<'a>, elem: &GoType) -> Code<'a> {
    let ty = a.alloc_str(&elem.go_type());
    Code {
        doc: docvec![a, "[]", ty, "{}"],
        atomic: true,
        call_stmt: false,
    }
}
