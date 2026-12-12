//! Go expression and `Document` formatters for `OptRepr` layouts.

use flick_pretty::{Document, DocumentArena, docvec};

use super::go_type::{OptPayload, OptRepr};
use super::layout::call;
use super::list_typed::{
    list_box_expr, list_cmp_expr, list_eq_expr, list_equal_with_expr, list_hash_expr,
    list_show_expr, list_unbox_expr,
};

impl OptRepr {
    pub(super) fn box_doc<'a>(&self, a: &'a DocumentArena<'a>, v: Document<'a>) -> Document<'a> {
        match self {
            OptRepr::BoolSentinel => call(a, "flickrt.BoxOptBool", [v]),
            OptRepr::RefSentinel => call(a, "flickrt.BoxOptRef", [v]),
            OptRepr::Flag(OptPayload::Int) => call(a, "flickrt.BoxOptInt", [v]),
            OptRepr::Flag(OptPayload::Float) => call(a, "flickrt.BoxOptFloat", [v]),
            OptRepr::Flag(OptPayload::String) => call(a, "flickrt.BoxOptString", [v]),
            OptRepr::Flag(OptPayload::BigInt) => call(a, "flickrt.BoxOptBigInt", [v]),
            OptRepr::Flag(OptPayload::Ordering) => call(a, "flickrt.BoxOptOrdering", [v]),
            OptRepr::Flag(OptPayload::Value) => call(a, "flickrt.BoxOptValue", [v]),
            OptRepr::Flag(OptPayload::Tuple(t)) => {
                call(a, "flickrt.BoxOpt", [v, a.text(a.alloc_str(&t.box_fn()))])
            }
            OptRepr::Flag(OptPayload::List(elem)) => {
                let fn_s = format!(
                    "func(s []{}) flickrt.Value {{ return {} }}",
                    elem.go_type(),
                    list_box_expr("s", elem)
                );
                call(a, "flickrt.BoxOpt", [v, a.text(a.alloc_str(&fn_s))])
            }
            OptRepr::Flag(OptPayload::Nested(inner)) => {
                let fn_s = opt_box_fn(inner);
                call(a, "flickrt.BoxOpt", [v, a.text(a.alloc_str(&fn_s))])
            }
        }
    }

    pub(super) fn unbox_doc<'a>(&self, a: &'a DocumentArena<'a>, v: Document<'a>) -> Document<'a> {
        match self {
            OptRepr::BoolSentinel => call(a, "flickrt.AsOptBool", [v]),
            OptRepr::RefSentinel => call(a, "flickrt.AsOptRef", [v]),
            OptRepr::Flag(OptPayload::Int) => call(a, "flickrt.AsOptInt", [v]),
            OptRepr::Flag(OptPayload::Float) => call(a, "flickrt.AsOptFloat", [v]),
            OptRepr::Flag(OptPayload::String) => call(a, "flickrt.AsOptString", [v]),
            OptRepr::Flag(OptPayload::BigInt) => call(a, "flickrt.AsOptBigInt", [v]),
            OptRepr::Flag(OptPayload::Ordering) => call(a, "flickrt.AsOptOrdering", [v]),
            OptRepr::Flag(OptPayload::Value) => call(a, "flickrt.AsOptValue", [v]),
            OptRepr::Flag(OptPayload::Tuple(t)) => call(
                a,
                "flickrt.UnboxOpt",
                [v, a.text(a.alloc_str(&t.unbox_fn()))],
            ),
            OptRepr::Flag(OptPayload::List(elem)) => {
                let fn_s = format!(
                    "func(s flickrt.Value) []{} {{ return {} }}",
                    elem.go_type(),
                    list_unbox_expr("s", elem, false)
                );
                call(a, "flickrt.UnboxOpt", [v, a.text(a.alloc_str(&fn_s))])
            }
            OptRepr::Flag(OptPayload::Nested(inner)) => {
                let fn_s = opt_as_fn(inner);
                call(a, "flickrt.UnboxOpt", [v, a.text(a.alloc_str(&fn_s))])
            }
        }
    }

    pub(super) fn eq_doc<'a>(
        &self,
        a: &'a DocumentArena<'a>,
        lhs: Document<'a>,
        rhs: Document<'a>,
    ) -> Document<'a> {
        if self.is_go_comparable() {
            return docvec![a, "(", lhs, " == ", rhs, ")"];
        }
        match self {
            OptRepr::RefSentinel => call(a, "flickrt.EqOptRef", [lhs, rhs]),
            OptRepr::Flag(OptPayload::Float) => call(a, "flickrt.EqOptFloat", [lhs, rhs]),
            OptRepr::Flag(OptPayload::BigInt) => call(a, "flickrt.EqOptBigInt", [lhs, rhs]),
            OptRepr::Flag(OptPayload::Value) => call(a, "flickrt.EqOptValue", [lhs, rhs]),
            OptRepr::Flag(OptPayload::Tuple(t)) => call(
                a,
                "flickrt.EqOpt",
                [lhs, rhs, a.text(a.alloc_str(&t.eq_fn()))],
            ),
            OptRepr::Flag(OptPayload::List(elem)) => {
                let body = if elem.contains_value() {
                    format!(
                        "flickrt.Equals({}, {})",
                        list_box_expr("x", elem),
                        list_box_expr("y", elem)
                    )
                } else {
                    list_eq_expr("x", "y", elem)
                };
                let fn_s = format!("func(x, y []{}) bool {{ return {body} }}", elem.go_type());
                call(a, "flickrt.EqOpt", [lhs, rhs, a.text(a.alloc_str(&fn_s))])
            }
            OptRepr::Flag(OptPayload::Nested(inner)) => {
                let fn_s = opt_eq_fn(inner);
                call(a, "flickrt.EqOpt", [lhs, rhs, a.text(a.alloc_str(&fn_s))])
            }
            _ => docvec![a, "(", lhs, " == ", rhs, ")"],
        }
    }
}

pub(super) fn opt_as_fn(repr: &OptRepr) -> String {
    match repr {
        OptRepr::BoolSentinel => "flickrt.AsOptBool".to_owned(),
        OptRepr::RefSentinel => "flickrt.AsOptRef".to_owned(),
        OptRepr::Flag(OptPayload::Int) => "flickrt.AsOptInt".to_owned(),
        OptRepr::Flag(OptPayload::Float) => "flickrt.AsOptFloat".to_owned(),
        OptRepr::Flag(OptPayload::String) => "flickrt.AsOptString".to_owned(),
        OptRepr::Flag(OptPayload::BigInt) => "flickrt.AsOptBigInt".to_owned(),
        OptRepr::Flag(OptPayload::Ordering) => "flickrt.AsOptOrdering".to_owned(),
        OptRepr::Flag(OptPayload::Value) => "flickrt.AsOptValue".to_owned(),
        OptRepr::Flag(OptPayload::Tuple(t)) => format!(
            "func(v flickrt.Value) {} {{ return flickrt.UnboxOpt(v, {}) }}",
            repr.go_type(),
            t.unbox_fn()
        ),
        OptRepr::Flag(OptPayload::List(elem)) => format!(
            "func(v flickrt.Value) {} {{ return flickrt.UnboxOpt(v, func(s flickrt.Value) []{} {{ return {} }}) }}",
            repr.go_type(),
            elem.go_type(),
            list_unbox_expr("s", elem, false)
        ),
        OptRepr::Flag(OptPayload::Nested(inner)) => format!(
            "func(v flickrt.Value) {} {{ return flickrt.UnboxOpt(v, {}) }}",
            repr.go_type(),
            opt_as_fn(inner)
        ),
    }
}

pub(super) fn opt_box_expr(expr: &str, repr: &OptRepr) -> String {
    match repr {
        OptRepr::BoolSentinel => format!("flickrt.BoxOptBool({expr})"),
        OptRepr::RefSentinel => format!("flickrt.BoxOptRef({expr})"),
        OptRepr::Flag(OptPayload::Int) => format!("flickrt.BoxOptInt({expr})"),
        OptRepr::Flag(OptPayload::Float) => format!("flickrt.BoxOptFloat({expr})"),
        OptRepr::Flag(OptPayload::String) => format!("flickrt.BoxOptString({expr})"),
        OptRepr::Flag(OptPayload::BigInt) => format!("flickrt.BoxOptBigInt({expr})"),
        OptRepr::Flag(OptPayload::Ordering) => format!("flickrt.BoxOptOrdering({expr})"),
        OptRepr::Flag(OptPayload::Value) => format!("flickrt.BoxOptValue({expr})"),
        OptRepr::Flag(OptPayload::Tuple(t)) => {
            format!("flickrt.BoxOpt({expr}, {})", t.box_fn())
        }
        OptRepr::Flag(OptPayload::List(elem)) => format!(
            "flickrt.BoxOpt({expr}, func(s []{}) flickrt.Value {{ return {} }})",
            elem.go_type(),
            list_box_expr("s", elem)
        ),
        OptRepr::Flag(OptPayload::Nested(inner)) => {
            format!("flickrt.BoxOpt({expr}, {})", opt_box_fn(inner))
        }
    }
}

pub(super) fn opt_box_fn(repr: &OptRepr) -> String {
    match repr {
        OptRepr::BoolSentinel => "flickrt.BoxOptBool".to_owned(),
        OptRepr::RefSentinel => "flickrt.BoxOptRef".to_owned(),
        OptRepr::Flag(OptPayload::Int) => "flickrt.BoxOptInt".to_owned(),
        OptRepr::Flag(OptPayload::Float) => "flickrt.BoxOptFloat".to_owned(),
        OptRepr::Flag(OptPayload::String) => "flickrt.BoxOptString".to_owned(),
        OptRepr::Flag(OptPayload::BigInt) => "flickrt.BoxOptBigInt".to_owned(),
        OptRepr::Flag(OptPayload::Ordering) => "flickrt.BoxOptOrdering".to_owned(),
        OptRepr::Flag(OptPayload::Value) => "flickrt.BoxOptValue".to_owned(),
        OptRepr::Flag(OptPayload::Tuple(_) | OptPayload::List(_) | OptPayload::Nested(_)) => {
            format!(
                "func(v {}) flickrt.Value {{ return {} }}",
                repr.go_type(),
                opt_box_expr("v", repr)
            )
        }
    }
}

pub(super) fn opt_unbox_expr(expr: &str, repr: &OptRepr) -> String {
    match repr {
        OptRepr::BoolSentinel => format!("flickrt.FieldOptBool({expr})"),
        OptRepr::RefSentinel => format!("flickrt.FieldOptRef({expr})"),
        OptRepr::Flag(OptPayload::Int) => format!("flickrt.FieldOptInt({expr})"),
        OptRepr::Flag(OptPayload::Float) => format!("flickrt.FieldOptFloat({expr})"),
        OptRepr::Flag(OptPayload::String) => format!("flickrt.FieldOptString({expr})"),
        OptRepr::Flag(OptPayload::BigInt) => format!("flickrt.FieldOptBigInt({expr})"),
        OptRepr::Flag(OptPayload::Ordering) => format!("flickrt.FieldOptOrdering({expr})"),
        OptRepr::Flag(OptPayload::Value) => format!("flickrt.FieldOptValue({expr})"),
        OptRepr::Flag(OptPayload::Tuple(t)) => {
            format!("flickrt.FieldOpt({expr}, {})", t.unbox_fn())
        }
        OptRepr::Flag(OptPayload::List(elem)) => format!(
            "flickrt.FieldOpt({expr}, func(s flickrt.Value) []{} {{ return {} }})",
            elem.go_type(),
            list_unbox_expr("s", elem, false)
        ),
        OptRepr::Flag(OptPayload::Nested(inner)) => {
            format!("flickrt.FieldOpt({expr}, {})", opt_unbox_fn(inner))
        }
    }
}

fn opt_unbox_fn(repr: &OptRepr) -> String {
    match repr {
        OptRepr::BoolSentinel => "flickrt.FieldOptBool".to_owned(),
        OptRepr::RefSentinel => "flickrt.FieldOptRef".to_owned(),
        OptRepr::Flag(OptPayload::Int) => "flickrt.FieldOptInt".to_owned(),
        OptRepr::Flag(OptPayload::Float) => "flickrt.FieldOptFloat".to_owned(),
        OptRepr::Flag(OptPayload::String) => "flickrt.FieldOptString".to_owned(),
        OptRepr::Flag(OptPayload::BigInt) => "flickrt.FieldOptBigInt".to_owned(),
        OptRepr::Flag(OptPayload::Ordering) => "flickrt.FieldOptOrdering".to_owned(),
        OptRepr::Flag(OptPayload::Value) => "flickrt.FieldOptValue".to_owned(),
        OptRepr::Flag(OptPayload::Tuple(_) | OptPayload::List(_) | OptPayload::Nested(_)) => {
            format!(
                "func(v flickrt.Value) {} {{ return {} }}",
                repr.go_type(),
                opt_unbox_expr("v", repr)
            )
        }
    }
}

pub(super) fn opt_eq_expr(lhs: &str, rhs: &str, repr: &OptRepr) -> String {
    if repr.is_go_comparable() {
        return format!("{lhs} == {rhs}");
    }
    match repr {
        OptRepr::RefSentinel => format!("flickrt.EqOptRef({lhs}, {rhs})"),
        OptRepr::Flag(OptPayload::Float) => format!("flickrt.EqOptFloat({lhs}, {rhs})"),
        OptRepr::Flag(OptPayload::BigInt) => format!("flickrt.EqOptBigInt({lhs}, {rhs})"),
        OptRepr::Flag(OptPayload::Value) => format!("flickrt.EqOptValue({lhs}, {rhs})"),
        OptRepr::Flag(OptPayload::Tuple(t)) => {
            format!("flickrt.EqOpt({lhs}, {rhs}, {})", t.eq_fn())
        }
        OptRepr::Flag(OptPayload::List(elem)) => format!(
            "flickrt.EqOpt({lhs}, {rhs}, func(x, y []{}) bool {{ return {} }})",
            elem.go_type(),
            if elem.contains_value() {
                format!(
                    "flickrt.Equals({}, {})",
                    list_box_expr("x", elem),
                    list_box_expr("y", elem)
                )
            } else {
                list_eq_expr("x", "y", elem)
            }
        ),
        OptRepr::Flag(OptPayload::Nested(inner)) => {
            format!("flickrt.EqOpt({lhs}, {rhs}, {})", opt_eq_fn(inner))
        }
        _ => format!("{lhs} == {rhs}"),
    }
}

fn opt_eq_fn(repr: &OptRepr) -> String {
    match repr {
        OptRepr::RefSentinel => "flickrt.EqOptRef".to_owned(),
        OptRepr::Flag(OptPayload::Float) => "flickrt.EqOptFloat".to_owned(),
        OptRepr::Flag(OptPayload::BigInt) => "flickrt.EqOptBigInt".to_owned(),
        OptRepr::Flag(OptPayload::Value) => "flickrt.EqOptValue".to_owned(),
        _ => format!(
            "func(a, b {}) bool {{ return {} }}",
            repr.go_type(),
            opt_eq_expr("a", "b", repr)
        ),
    }
}

pub(super) fn opt_equal_with_expr(lhs: &str, rhs: &str, repr: &OptRepr) -> String {
    if repr.is_go_comparable() {
        return format!("{lhs} == {rhs}");
    }
    match repr {
        OptRepr::RefSentinel => format!("flickrt.EqualWithOptRef({lhs}, {rhs}, strictZero)"),
        OptRepr::Flag(OptPayload::Float) => {
            format!("flickrt.EqualWithOptFloat({lhs}, {rhs}, strictZero)")
        }
        OptRepr::Flag(OptPayload::BigInt) => format!("flickrt.EqOptBigInt({lhs}, {rhs})"),
        OptRepr::Flag(OptPayload::Value) => {
            format!("flickrt.EqualWithOptValue({lhs}, {rhs}, strictZero)")
        }
        OptRepr::Flag(OptPayload::Tuple(t)) => format!(
            "flickrt.EqualWithOpt({lhs}, {rhs}, {}, strictZero)",
            t.equal_with_fn()
        ),
        OptRepr::Flag(OptPayload::List(elem)) => format!(
            "flickrt.EqualWithOpt({lhs}, {rhs}, func(x, y []{}, strictZero bool) bool {{ return {} }}, strictZero)",
            elem.go_type(),
            if elem.contains_value() {
                format!(
                    "flickrt.EqualWith({}, {}, strictZero)",
                    list_box_expr("x", elem),
                    list_box_expr("y", elem)
                )
            } else {
                list_equal_with_expr("x", "y", elem)
            }
        ),
        OptRepr::Flag(OptPayload::Nested(inner)) => format!(
            "flickrt.EqualWithOpt({lhs}, {rhs}, {}, strictZero)",
            opt_equal_with_fn(inner)
        ),
        _ => format!("{lhs} == {rhs}"),
    }
}

fn opt_equal_with_fn(repr: &OptRepr) -> String {
    match repr {
        OptRepr::RefSentinel => "flickrt.EqualWithOptRef".to_owned(),
        OptRepr::Flag(OptPayload::Float) => "flickrt.EqualWithOptFloat".to_owned(),
        OptRepr::Flag(OptPayload::BigInt) => "flickrt.EqualWithOptBigInt".to_owned(),
        OptRepr::Flag(OptPayload::Value) => "flickrt.EqualWithOptValue".to_owned(),
        _ => format!(
            "func(a, b {}, strictZero bool) bool {{ return {} }}",
            repr.go_type(),
            opt_equal_with_expr("a", "b", repr)
        ),
    }
}

pub(super) fn opt_cmp_expr(lhs: &str, rhs: &str, repr: &OptRepr) -> String {
    match repr {
        OptRepr::BoolSentinel => format!("flickrt.OrdOptBool({lhs}, {rhs})"),
        OptRepr::Flag(OptPayload::Int) => format!("flickrt.OrdOpt({lhs}, {rhs}, flickrt.OrdInt)"),
        OptRepr::Flag(OptPayload::Float) => {
            format!("flickrt.OrdOpt({lhs}, {rhs}, flickrt.OrdFloat)")
        }
        OptRepr::Flag(OptPayload::String) => {
            format!("flickrt.OrdOpt({lhs}, {rhs}, flickrt.OrdString)")
        }
        OptRepr::Flag(OptPayload::BigInt) => {
            format!("flickrt.OrdOpt({lhs}, {rhs}, flickrt.OrdBigInt)")
        }
        OptRepr::Flag(OptPayload::Ordering) => {
            format!("flickrt.OrdOpt({lhs}, {rhs}, flickrt.OrdOrdering)")
        }
        OptRepr::Flag(OptPayload::Tuple(t)) => {
            format!("flickrt.OrdOpt({lhs}, {rhs}, {})", t.cmp_fn())
        }
        OptRepr::Flag(OptPayload::List(elem)) => format!(
            "flickrt.OrdOpt({lhs}, {rhs}, func(x, y []{}) int8 {{ return {} }})",
            elem.go_type(),
            list_cmp_expr("x", "y", elem)
        ),
        OptRepr::Flag(OptPayload::Nested(inner)) => {
            format!("flickrt.OrdOpt({lhs}, {rhs}, {})", opt_cmp_fn(inner))
        }
        OptRepr::RefSentinel | OptRepr::Flag(OptPayload::Value) => unreachable!(),
    }
}

fn opt_cmp_fn(repr: &OptRepr) -> String {
    match repr {
        OptRepr::BoolSentinel => "flickrt.OrdOptBool".to_owned(),
        _ => format!(
            "func(a, b {}) int8 {{ return {} }}",
            repr.go_type(),
            opt_cmp_expr("a", "b", repr)
        ),
    }
}

pub(super) fn opt_hash_expr(expr: &str, repr: &OptRepr) -> String {
    match repr {
        OptRepr::BoolSentinel => format!("flickrt.HashOptBool({expr})"),
        OptRepr::Flag(OptPayload::Int) => format!("flickrt.HashOpt({expr}, flickrt.HashInt)"),
        OptRepr::Flag(OptPayload::Float) => format!("flickrt.HashOpt({expr}, flickrt.HashFloat)"),
        OptRepr::Flag(OptPayload::String) => format!("flickrt.HashOpt({expr}, flickrt.HashString)"),
        OptRepr::Flag(OptPayload::BigInt) => format!("flickrt.HashOpt({expr}, flickrt.HashBigInt)"),
        OptRepr::Flag(OptPayload::Ordering) => {
            format!("flickrt.HashOpt({expr}, flickrt.HashOrdering)")
        }
        OptRepr::Flag(OptPayload::Tuple(t)) => {
            format!("flickrt.HashOpt({expr}, {})", t.hash_fn())
        }
        OptRepr::Flag(OptPayload::List(elem)) => format!(
            "flickrt.HashOpt({expr}, func(s []{}) int32 {{ return {} }})",
            elem.go_type(),
            list_hash_expr("s", elem)
        ),
        OptRepr::Flag(OptPayload::Nested(inner)) => {
            format!("flickrt.HashOpt({expr}, {})", opt_hash_fn(inner))
        }
        OptRepr::RefSentinel | OptRepr::Flag(OptPayload::Value) => unreachable!(),
    }
}

fn opt_hash_fn(repr: &OptRepr) -> String {
    match repr {
        OptRepr::BoolSentinel => "flickrt.HashOptBool".to_owned(),
        _ => format!(
            "func(v {}) int32 {{ return {} }}",
            repr.go_type(),
            opt_hash_expr("v", repr)
        ),
    }
}

pub(super) fn opt_show_expr(expr: &str, repr: &OptRepr) -> String {
    match repr {
        OptRepr::BoolSentinel => format!("flickrt.ShowOptBool({expr})"),
        OptRepr::Flag(OptPayload::Int) => format!("flickrt.ShowOpt({expr}, flickrt.ShowInt)"),
        OptRepr::Flag(OptPayload::Float) => format!("flickrt.ShowOpt({expr}, flickrt.ShowFloat)"),
        OptRepr::Flag(OptPayload::String) => format!("flickrt.ShowOpt({expr}, flickrt.ShowString)"),
        OptRepr::Flag(OptPayload::BigInt) => format!("flickrt.ShowOpt({expr}, flickrt.ShowBigInt)"),
        OptRepr::Flag(OptPayload::Ordering) => {
            format!("flickrt.ShowOpt({expr}, flickrt.ShowOrdering)")
        }
        OptRepr::Flag(OptPayload::Tuple(t)) => {
            format!("flickrt.ShowOpt({expr}, {})", t.show_fn())
        }
        OptRepr::Flag(OptPayload::List(elem)) => format!(
            "flickrt.ShowOpt({expr}, func(s []{}) string {{ return {} }})",
            elem.go_type(),
            list_show_expr("s", elem)
        ),
        OptRepr::Flag(OptPayload::Nested(inner)) => {
            format!("flickrt.ShowOpt({expr}, {})", opt_show_fn(inner))
        }
        OptRepr::RefSentinel | OptRepr::Flag(OptPayload::Value) => unreachable!(),
    }
}

fn opt_show_fn(repr: &OptRepr) -> String {
    match repr {
        OptRepr::BoolSentinel => "flickrt.ShowOptBool".to_owned(),
        _ => format!(
            "func(v {}) string {{ return {} }}",
            repr.go_type(),
            opt_show_expr("v", repr)
        ),
    }
}
