//! Go expression formatters for `OptRepr` slots inside generated type files.

use super::go_type::{OptPayload, OptRepr};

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
        OptRepr::Flag(OptPayload::Nested(inner)) => {
            format!("flickrt.BoxOpt({expr}, {})", opt_box_fn(inner))
        }
    }
}

fn opt_box_fn(repr: &OptRepr) -> String {
    match repr {
        OptRepr::BoolSentinel => "flickrt.BoxOptBool".to_owned(),
        OptRepr::RefSentinel => "flickrt.BoxOptRef".to_owned(),
        OptRepr::Flag(OptPayload::Int) => "flickrt.BoxOptInt".to_owned(),
        OptRepr::Flag(OptPayload::Float) => "flickrt.BoxOptFloat".to_owned(),
        OptRepr::Flag(OptPayload::String) => "flickrt.BoxOptString".to_owned(),
        OptRepr::Flag(OptPayload::BigInt) => "flickrt.BoxOptBigInt".to_owned(),
        OptRepr::Flag(OptPayload::Ordering) => "flickrt.BoxOptOrdering".to_owned(),
        OptRepr::Flag(OptPayload::Value) => "flickrt.BoxOptValue".to_owned(),
        OptRepr::Flag(OptPayload::Tuple(_) | OptPayload::Nested(_)) => format!(
            "func(v {}) flickrt.Value {{ return {} }}",
            repr.go_type(),
            opt_box_expr("v", repr)
        ),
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
        OptRepr::Flag(OptPayload::Tuple(_) | OptPayload::Nested(_)) => format!(
            "func(v flickrt.Value) {} {{ return {} }}",
            repr.go_type(),
            opt_unbox_expr("v", repr)
        ),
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
