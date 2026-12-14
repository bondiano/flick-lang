//! Go `Ord`, `Hash`, and `Show` expression formatters for `OptRepr` layouts.

use super::go_type::{OptPayload, OptRepr};
use super::list_typed::{list_cmp_expr, list_hash_expr, list_show_expr};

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
        OptRepr::Flag(OptPayload::Adt(adt)) => {
            format!("flickrt.OrdOpt({lhs}, {rhs}, {})", adt.cmp_fn())
        }
        OptRepr::Flag(OptPayload::Record(r)) => {
            format!("flickrt.OrdOpt({lhs}, {rhs}, {})", r.cmp_fn())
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
        OptRepr::Flag(OptPayload::Adt(adt)) => {
            format!("flickrt.HashOpt({expr}, {})", adt.hash_fn())
        }
        OptRepr::Flag(OptPayload::Record(r)) => {
            format!("flickrt.HashOpt({expr}, {})", r.hash_fn())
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
        OptRepr::Flag(OptPayload::Adt(adt)) => {
            format!("flickrt.ShowOpt({expr}, {})", adt.show_fn())
        }
        OptRepr::Flag(OptPayload::Record(r)) => {
            format!("flickrt.ShowOpt({expr}, {})", r.show_fn())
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
