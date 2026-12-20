//! Shared Go expression formatters for boxing, unboxing, equality, ordering,
//! hashing, and `Show` across `AdtSlot`, `RecordSlot`, and `TupleSlot`.

use super::adt::AdtSlot;
use super::arith::Native;
use super::list_typed::{
    list_box_expr, list_cmp_expr, list_eq_expr, list_equal_with_expr, list_hash_expr,
    list_show_expr, list_unbox_expr,
};
use super::record::{RecordShape, RecordSlot};
pub(super) use super::slot_opt_ops::{
    opt_box_expr, opt_cmp_expr, opt_eq_expr, opt_equal_with_expr, opt_hash_expr, opt_show_expr,
    opt_unbox_expr,
};
use super::tuple::TupleSlot;

pub(super) fn adt_slot_box_expr(expr: &str, slot: &AdtSlot) -> String {
    match slot {
        AdtSlot::Value | AdtSlot::Scalar(_) | AdtSlot::Record(_) => expr.to_owned(),
        AdtSlot::Ordering => format!("flickrt.BoxOrdering({expr})"),
        AdtSlot::Unit => "flickrt.Unit".to_owned(),
        AdtSlot::Adt(a) => format!("{}({expr})", a.box_fn()),
        AdtSlot::Tuple(t) => format!("{}({expr})", t.box_fn()),
        AdtSlot::Opt(r) => opt_box_expr(expr, r),
        AdtSlot::List(elem) => list_box_expr(expr, elem),
    }
}

pub(super) fn adt_slot_unbox_expr(expr: &str, slot: &AdtSlot) -> String {
    match slot {
        AdtSlot::Value => expr.to_owned(),
        AdtSlot::Scalar(n) => format!("flickrt.Field{}({expr})", n.name()),
        AdtSlot::Ordering => format!("flickrt.FieldOrdering({expr})"),
        AdtSlot::Record(r) => format!("{}({expr})", r.unbox_fn()),
        AdtSlot::Adt(a) => format!("{}({expr})", a.unbox_fn()),
        AdtSlot::Tuple(t) => format!("{}({expr})", t.unbox_fn()),
        AdtSlot::Opt(r) => opt_unbox_expr(expr, r),
        AdtSlot::List(elem) => list_unbox_expr(expr, elem, true),
        AdtSlot::Unit => "flickrt.UnitType{}".to_owned(),
    }
}

pub(super) fn adt_slot_eq_expr(lhs: &str, rhs: &str, slot: &AdtSlot) -> String {
    if slot.is_go_comparable() {
        return format!("{lhs} == {rhs}");
    }
    match slot {
        AdtSlot::Value => format!("flickrt.Equals({lhs}, {rhs})"),
        AdtSlot::Scalar(Native::Float) => format!("flickrt.EqFloat({lhs}, {rhs})"),
        AdtSlot::Scalar(Native::Float32) => format!("flickrt.EqFloat32({lhs}, {rhs})"),
        AdtSlot::Scalar(Native::BigInt) => format!("flickrt.EqBigInt({lhs}, {rhs})"),
        AdtSlot::Record(r) => format!("{}({lhs}, {rhs})", r.eq_fn()),
        AdtSlot::Adt(a) => format!("{}({lhs}, {rhs})", a.eq_fn()),
        AdtSlot::Tuple(t) => format!("{}({lhs}, {rhs})", t.eq_fn()),
        AdtSlot::Opt(r) => opt_eq_expr(lhs, rhs, r),
        AdtSlot::List(elem) => {
            if elem.contains_value() {
                format!(
                    "flickrt.Equals({}, {})",
                    list_box_expr(lhs, elem),
                    list_box_expr(rhs, elem)
                )
            } else {
                list_eq_expr(lhs, rhs, elem)
            }
        }
        _ => format!("{lhs} == {rhs}"),
    }
}

pub(super) fn adt_slot_equal_with_expr(lhs: &str, rhs: &str, slot: &AdtSlot) -> String {
    if slot.is_go_comparable() {
        return format!("{lhs} == {rhs}");
    }
    match slot {
        AdtSlot::Value => format!("flickrt.EqualWith({lhs}, {rhs}, strictZero)"),
        AdtSlot::Scalar(Native::Float) => format!("flickrt.EqualFloat({lhs}, {rhs}, strictZero)"),
        AdtSlot::Scalar(Native::Float32) => {
            format!("flickrt.EqualFloat32({lhs}, {rhs}, strictZero)")
        }
        AdtSlot::Scalar(Native::BigInt) => format!("flickrt.EqBigInt({lhs}, {rhs})"),
        AdtSlot::Record(r) => record_inline_equal_with(lhs, rhs, r),
        AdtSlot::Adt(a) => format!("{}({lhs}, {rhs}, strictZero)", a.equal_with_fn()),
        AdtSlot::Tuple(t) => format!("{}({lhs}, {rhs}, strictZero)", t.equal_with_fn()),
        AdtSlot::Opt(r) => opt_equal_with_expr(lhs, rhs, r),
        AdtSlot::List(elem) => {
            if elem.contains_value() {
                format!(
                    "flickrt.EqualWith({}, {}, strictZero)",
                    list_box_expr(lhs, elem),
                    list_box_expr(rhs, elem)
                )
            } else {
                list_equal_with_expr(lhs, rhs, elem)
            }
        }
        _ => format!("{lhs} == {rhs}"),
    }
}

pub(super) fn record_inline_equal_with(lhs: &str, rhs: &str, rec: &RecordShape) -> String {
    let parts: Vec<String> = rec
        .fields
        .iter()
        .enumerate()
        .map(|(i, (_, s))| {
            record_slot_equal_with_expr(&format!("{lhs}.f{i}"), &format!("{rhs}.f{i}"), s)
        })
        .collect();
    if parts.is_empty() {
        "true".to_owned()
    } else {
        format!("({})", parts.join(" && "))
    }
}

pub(super) fn adt_slot_cmp_expr(lhs: &str, rhs: &str, slot: &AdtSlot) -> String {
    match slot {
        AdtSlot::Value => unreachable!("Value slots use compiled Flick Ord dictionaries"),
        AdtSlot::Scalar(n) => format!("flickrt.Ord{}({lhs}, {rhs})", n.name()),
        AdtSlot::Ordering => format!("flickrt.OrdOrdering({lhs}, {rhs})"),
        AdtSlot::Record(r) => format!("{}({lhs}, {rhs})", r.cmp_fn()),
        AdtSlot::Adt(a) => format!("{}({lhs}, {rhs})", a.cmp_fn()),
        AdtSlot::Tuple(t) => format!("{}({lhs}, {rhs})", t.cmp_fn()),
        AdtSlot::Opt(r) => opt_cmp_expr(lhs, rhs, r),
        AdtSlot::List(elem) => list_cmp_expr(lhs, rhs, elem),
        AdtSlot::Unit => "int8(0)".to_owned(),
    }
}

pub(super) fn adt_slot_hash_expr(expr: &str, slot: &AdtSlot) -> String {
    match slot {
        AdtSlot::Value => unreachable!("Value slots use compiled Flick Hash dictionaries"),
        AdtSlot::Scalar(n) => format!("flickrt.Hash{}({expr})", n.name()),
        AdtSlot::Ordering => format!("flickrt.HashOrdering({expr})"),
        AdtSlot::Record(r) => format!("{}({expr})", r.hash_fn()),
        AdtSlot::Adt(a) => format!("{}({expr})", a.hash_fn()),
        AdtSlot::Tuple(t) => format!("{}({expr})", t.hash_fn()),
        AdtSlot::Opt(r) => opt_hash_expr(expr, r),
        AdtSlot::List(elem) => list_hash_expr(expr, elem),
        AdtSlot::Unit => "int32(0)".to_owned(),
    }
}

pub(super) fn adt_slot_show_expr(expr: &str, slot: &AdtSlot) -> String {
    match slot {
        AdtSlot::Value => unreachable!("Value slots use compiled Flick Show dictionaries"),
        AdtSlot::Scalar(n) => format!("flickrt.Show{}({expr})", n.name()),
        AdtSlot::Ordering => format!("flickrt.ShowOrdering({expr})"),
        AdtSlot::Record(r) => format!("{}({expr})", r.show_fn()),
        AdtSlot::Adt(a) => format!("{}({expr})", a.show_fn()),
        AdtSlot::Tuple(t) => format!("{}({expr})", t.show_fn()),
        AdtSlot::Opt(r) => opt_show_expr(expr, r),
        AdtSlot::List(elem) => list_show_expr(expr, elem),
        AdtSlot::Unit => "\"()\"".to_owned(),
    }
}

pub(super) fn record_slot_box_expr(expr: &str, slot: &RecordSlot) -> String {
    match slot {
        RecordSlot::Scalar(_) | RecordSlot::Record(_) | RecordSlot::Value => expr.to_owned(),
        RecordSlot::Ordering => format!("flickrt.BoxOrdering({expr})"),
        RecordSlot::Adt(a) => format!("{}({expr})", a.box_fn()),
        RecordSlot::Tuple(t) => format!("{}({expr})", t.box_fn()),
        RecordSlot::List(elem) => list_box_expr(expr, elem),
    }
}

pub(super) fn record_slot_unbox_expr(expr: &str, slot: &RecordSlot) -> String {
    match slot {
        RecordSlot::Scalar(n) => format!("flickrt.Field{}({expr})", n.name()),
        RecordSlot::Ordering => format!("flickrt.FieldOrdering({expr})"),
        RecordSlot::Record(r) => format!("{}({expr})", r.unbox_fn()),
        RecordSlot::Adt(a) => format!("{}({expr})", a.unbox_fn()),
        RecordSlot::Tuple(t) => format!("{}({expr})", t.unbox_fn()),
        RecordSlot::List(elem) => list_unbox_expr(expr, elem, true),
        RecordSlot::Value => expr.to_owned(),
    }
}

pub(super) fn record_slot_eq_expr(lhs: &str, rhs: &str, slot: &RecordSlot) -> String {
    if slot.is_go_comparable() {
        return format!("{lhs} == {rhs}");
    }
    match slot {
        RecordSlot::Scalar(Native::Float) => format!("flickrt.EqFloat({lhs}, {rhs})"),
        RecordSlot::Scalar(Native::Float32) => format!("flickrt.EqFloat32({lhs}, {rhs})"),
        RecordSlot::Scalar(Native::BigInt) => format!("flickrt.EqBigInt({lhs}, {rhs})"),
        RecordSlot::Record(r) => format!("{}({lhs}, {rhs})", r.eq_fn()),
        RecordSlot::Adt(a) => format!("{}({lhs}, {rhs})", a.eq_fn()),
        RecordSlot::Tuple(t) => format!("{}({lhs}, {rhs})", t.eq_fn()),
        RecordSlot::List(elem) => {
            if elem.contains_value() {
                format!(
                    "flickrt.Equals({}, {})",
                    list_box_expr(lhs, elem),
                    list_box_expr(rhs, elem)
                )
            } else {
                list_eq_expr(lhs, rhs, elem)
            }
        }
        RecordSlot::Value => format!("flickrt.Equals({lhs}, {rhs})"),
        RecordSlot::Scalar(_) | RecordSlot::Ordering => format!("{lhs} == {rhs}"),
    }
}

pub(super) fn record_slot_equal_with_expr(lhs: &str, rhs: &str, slot: &RecordSlot) -> String {
    if slot.is_go_comparable() {
        return format!("{lhs} == {rhs}");
    }
    match slot {
        RecordSlot::Scalar(Native::Float) => {
            format!("flickrt.EqualFloat({lhs}, {rhs}, strictZero)")
        }
        RecordSlot::Scalar(Native::Float32) => {
            format!("flickrt.EqualFloat32({lhs}, {rhs}, strictZero)")
        }
        RecordSlot::Scalar(Native::BigInt) => format!("flickrt.EqBigInt({lhs}, {rhs})"),
        RecordSlot::Record(r) => record_inline_equal_with(lhs, rhs, r),
        RecordSlot::Adt(a) => format!("{}({lhs}, {rhs}, strictZero)", a.equal_with_fn()),
        RecordSlot::Tuple(t) => format!("{}({lhs}, {rhs}, strictZero)", t.equal_with_fn()),
        RecordSlot::List(elem) => {
            if elem.contains_value() {
                format!(
                    "flickrt.EqualWith({}, {}, strictZero)",
                    list_box_expr(lhs, elem),
                    list_box_expr(rhs, elem)
                )
            } else {
                list_equal_with_expr(lhs, rhs, elem)
            }
        }
        RecordSlot::Value => format!("flickrt.EqualWith({lhs}, {rhs}, strictZero)"),
        RecordSlot::Scalar(_) | RecordSlot::Ordering => format!("{lhs} == {rhs}"),
    }
}

pub(super) fn tuple_slot_box_expr(expr: &str, slot: &TupleSlot) -> String {
    match slot {
        TupleSlot::Value | TupleSlot::Scalar(_) | TupleSlot::Record(_) => expr.to_owned(),
        TupleSlot::Ordering => format!("flickrt.BoxOrdering({expr})"),
        TupleSlot::Opt(r) => opt_box_expr(expr, r),
        TupleSlot::Adt(a) => format!("{}({expr})", a.box_fn()),
        TupleSlot::Tuple(t) => format!("{}({expr})", t.box_fn()),
        TupleSlot::List(elem) => list_box_expr(expr, elem),
    }
}

pub(super) fn tuple_slot_unbox_expr(expr: &str, slot: &TupleSlot) -> String {
    match slot {
        TupleSlot::Value => expr.to_owned(),
        TupleSlot::Scalar(n) => format!("flickrt.Field{}({expr})", n.name()),
        TupleSlot::Ordering => format!("flickrt.FieldOrdering({expr})"),
        TupleSlot::Opt(r) => opt_unbox_expr(expr, r),
        TupleSlot::Record(r) => format!("{}({expr})", r.unbox_fn()),
        TupleSlot::Adt(a) => format!("{}({expr})", a.unbox_fn()),
        TupleSlot::Tuple(t) => format!("{}({expr})", t.unbox_fn()),
        TupleSlot::List(elem) => list_unbox_expr(expr, elem, true),
    }
}

pub(super) fn tuple_slot_eq_expr(lhs: &str, rhs: &str, slot: &TupleSlot) -> String {
    if slot.is_go_comparable() {
        return format!("{lhs} == {rhs}");
    }
    match slot {
        TupleSlot::Value => format!("flickrt.Equals({lhs}, {rhs})"),
        TupleSlot::Scalar(Native::Float) => format!("flickrt.EqFloat({lhs}, {rhs})"),
        TupleSlot::Scalar(Native::Float32) => format!("flickrt.EqFloat32({lhs}, {rhs})"),
        TupleSlot::Scalar(Native::BigInt) => format!("flickrt.EqBigInt({lhs}, {rhs})"),
        TupleSlot::Opt(r) => opt_eq_expr(lhs, rhs, r),
        TupleSlot::Record(r) => format!("{}({lhs}, {rhs})", r.eq_fn()),
        TupleSlot::Adt(a) => format!("{}({lhs}, {rhs})", a.eq_fn()),
        TupleSlot::Tuple(t) => format!("{}({lhs}, {rhs})", t.eq_fn()),
        TupleSlot::List(elem) => {
            if elem.contains_value() {
                format!(
                    "flickrt.Equals({}, {})",
                    list_box_expr(lhs, elem),
                    list_box_expr(rhs, elem)
                )
            } else {
                list_eq_expr(lhs, rhs, elem)
            }
        }
        TupleSlot::Scalar(_) | TupleSlot::Ordering => format!("{lhs} == {rhs}"),
    }
}

pub(super) fn tuple_slot_equal_with_expr(lhs: &str, rhs: &str, slot: &TupleSlot) -> String {
    if slot.is_go_comparable() {
        return format!("{lhs} == {rhs}");
    }
    match slot {
        TupleSlot::Value => format!("flickrt.EqualWith({lhs}, {rhs}, strictZero)"),
        TupleSlot::Scalar(Native::Float) => format!("flickrt.EqualFloat({lhs}, {rhs}, strictZero)"),
        TupleSlot::Scalar(Native::Float32) => {
            format!("flickrt.EqualFloat32({lhs}, {rhs}, strictZero)")
        }
        TupleSlot::Scalar(Native::BigInt) => format!("flickrt.EqBigInt({lhs}, {rhs})"),
        TupleSlot::Opt(r) => opt_equal_with_expr(lhs, rhs, r),
        TupleSlot::Record(r) => record_inline_equal_with(lhs, rhs, r),
        TupleSlot::Adt(a) => format!("{}({lhs}, {rhs}, strictZero)", a.equal_with_fn()),
        TupleSlot::Tuple(t) => format!("{}({lhs}, {rhs}, strictZero)", t.equal_with_fn()),
        TupleSlot::List(elem) => {
            if elem.contains_value() {
                format!(
                    "flickrt.EqualWith({}, {}, strictZero)",
                    list_box_expr(lhs, elem),
                    list_box_expr(rhs, elem)
                )
            } else {
                list_equal_with_expr(lhs, rhs, elem)
            }
        }
        TupleSlot::Scalar(_) | TupleSlot::Ordering => format!("{lhs} == {rhs}"),
    }
}

pub(super) fn tuple_slot_cmp_expr(lhs: &str, rhs: &str, slot: &TupleSlot) -> String {
    match slot {
        TupleSlot::Value => unreachable!("Value slots use compiled Flick Ord dictionaries"),
        TupleSlot::Scalar(n) => format!("flickrt.Ord{}({lhs}, {rhs})", n.name()),
        TupleSlot::Ordering => format!("flickrt.OrdOrdering({lhs}, {rhs})"),
        TupleSlot::Opt(r) => opt_cmp_expr(lhs, rhs, r),
        TupleSlot::Record(r) => format!("{}({lhs}, {rhs})", r.cmp_fn()),
        TupleSlot::Adt(a) => format!("{}({lhs}, {rhs})", a.cmp_fn()),
        TupleSlot::Tuple(t) => format!("{}({lhs}, {rhs})", t.cmp_fn()),
        TupleSlot::List(elem) => list_cmp_expr(lhs, rhs, elem),
    }
}

pub(super) fn tuple_slot_hash_expr(expr: &str, slot: &TupleSlot) -> String {
    match slot {
        TupleSlot::Value => unreachable!("Value slots use compiled Flick Hash dictionaries"),
        TupleSlot::Scalar(n) => format!("flickrt.Hash{}({expr})", n.name()),
        TupleSlot::Ordering => format!("flickrt.HashOrdering({expr})"),
        TupleSlot::Opt(r) => opt_hash_expr(expr, r),
        TupleSlot::Record(r) => format!("{}({expr})", r.hash_fn()),
        TupleSlot::Adt(a) => format!("{}({expr})", a.hash_fn()),
        TupleSlot::Tuple(t) => format!("{}({expr})", t.hash_fn()),
        TupleSlot::List(elem) => list_hash_expr(expr, elem),
    }
}

pub(super) fn tuple_slot_show_expr(expr: &str, slot: &TupleSlot) -> String {
    match slot {
        TupleSlot::Value => unreachable!("Value slots use compiled Flick Show dictionaries"),
        TupleSlot::Scalar(n) => format!("flickrt.Show{}({expr})", n.name()),
        TupleSlot::Ordering => format!("flickrt.ShowOrdering({expr})"),
        TupleSlot::Opt(r) => opt_show_expr(expr, r),
        TupleSlot::Record(r) => format!("{}({expr})", r.show_fn()),
        TupleSlot::Adt(a) => format!("{}({expr})", a.show_fn()),
        TupleSlot::Tuple(t) => format!("{}({expr})", t.show_fn()),
        TupleSlot::List(elem) => list_show_expr(expr, elem),
    }
}
