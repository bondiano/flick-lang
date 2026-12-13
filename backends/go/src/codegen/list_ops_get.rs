//! `List.get` and `Option`-wrapping helpers for both typed Go slices (`[]T`)
//! and erased `flickrt.Value` lists.

use flick_pretty::{Document, DocumentArena};

use super::go_type::{GoType, OptPayload, OptRepr};
use super::layout::{Code, call};
use super::list_typed::{list_box_expr, list_unbox_expr};
use super::slot_opt_ops::{opt_as_fn, opt_box_expr};

pub(super) fn emit_get_opt<'a>(
    a: &'a DocumentArena<'a>,
    idx: Document<'a>,
    xs: Document<'a>,
    elem: &GoType,
    repr: &OptRepr,
) -> Code<'a> {
    match repr {
        OptRepr::BoolSentinel => Code::call(call(a, "flickrt.ListGetBool", [idx, xs])),
        OptRepr::Flag(_) => slice_opt(a, call(a, "flickrt.ListGetOpt", [idx, xs]), elem, repr),
        OptRepr::RefSentinel => {
            let box_fn = elem_value_box_fn(elem);
            Code::call(call(
                a,
                "flickrt.ListGetRef",
                [idx, xs, a.text(a.alloc_str(&box_fn))],
            ))
        }
    }
}

/// Emits an O(1) index into an erased `flickrt.Value` list, unboxing only the
/// accessed element into `repr` instead of converting the entire list.
pub(super) fn emit_get_value_opt<'a>(
    a: &'a DocumentArena<'a>,
    idx: Document<'a>,
    xs: Document<'a>,
    repr: &OptRepr,
) -> Code<'a> {
    match repr {
        OptRepr::BoolSentinel => Code::call(call(a, "flickrt.ListGetValueBool", [idx, xs])),
        OptRepr::RefSentinel => Code::call(call(a, "flickrt.ListGetValueRef", [idx, xs])),
        OptRepr::Flag(OptPayload::Int) => Code::call(call(a, "flickrt.ListGetValueInt", [idx, xs])),
        OptRepr::Flag(OptPayload::Float) => {
            Code::call(call(a, "flickrt.ListGetValueFloat", [idx, xs]))
        }
        OptRepr::Flag(OptPayload::String) => {
            Code::call(call(a, "flickrt.ListGetValueString", [idx, xs]))
        }
        OptRepr::Flag(OptPayload::Value) => {
            Code::call(call(a, "flickrt.ListGetValueAny", [idx, xs]))
        }
        OptRepr::Flag(OptPayload::Ordering) => Code::call(call(
            a,
            "flickrt.ListGetValueOpt",
            [idx, xs, a.text("flickrt.AsOrdering")],
        )),
        OptRepr::Flag(OptPayload::BigInt) => Code::call(call(
            a,
            "flickrt.ListGetValueOpt",
            [idx, xs, a.text("flickrt.AsBigInt")],
        )),
        OptRepr::Flag(OptPayload::Adt(adt)) => Code::call(call(
            a,
            "flickrt.ListGetValueOpt",
            [idx, xs, a.text(a.alloc_str(&adt.unbox_fn()))],
        )),
        OptRepr::Flag(OptPayload::Record(r)) => Code::call(call(
            a,
            "flickrt.ListGetValueOpt",
            [idx, xs, a.text(a.alloc_str(&r.unbox_fn()))],
        )),
        OptRepr::Flag(OptPayload::Tuple(t)) => Code::call(call(
            a,
            "flickrt.ListGetValueOpt",
            [idx, xs, a.text(a.alloc_str(&t.unbox_fn()))],
        )),
        OptRepr::Flag(OptPayload::List(elem)) => {
            let fn_s = format!(
                "func(v flickrt.Value) []{} {{ return {} }}",
                elem.go_type(),
                list_unbox_expr("v", elem, false)
            );
            Code::call(call(
                a,
                "flickrt.ListGetValueOpt",
                [idx, xs, a.text(a.alloc_str(&fn_s))],
            ))
        }
        OptRepr::Flag(OptPayload::Nested(inner)) => {
            let fn_s = opt_as_fn(inner);
            Code::call(call(
                a,
                "flickrt.ListGetValueOpt",
                [idx, xs, a.text(a.alloc_str(&fn_s))],
            ))
        }
    }
}

/// `opt`, the `Opt[T]` a slice helper returns for an element of type `elem`,
/// in the representation `repr`. An `Option` of a scalar without a typed
/// payload of its own, such as `Int64`, holds the boxed element instead.
pub(super) fn slice_opt<'a>(
    a: &'a DocumentArena<'a>,
    opt: Document<'a>,
    elem: &GoType,
    repr: &OptRepr,
) -> Code<'a> {
    let OptRepr::Flag(OptPayload::Value) = repr else {
        return Code::call(opt);
    };
    let box_fn = a.text(a.alloc_str(&elem_value_box_fn(elem)));
    // `OptFlagMap` returns an unnamed struct of `Opt`'s layout; convert it back.
    let boxed = call(a, "flickrt.OptFlagMap", [opt, box_fn]);
    Code::call(call(a, "flickrt.Opt[flickrt.Value]", [boxed]))
}

pub(super) fn elem_value_box_fn(elem: &GoType) -> String {
    match elem {
        GoType::Scalar(_) | GoType::Record(_) => {
            format!("func(v {}) flickrt.Value {{ return v }}", elem.go_type())
        }
        GoType::Ordering => "flickrt.BoxOrdering".to_owned(),
        GoType::Adt(a) => a.box_fn(),
        GoType::Tuple(t) => t.box_fn(),
        GoType::Opt(r) => format!(
            "func(v {}) flickrt.Value {{ return {} }}",
            r.go_type(),
            opt_box_expr("v", r)
        ),
        GoType::List(inner) => format!(
            "func(v {}) flickrt.Value {{ return {} }}",
            elem.go_type(),
            list_box_expr("v", inner)
        ),
        GoType::Fun(_) => unreachable!("functions are not typed slice elements"),
    }
}
