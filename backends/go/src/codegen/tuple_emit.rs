//! Emission of `tuple_types.go`: Go value structs, `Box_Tup_*` / `As_Tup_*`
//! `[]flickrt.Value` boundary adapters, and typed `Eq_Tup_*` / `EqualWith_Tup_*`
//! / `Cmp_Tup_*` / `Hash_Tup_*` / `Show_Tup_*` helpers for concrete tuples.

use std::collections::BTreeMap;
use std::fmt::{self, Write};

use flick_ir::{Constructor, Expr, ExprKind, IrType};
use flick_pretty::docvec;

use super::Gen;
use super::adt::AdtOps;
use super::go_type::{GoType, Typed, Want};
use super::layout::{Code, list};
use super::slot_ops::{
    tuple_slot_box_expr, tuple_slot_cmp_expr, tuple_slot_eq_expr, tuple_slot_equal_with_expr,
    tuple_slot_hash_expr, tuple_slot_show_expr, tuple_slot_unbox_expr,
};
use super::tuple::{OrdCon, TupleShape, ord_con_of};
use crate::inline::uses_package_ident;

/// Emits `tuple_types.go` declaring every reached concrete tuple value struct.
pub(super) fn file(shapes: &BTreeMap<TupleShape, AdtOps>) -> String {
    let mut body = String::new();
    for (shape, ops) in shapes {
        let _ = write_shape(&mut body, shape, *ops);
    }
    let header = if uses_package_ident(&body, "big") {
        "package main\n\nimport \"math/big\"\nimport \"flick.app/flickrt\"\n"
    } else {
        "package main\n\nimport \"flick.app/flickrt\"\n"
    };
    format!("{header}{body}")
}

fn write_shape(go: &mut String, shape: &TupleShape, ops: AdtOps) -> fmt::Result {
    let ty = shape.go_type();
    let mut order: Vec<usize> = (0..shape.fields.len()).collect();
    order.sort_by_key(|&i| (shape.fields[i].layout_rank(), i));
    writeln!(go, "\ntype {ty} struct {{")?;
    for i in order {
        writeln!(go, "\tf{i} {}", shape.fields[i].go_type())?;
    }
    writeln!(go, "}}")?;

    let box_fn = shape.box_fn();
    let boxed: Vec<String> = shape
        .fields
        .iter()
        .enumerate()
        .map(|(i, slot)| tuple_slot_box_expr(&format!("v.f{i}"), slot))
        .collect();
    writeln!(
        go,
        "\nfunc {box_fn}(v {ty}) flickrt.Value {{\n\treturn []flickrt.Value{{{}}}\n}}",
        boxed.join(", ")
    )?;

    let as_fn = shape.unbox_fn();
    writeln!(
        go,
        "\nfunc {as_fn}(v flickrt.Value) {ty} {{\n\
         \tif v == nil {{\n\t\treturn {ty}{{}}\n\t}}\n\
         \txs := v.([]flickrt.Value)\n\
         \treturn {ty}{{"
    )?;
    for (i, slot) in shape.fields.iter().enumerate() {
        let unboxed = tuple_slot_unbox_expr(&format!("xs[{i}]"), slot);
        writeln!(go, "\t\tf{i}: {unboxed},")?;
    }
    writeln!(go, "\t}}\n}}")?;

    if !shape.is_go_comparable() {
        write_eq(go, shape, &ty, false)?;
    }
    if ops.has(AdtOps::EQ_WITH) {
        write_eq(go, shape, &ty, true)?;
    }
    if ops.has(AdtOps::ORD) {
        write_cmp(go, shape, &ty)?;
    }
    if ops.has(AdtOps::HASH) {
        write_hash(go, shape, &ty)?;
    }
    if ops.has(AdtOps::SHOW) {
        write_show(go, shape, &ty)?;
    }
    Ok(())
}

fn write_eq(go: &mut String, shape: &TupleShape, ty: &str, strict_param: bool) -> fmt::Result {
    let (fn_name, params) = if strict_param {
        (shape.equal_with_fn(), format!("a, b {ty}, strictZero bool"))
    } else {
        (shape.eq_fn(), format!("a, b {ty}"))
    };
    let parts: Vec<String> = shape
        .fields
        .iter()
        .enumerate()
        .map(|(i, slot)| {
            let lhs = format!("a.f{i}");
            let rhs = format!("b.f{i}");
            if strict_param {
                tuple_slot_equal_with_expr(&lhs, &rhs, slot)
            } else {
                tuple_slot_eq_expr(&lhs, &rhs, slot)
            }
        })
        .collect();
    writeln!(
        go,
        "\nfunc {fn_name}({params}) bool {{\n\treturn {}\n}}",
        parts.join(" && ")
    )
}

fn write_cmp(go: &mut String, shape: &TupleShape, ty: &str) -> fmt::Result {
    let cmp_fn = shape.cmp_fn();
    writeln!(go, "\nfunc {cmp_fn}(a, b {ty}) int8 {{")?;
    for (i, slot) in shape.fields.iter().enumerate() {
        let cmp = tuple_slot_cmp_expr(&format!("a.f{i}"), &format!("b.f{i}"), slot);
        writeln!(go, "\tif c := {cmp}; c != 0 {{\n\t\treturn c\n\t}}")?;
    }
    writeln!(go, "\treturn 0\n}}")
}

fn write_hash(go: &mut String, shape: &TupleShape, ty: &str) -> fmt::Result {
    let hash_fn = shape.hash_fn();
    writeln!(go, "\nfunc {hash_fn}(v {ty}) int32 {{\n\th := int32(11)")?;
    for (i, slot) in shape.fields.iter().enumerate() {
        let h = tuple_slot_hash_expr(&format!("v.f{i}"), slot);
        writeln!(go, "\th = flickrt.CombineHash(h, {h})")?;
    }
    writeln!(go, "\treturn h\n}}")
}

fn write_show(go: &mut String, shape: &TupleShape, ty: &str) -> fmt::Result {
    let show_fn = shape.show_fn();
    let parts: Vec<String> = shape
        .fields
        .iter()
        .enumerate()
        .map(|(i, slot)| tuple_slot_show_expr(&format!("v.f{i}"), slot))
        .collect();
    writeln!(
        go,
        "\nfunc {show_fn}(v {ty}) string {{\n\treturn \"(\" + {} + \")\"\n}}",
        parts.join(" + \", \" + ")
    )
}

impl<'a> Gen<'a> {
    pub(super) fn ord_con(&self, c: &Constructor) -> Option<OrdCon> {
        ord_con_of(self.input.lang, c)
    }

    pub(super) fn tuple_shape_of(&self, ty: Option<&IrType>) -> Option<TupleShape> {
        let decls = self.decls?;
        TupleShape::of(self.input.lang, decls, ty)
    }

    pub(super) fn register_tuple(&mut self, shape: &TupleShape) {
        self.tuple_shapes.entry(shape.clone()).or_default();
    }

    pub(super) fn register_tuple_ops(&mut self, shape: &TupleShape, ops: AdtOps) {
        self.tuple_shapes
            .entry(shape.clone())
            .or_default()
            .merge(ops);
    }

    pub(super) fn try_ord_con(&mut self, e: &Expr, want: Want<'_>) -> Option<Typed<'a>> {
        let ExprKind::Con(c) = &e.kind else {
            return None;
        };
        let oc = self.ord_con(c)?;
        let a = self.a;
        Some(match want {
            Want::Any | Want::Exact(GoType::Ordering) => Typed {
                code: Code::leaf(a, oc.go_lit()),
                ty: Some(GoType::Ordering),
            },
            Want::Value | Want::Exact(_) => Typed {
                code: Code::leaf(a, oc.erased_singleton()),
                ty: None,
            },
        })
    }

    pub(super) fn tuple_typed(&mut self, e: &Expr, items: &[Expr], want: Want<'_>) -> Typed<'a> {
        let a = self.a;
        let target = match want {
            Want::Exact(GoType::Tuple(s)) if s.fields.len() == items.len() => Some(s.clone()),
            Want::Any => self
                .tuple_shape_of(e.ty.as_deref())
                .filter(|s| s.fields.len() == items.len()),
            Want::Value | Want::Exact(_) => None,
        };
        let Some(shape) = target else {
            let exprs: Vec<&Expr> = items.iter().collect();
            let values = self.ordered(&exprs).into_iter().map(|v| v.doc);
            return Typed {
                code: list(a, "[]flickrt.Value{", values, "}").into(),
                ty: None,
            };
        };
        self.register_tuple(&shape);
        let exprs: Vec<&Expr> = items.iter().collect();
        let wants: Vec<Option<GoType>> =
            shape.fields.iter().map(|s| Some(s.to_go_type())).collect();
        let go = self.ordered_into(&exprs, &wants);
        let ty = a.alloc_str(&shape.go_type());
        let fields = go
            .into_iter()
            .enumerate()
            .map(|(i, v)| docvec![a, "f", i, ": ", v.doc]);
        Typed {
            code: list(a, docvec![a, ty, "{"], fields, "}").into(),
            ty: Some(GoType::Tuple(shape)),
        }
    }
}
