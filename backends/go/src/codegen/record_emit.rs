//! Emission of `record_types.go`: Go struct declarations, `flickrt.RecordView`
//! and `flickrt.RecordEqual` methods, typed `Eq_R_*` equality, `As_R_*`
//! runtime-boundary adapters, and on-demand `Cmp_R_*` / `Hash_R_*` / `Show_R_*`
//! helpers for every closed record shape in a program.

use std::collections::BTreeMap;
use std::fmt::{self, Write};

use super::adt::AdtOps;
use super::list_typed::{list_cmp_expr, list_hash_expr, list_show_expr};
use super::names;
use super::record::{RecordShape, RecordSlot, equal_with_expr};
use super::slot_ops::{record_slot_box_expr, record_slot_eq_expr, record_slot_unbox_expr};
use crate::inline::uses_package_ident;

/// Emits `record_types.go` declaring every closed record shape reached by the program.
pub(super) fn file(shapes: &BTreeMap<RecordShape, AdtOps>) -> String {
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

fn write_shape(go: &mut String, shape: &RecordShape, ops: AdtOps) -> fmt::Result {
    let ty = shape.go_type();
    let keys_var = format!("k_{ty}");
    let as_fn = shape.unbox_fn();
    if shape.fields.is_empty() {
        write!(
            go,
            "\ntype {ty} struct{{}}\n\n\
             var {keys_var} = []string{{}}\n\n\
             func ({ty}) Get(string) flickrt.Value {{ return nil }}\n\n\
             func ({ty}) Lookup(string) (flickrt.Value, bool) {{ return nil, false }}\n\n\
             func ({ty}) Keys() []string {{ return {keys_var} }}\n\n\
             func ({ty}) Len() int {{ return 0 }}\n\n\
             func ({ty}) At(int) flickrt.Value {{ return nil }}\n\n\
             func ({ty}) EqualRecord(other flickrt.Value, _ bool) (bool, bool) {{\n\
             \t_, ok := other.({ty})\n\treturn ok, ok\n}}\n\n\
             func {as_fn}(v flickrt.Value) {ty} {{\n\
             \tif r, ok := v.({ty}); ok {{\n\t\treturn r\n\t}}\n\
             \tif v != nil {{\n\t\t_ = flickrt.AsRecord(v)\n\t}}\n\
             \treturn {ty}{{}}\n}}\n",
        )?;
        return write_ops(go, shape, ops);
    }

    let mut order: Vec<usize> = (0..shape.fields.len()).collect();
    order.sort_by_key(|&i| (shape.fields[i].1.layout_rank(), i));
    writeln!(go, "\ntype {ty} struct {{")?;
    for i in order {
        let go_ty = shape.fields[i].1.go_type();
        writeln!(go, "\tf{i} {go_ty}")?;
    }
    writeln!(go, "}}")?;

    let quoted: Vec<String> = shape.fields.iter().map(|(l, _)| names::string(l)).collect();
    writeln!(go, "\nvar {keys_var} = []string{{{}}}", quoted.join(", "))?;
    write_view_methods(go, shape, &ty, &keys_var, &quoted)?;
    write_eq_and_adapter(go, shape, &ty, &as_fn, &quoted)?;
    write_ops(go, shape, ops)
}

fn write_view_methods(
    go: &mut String,
    shape: &RecordShape,
    ty: &str,
    keys_var: &str,
    quoted: &[String],
) -> fmt::Result {
    writeln!(
        go,
        "\nfunc (r {ty}) Get(k string) flickrt.Value {{\n\tswitch k {{"
    )?;
    for (i, q) in quoted.iter().enumerate() {
        let val = record_slot_box_expr(&format!("r.f{i}"), &shape.fields[i].1);
        writeln!(go, "\tcase {q}:\n\t\treturn {val}")?;
    }
    writeln!(go, "\t}}\n\treturn nil\n}}")?;

    writeln!(
        go,
        "\nfunc (r {ty}) Lookup(k string) (flickrt.Value, bool) {{\n\tswitch k {{"
    )?;
    for (i, q) in quoted.iter().enumerate() {
        let val = record_slot_box_expr(&format!("r.f{i}"), &shape.fields[i].1);
        writeln!(go, "\tcase {q}:\n\t\treturn {val}, true")?;
    }
    writeln!(go, "\t}}\n\treturn nil, false\n}}")?;

    writeln!(go, "\nfunc ({ty}) Keys() []string {{ return {keys_var} }}")?;
    writeln!(go, "\nfunc ({ty}) Len() int {{ return {} }}", quoted.len())?;

    writeln!(
        go,
        "\nfunc (r {ty}) At(i int) flickrt.Value {{\n\tswitch i {{"
    )?;
    for (i, (_, field_ty)) in shape.fields.iter().take(quoted.len()).enumerate() {
        let val = record_slot_box_expr(&format!("r.f{i}"), field_ty);
        writeln!(go, "\tcase {i}:\n\t\treturn {val}")?;
    }
    writeln!(go, "\t}}\n\treturn nil\n}}")
}

fn write_eq_and_adapter(
    go: &mut String,
    shape: &RecordShape,
    ty: &str,
    as_fn: &str,
    quoted: &[String],
) -> fmt::Result {
    let eq_parts: Vec<String> = shape
        .fields
        .iter()
        .enumerate()
        .map(|(i, (_, slot))| equal_with_expr(&format!("r.f{i}"), &format!("q.f{i}"), slot))
        .collect();
    writeln!(
        go,
        "\nfunc (r {ty}) EqualRecord(other flickrt.Value, strictZero bool) (bool, bool) {{\n\
         \tq, ok := other.({ty})\n\
         \tif !ok {{\n\t\treturn false, false\n\t}}\n\
         \treturn {}, true\n}}",
        eq_parts.join(" && ")
    )?;

    if !shape.is_go_comparable() {
        let eq_fn = shape.eq_fn();
        let parts: Vec<String> = shape
            .fields
            .iter()
            .enumerate()
            .map(|(i, (_, slot))| record_slot_eq_expr(&format!("a.f{i}"), &format!("b.f{i}"), slot))
            .collect();
        writeln!(
            go,
            "\nfunc {eq_fn}(a, b {ty}) bool {{\n\treturn {}\n}}",
            parts.join(" && ")
        )?;
    }

    let slow_fn = format!("asSlow_{ty}");
    writeln!(
        go,
        "\nfunc {as_fn}(v flickrt.Value) {ty} {{\n\
         \tif r, ok := v.({ty}); ok {{\n\t\treturn r\n\t}}\n\
         \treturn {slow_fn}(v)\n}}\n\n\
         func {slow_fn}(v flickrt.Value) {ty} {{\n\
         \tif v == nil {{\n\t\treturn {ty}{{}}\n\t}}\n\
         \trv := flickrt.AsRecord(v)\n\
         \treturn {ty}{{"
    )?;
    for (i, ((_, slot), q)) in shape.fields.iter().zip(quoted).enumerate() {
        let unboxed = record_slot_unbox_expr(&format!("rv.Get({q})"), slot);
        writeln!(go, "\t\tf{i}: {unboxed},")?;
    }
    writeln!(go, "\t}}\n}}")
}

fn record_utf16_order(rec: &RecordShape) -> Vec<usize> {
    let mut order: Vec<usize> = (0..rec.fields.len()).collect();
    order.sort_by(|&a, &b| {
        rec.fields[a]
            .0
            .encode_utf16()
            .cmp(rec.fields[b].0.encode_utf16())
    });
    order
}

fn write_ops(go: &mut String, rec: &RecordShape, ops: AdtOps) -> fmt::Result {
    if ops.has(AdtOps::ORD) {
        write_record_cmp(go, rec)?;
    }
    if ops.has(AdtOps::HASH) {
        write_record_hash(go, rec)?;
    }
    if ops.has(AdtOps::SHOW) {
        write_record_show(go, rec)?;
    }
    Ok(())
}

fn write_record_cmp(go: &mut String, rec: &RecordShape) -> fmt::Result {
    let ty = rec.go_type();
    let cmp_fn = rec.cmp_fn();
    writeln!(go, "\nfunc {cmp_fn}(a, b {ty}) int8 {{")?;
    for i in record_utf16_order(rec) {
        let cmp = match &rec.fields[i].1 {
            RecordSlot::Scalar(n) => format!("flickrt.Ord{}(a.f{i}, b.f{i})", n.name()),
            RecordSlot::Ordering => format!("flickrt.OrdOrdering(a.f{i}, b.f{i})"),
            RecordSlot::Record(r) => format!("{}(a.f{i}, b.f{i})", r.cmp_fn()),
            RecordSlot::Adt(a) => format!("{}(a.f{i}, b.f{i})", a.cmp_fn()),
            RecordSlot::Tuple(t) => format!("{}(a.f{i}, b.f{i})", t.cmp_fn()),
            RecordSlot::List(elem) => list_cmp_expr(&format!("a.f{i}"), &format!("b.f{i}"), elem),
            RecordSlot::Value => unreachable!("derived Record Ord has no Value slots"),
        };
        writeln!(go, "\tif c := {cmp}; c != 0 {{\n\t\treturn c\n\t}}")?;
    }
    writeln!(go, "\treturn 0\n}}")
}

fn write_record_hash(go: &mut String, rec: &RecordShape) -> fmt::Result {
    let ty = rec.go_type();
    let hash_fn = rec.hash_fn();
    writeln!(go, "\nfunc {hash_fn}(v {ty}) int32 {{\n\th := int32(11)")?;
    for i in record_utf16_order(rec) {
        let h = match &rec.fields[i].1 {
            RecordSlot::Scalar(n) => format!("flickrt.Hash{}(v.f{i})", n.name()),
            RecordSlot::Ordering => format!("flickrt.HashOrdering(v.f{i})"),
            RecordSlot::Record(r) => format!("{}(v.f{i})", r.hash_fn()),
            RecordSlot::Adt(a) => format!("{}(v.f{i})", a.hash_fn()),
            RecordSlot::Tuple(t) => format!("{}(v.f{i})", t.hash_fn()),
            RecordSlot::List(elem) => list_hash_expr(&format!("v.f{i}"), elem),
            RecordSlot::Value => unreachable!("derived Record Hash has no Value slots"),
        };
        writeln!(go, "\th = flickrt.CombineHash(h, {h})")?;
    }
    writeln!(go, "\treturn h\n}}")
}

fn write_record_show(go: &mut String, rec: &RecordShape) -> fmt::Result {
    let ty = rec.go_type();
    let show_fn = rec.show_fn();
    writeln!(go, "\nfunc {show_fn}(v {ty}) string {{")?;
    let order = record_utf16_order(rec);
    if order.is_empty() {
        return writeln!(go, "\treturn \"{{  }}\"\n}}");
    }
    let mut parts = Vec::with_capacity(order.len());
    for i in order {
        let label = &rec.fields[i].0;
        let shown = match &rec.fields[i].1 {
            RecordSlot::Scalar(n) => format!("flickrt.Show{}(v.f{i})", n.name()),
            RecordSlot::Ordering => format!("flickrt.ShowOrdering(v.f{i})"),
            RecordSlot::Record(r) => format!("{}(v.f{i})", r.show_fn()),
            RecordSlot::Adt(a) => format!("{}(v.f{i})", a.show_fn()),
            RecordSlot::Tuple(t) => format!("{}(v.f{i})", t.show_fn()),
            RecordSlot::List(elem) => list_show_expr(&format!("v.f{i}"), elem),
            RecordSlot::Value => unreachable!("derived Record Show has no Value slots"),
        };
        parts.push(format!(
            "{} + {shown}",
            names::string(&format!("{label} = "))
        ));
    }
    writeln!(
        go,
        "\treturn \"{{ \" + {} + \" }}\"\n}}",
        parts.join(" + \", \" + ")
    )
}
