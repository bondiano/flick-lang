//! Emission of `schema_json.go`: top-level driver, shared helpers, and typed
//! JSON encoders (`WriteJSON_*`, `EncodeJSON_*`, `WriteJSONAny_*`).

use std::collections::BTreeMap;
use std::fmt::{self, Write};

use super::go_type::{GoType, OptRepr};
use super::list_typed::{list_box_expr, list_unbox_expr};
use super::names;
use super::schema_json_parse_emit::{emit_parse_fn, emit_parse_top_fn};
use super::schema_json_val_emit::emit_decode_val_fn;
use super::schema_plan::{SchemaJsonOps, SchemaPlan};
use super::slot_opt_ops::{opt_box_expr, opt_unbox_expr};
use crate::inline::uses_package_ident;

const INTERNAL_WRITE: u8 = 1 << 0;
const INTERNAL_ENCODE: u8 = 1 << 1;
const INTERNAL_WRITE_ANY: u8 = 1 << 2;
const INTERNAL_PARSE: u8 = 1 << 3;
const INTERNAL_PARSE_TOP: u8 = 1 << 4;
const INTERNAL_DECODE_VAL: u8 = 1 << 5;

/// Emits `schema_json.go` for all reached `(SchemaPlan, SchemaJsonOps)` entries.
pub(super) fn file(plans: &BTreeMap<SchemaPlan, SchemaJsonOps>) -> String {
    let mut closed: BTreeMap<SchemaPlan, u8> = BTreeMap::new();
    for (plan, ops) in plans {
        let mut flags = 0u8;
        if ops.has(SchemaJsonOps::ENCODE) {
            flags |= INTERNAL_ENCODE | INTERNAL_WRITE;
        }
        if ops.has(SchemaJsonOps::WRITE_ANY) {
            flags |= INTERNAL_WRITE_ANY | INTERNAL_WRITE;
        }
        if ops.has(SchemaJsonOps::PARSE_DECODE) {
            flags |= INTERNAL_PARSE_TOP | INTERNAL_PARSE;
        }
        if ops.has(SchemaJsonOps::DECODE_VAL) {
            flags |= INTERNAL_DECODE_VAL;
        }
        add_plan_closure(&mut closed, plan, flags);
    }

    let mut body = String::new();
    for (plan, &flags) in &closed {
        if flags & INTERNAL_WRITE != 0 {
            let _ = emit_write_fn(&mut body, plan);
        }
        if flags & INTERNAL_ENCODE != 0 {
            let _ = emit_encode_fn(&mut body, plan);
        }
        if flags & INTERNAL_WRITE_ANY != 0 {
            let _ = emit_write_any_fn(&mut body, plan);
        }
        if flags & INTERNAL_PARSE != 0 {
            let _ = emit_parse_fn(&mut body, plan);
        }
        if flags & INTERNAL_PARSE_TOP != 0 {
            let _ = emit_parse_top_fn(&mut body, plan);
        }
        if flags & INTERNAL_DECODE_VAL != 0 {
            let _ = emit_decode_val_fn(&mut body, plan);
        }
    }

    let mut header = String::from("package main\n\n");
    if uses_package_ident(&body, "big") {
        header.push_str("import \"math/big\"\n");
    }
    if uses_package_ident(&body, "strings") {
        header.push_str("import \"strings\"\n");
    }
    if uses_package_ident(&body, "flickrt") {
        header.push_str("import \"flick.app/flickrt\"\n");
    }
    format!("{header}{body}")
}

fn add_plan_closure(closed: &mut BTreeMap<SchemaPlan, u8>, plan: &SchemaPlan, flags: u8) {
    let entry = closed.entry(plan.clone()).or_insert(0);
    let added = flags & !*entry;
    if added == 0 {
        return;
    }
    *entry |= added;
    let child_flags = added & (INTERNAL_WRITE | INTERNAL_PARSE | INTERNAL_DECODE_VAL);
    if child_flags == 0 {
        return;
    }
    visit_compound_children(plan, &mut |child| {
        add_plan_closure(closed, child, child_flags);
    });
}

fn visit_compound_children(plan: &SchemaPlan, f: &mut impl FnMut(&SchemaPlan)) {
    let mut one = |c: &SchemaPlan| {
        if c.is_structured() {
            f(c);
        }
    };
    match plan {
        SchemaPlan::Option { inner, .. } | SchemaPlan::List(inner) => one(inner),
        SchemaPlan::Tuple { items, .. } => {
            for item in items {
                one(item);
            }
        }
        SchemaPlan::Result { err, ok, .. } => {
            one(err);
            one(ok);
        }
        SchemaPlan::Record { fields, .. } => {
            for (_, field) in fields {
                one(field);
            }
        }
        SchemaPlan::Adt { variants, .. } => {
            for v in variants {
                for field in &v.fields {
                    one(field);
                }
            }
        }
        _ => {}
    }
}

pub(super) fn box_plan_expr(expr: &str, plan: &SchemaPlan) -> String {
    match plan.go_type() {
        None | Some(GoType::Scalar(_) | GoType::Record(_)) => expr.to_owned(),
        Some(GoType::Ordering) => format!("flickrt.BoxOrdering({expr})"),
        Some(GoType::Opt(ref r)) => opt_box_expr(expr, r),
        Some(GoType::Adt(ref a)) => format!("{}({expr})", a.box_fn()),
        Some(GoType::Tuple(ref t)) => format!("{}({expr})", t.box_fn()),
        Some(GoType::List(ref elem)) => list_box_expr(expr, elem),
        Some(GoType::Fun(_)) => unreachable!("functions are not JSON schema types"),
    }
}

fn unbox_plan_expr(expr: &str, plan: &SchemaPlan) -> String {
    match plan.go_type() {
        None => expr.to_owned(),
        Some(GoType::Scalar(n)) => format!("flickrt.Field{}({expr})", n.name()),
        Some(GoType::Ordering) => format!("flickrt.FieldOrdering({expr})"),
        Some(GoType::Record(ref r)) => format!("{}({expr})", r.unbox_fn()),
        Some(GoType::Adt(ref a)) => format!("{}({expr})", a.unbox_fn()),
        Some(GoType::Tuple(ref t)) => format!("{}({expr})", t.unbox_fn()),
        Some(GoType::Opt(ref r)) => opt_unbox_expr(expr, r),
        Some(GoType::List(ref elem)) => list_unbox_expr(expr, elem, true),
        Some(GoType::Fun(_)) => unreachable!("functions are not JSON schema types"),
    }
}

pub(super) fn full_mask(n: usize) -> u64 {
    if n == 64 { u64::MAX } else { (1u64 << n) - 1 }
}

fn json_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn emit_encode_fn(go: &mut String, plan: &SchemaPlan) -> fmt::Result {
    let ty = plan.go_type_str();
    let enc = plan.encode_fn();
    let wr = plan.write_fn();
    writeln!(go, "\nfunc {enc}(v {ty}) (string, bool) {{")?;
    writeln!(go, "\tvar b strings.Builder")?;
    if let SchemaPlan::List(inner) = plan {
        let elem_bytes = inner.approx_bytes().max(2);
        if plan.go_type().is_some() {
            writeln!(go, "\tb.Grow(len(v)*{elem_bytes} + 2)")?;
        } else {
            writeln!(
                go,
                "\tif xs, ok := v.([]flickrt.Value); ok {{ b.Grow(len(xs)*{elem_bytes} + 2) }}"
            )?;
        }
    } else {
        let cap = plan.approx_bytes().clamp(16, 4096);
        writeln!(go, "\tb.Grow({cap})")?;
    }
    writeln!(go, "\tif !{wr}(&b, v) {{")?;
    writeln!(go, "\t\treturn \"\", false")?;
    writeln!(go, "\t}}")?;
    writeln!(go, "\treturn b.String(), true")?;
    writeln!(go, "}}")
}

fn emit_write_any_fn(go: &mut String, plan: &SchemaPlan) -> fmt::Result {
    let ty = plan.go_type_str();
    let any_fn = plan.write_any_fn();
    let wr = plan.write_fn();
    writeln!(
        go,
        "\nfunc {any_fn}(b *strings.Builder, v flickrt.Value) bool {{"
    )?;
    if plan.go_type().is_none() {
        writeln!(go, "\treturn {wr}(b, v)")?;
    } else {
        writeln!(go, "\tx, ok := v.({ty})")?;
        writeln!(go, "\tif !ok {{")?;
        writeln!(go, "\t\treturn false")?;
        writeln!(go, "\t}}")?;
        writeln!(go, "\treturn {wr}(b, x)")?;
    }
    writeln!(go, "}}")
}

fn emit_write_stmt(go: &mut String, indent: &str, plan: &SchemaPlan, expr: &str) -> fmt::Result {
    match plan {
        SchemaPlan::Number => {
            writeln!(
                go,
                "{indent}if !flickrt.JsonWriteFloat64(b, {expr}) {{ return false }}"
            )
        }
        SchemaPlan::Float32 => {
            writeln!(
                go,
                "{indent}if !flickrt.JsonWriteFloat32(b, {expr}) {{ return false }}"
            )
        }
        SchemaPlan::Int => writeln!(go, "{indent}flickrt.JsonWriteInt32(b, {expr})"),
        SchemaPlan::Int8 | SchemaPlan::Int16 => {
            writeln!(go, "{indent}flickrt.JsonWriteInt64(b, int64({expr}))")
        }
        SchemaPlan::Int64 => writeln!(go, "{indent}flickrt.JsonWriteInt64String(b, {expr})"),
        SchemaPlan::UInt8 | SchemaPlan::UInt16 | SchemaPlan::UInt32 => {
            writeln!(go, "{indent}flickrt.JsonWriteUint64(b, uint64({expr}))")
        }
        SchemaPlan::UInt64 => writeln!(go, "{indent}flickrt.JsonWriteUint64String(b, {expr})"),
        SchemaPlan::String => writeln!(go, "{indent}flickrt.JsonWriteString(b, {expr})"),
        SchemaPlan::Bool => writeln!(go, "{indent}flickrt.JsonWriteBool(b, {expr})"),
        SchemaPlan::BigInt => writeln!(go, "{indent}flickrt.JsonBigIntWrite(b, {expr})"),
        SchemaPlan::Decimal => {
            writeln!(
                go,
                "{indent}if !flickrt.JsonDecimalWrite(b, {expr}) {{ return false }}"
            )
        }
        SchemaPlan::Unit => writeln!(go, "{indent}b.WriteString(\"null\")"),
        _ => writeln!(
            go,
            "{indent}if !{}(b, {expr}) {{ return false }}",
            plan.write_fn()
        ),
    }
}

fn emit_write_fn(go: &mut String, plan: &SchemaPlan) -> fmt::Result {
    let ty = plan.go_type_str();
    let wr = plan.write_fn();
    writeln!(go, "\nfunc {wr}(b *strings.Builder, v {ty}) bool {{")?;
    match plan {
        SchemaPlan::Option { inner, repr } => emit_write_option(go, inner, repr.as_ref())?,
        SchemaPlan::List(inner) => emit_write_list(go, plan, inner)?,
        SchemaPlan::Tuple { shape, items } => emit_write_tuple(go, shape.is_some(), items)?,
        SchemaPlan::Result { shape, err, ok } => emit_write_result(go, shape.as_ref(), err, ok)?,
        SchemaPlan::Record { fields, .. } => emit_write_record(go, fields)?,
        SchemaPlan::Adt { shape, variants } => emit_write_adt(go, shape, variants)?,
        _ => emit_write_stmt(go, "\t", plan, "v")?,
    }
    writeln!(go, "\treturn true")?;
    writeln!(go, "}}")
}

fn emit_write_option(go: &mut String, inner: &SchemaPlan, repr: Option<&OptRepr>) -> fmt::Result {
    match repr {
        Some(OptRepr::BoolSentinel) => {
            writeln!(go, "\tif v == flickrt.OptBoolNone {{")?;
            writeln!(go, "\t\tb.WriteString(\"null\")")?;
            writeln!(go, "\t}} else {{")?;
            writeln!(go, "\t\tflickrt.JsonWriteBool(b, v == flickrt.OptBoolTrue)")?;
            writeln!(go, "\t}}")
        }
        Some(OptRepr::RefSentinel) => {
            writeln!(go, "\tif v.IsNone() {{")?;
            writeln!(go, "\t\tb.WriteString(\"null\")")?;
            writeln!(go, "\t}} else {{")?;
            let unboxed = unbox_plan_expr("v.Unwrap()", inner);
            emit_write_stmt(go, "\t\t", inner, &unboxed)?;
            writeln!(go, "\t}}")
        }
        Some(OptRepr::Flag(_)) => {
            writeln!(go, "\tif !v.Ok {{")?;
            writeln!(go, "\t\tb.WriteString(\"null\")")?;
            writeln!(go, "\t}} else {{")?;
            emit_write_stmt(go, "\t\t", inner, "v.Val")?;
            writeln!(go, "\t}}")
        }
        None => {
            writeln!(go, "\tif flickrt.IsTag(v, \"None\") {{")?;
            writeln!(go, "\t\tb.WriteString(\"null\")")?;
            writeln!(go, "\t}} else if flickrt.IsTag(v, \"Some\") {{")?;
            let unboxed = unbox_plan_expr("flickrt.Get(v, 0)", inner);
            emit_write_stmt(go, "\t\t", inner, &unboxed)?;
            writeln!(go, "\t}} else {{")?;
            writeln!(go, "\t\treturn false")?;
            writeln!(go, "\t}}")
        }
    }
}

fn emit_write_list(go: &mut String, plan: &SchemaPlan, inner: &SchemaPlan) -> fmt::Result {
    if plan.go_type().is_some() {
        writeln!(go, "\tb.WriteByte('[')")?;
        writeln!(go, "\tfor i := range v {{")?;
        writeln!(go, "\t\tif i > 0 {{ b.WriteByte(',') }}")?;
        emit_write_stmt(go, "\t\t", inner, "v[i]")?;
        writeln!(go, "\t}}")?;
        writeln!(go, "\tb.WriteByte(']')")
    } else {
        writeln!(go, "\txs, ok := v.([]flickrt.Value)")?;
        writeln!(go, "\tif !ok {{ return false }}")?;
        writeln!(go, "\tb.WriteByte('[')")?;
        writeln!(go, "\tfor i := range xs {{")?;
        writeln!(go, "\t\tif i > 0 {{ b.WriteByte(',') }}")?;
        let unboxed = unbox_plan_expr("xs[i]", inner);
        emit_write_stmt(go, "\t\t", inner, &unboxed)?;
        writeln!(go, "\t}}")?;
        writeln!(go, "\tb.WriteByte(']')")
    }
}

fn emit_write_tuple(go: &mut String, typed: bool, items: &[SchemaPlan]) -> fmt::Result {
    if !typed {
        writeln!(go, "\txs, ok := v.([]flickrt.Value)")?;
        writeln!(
            go,
            "\tif !ok || len(xs) != {} {{ return false }}",
            items.len()
        )?;
    }
    writeln!(go, "\tb.WriteByte('[')")?;
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            writeln!(go, "\tb.WriteByte(',')")?;
        }
        let expr = if typed {
            format!("v.f{i}")
        } else {
            unbox_plan_expr(&format!("xs[{i}]"), item)
        };
        emit_write_stmt(go, "\t", item, &expr)?;
    }
    writeln!(go, "\tb.WriteByte(']')")
}

fn emit_write_record(go: &mut String, fields: &[(String, SchemaPlan)]) -> fmt::Result {
    if fields.is_empty() {
        return writeln!(go, "\tb.WriteString(\"{{}}\")");
    }
    for (i, (label, f_plan)) in fields.iter().enumerate() {
        let prefix = if i == 0 {
            format!("{{{}:", json_quote(label))
        } else {
            format!(",{}:", json_quote(label))
        };
        writeln!(go, "\tb.WriteString({})", names::string(&prefix))?;
        emit_write_stmt(go, "\t", f_plan, &format!("v.f{i}"))?;
    }
    writeln!(go, "\tb.WriteByte('}}')")
}

fn emit_write_adt(
    go: &mut String,
    shape: &super::adt::AdtShape,
    variants: &[super::schema_plan::AdtPlanVariant],
) -> fmt::Result {
    let disc = shape.has_discriminant();
    if disc {
        writeln!(go, "\tswitch v.tag {{")?;
    }
    for (vi, (v_plan, v_shape)) in variants.iter().zip(shape.variants.iter()).enumerate() {
        let ind = if disc {
            writeln!(go, "\tcase {vi}:")?;
            "\t\t"
        } else {
            "\t"
        };
        let head = format!("{{\"_tag\":{}", json_quote(&v_plan.name));
        writeln!(go, "{ind}b.WriteString({})", names::string(&head))?;
        for (fi, (fp, af)) in v_plan.fields.iter().zip(v_shape.fields.iter()).enumerate() {
            let pref = format!(",\"_{fi}\":");
            writeln!(go, "{ind}b.WriteString({})", names::string(&pref))?;
            if let Some(pool) = af.pool {
                emit_write_stmt(go, ind, fp, &format!("v.f{pool}"))?;
            } else {
                writeln!(go, "{ind}b.WriteString(\"null\")")?;
            }
        }
        writeln!(go, "{ind}b.WriteByte('}}')")?;
    }
    if disc {
        writeln!(go, "\tdefault:")?;
        writeln!(go, "\t\treturn false")?;
        writeln!(go, "\t}}")?;
    }
    Ok(())
}

fn emit_write_result(
    go: &mut String,
    shape: Option<&super::adt::AdtShape>,
    err: &SchemaPlan,
    ok: &SchemaPlan,
) -> fmt::Result {
    if let Some(s) = shape {
        let ok_vi = s.variants.iter().position(|v| v.name == "Ok").unwrap_or(0);
        let err_vi = s.variants.iter().position(|v| v.name == "Err").unwrap_or(1);
        let ok_pool = s.variants[ok_vi].fields.first().and_then(|f| f.pool);
        let err_pool = s.variants[err_vi].fields.first().and_then(|f| f.pool);
        writeln!(go, "\tif v.tag == {ok_vi} {{")?;
        writeln!(go, "\t\tb.WriteString(\"{{\\\"ok\\\":\")")?;
        if let Some(p) = ok_pool {
            emit_write_stmt(go, "\t\t", ok, &format!("v.f{p}"))?;
        } else {
            writeln!(go, "\t\tb.WriteString(\"null\")")?;
        }
        writeln!(go, "\t\tb.WriteByte('}}')")?;
        writeln!(go, "\t}} else if v.tag == {err_vi} {{")?;
        writeln!(go, "\t\tb.WriteString(\"{{\\\"err\\\":\")")?;
        if let Some(p) = err_pool {
            emit_write_stmt(go, "\t\t", err, &format!("v.f{p}"))?;
        } else {
            writeln!(go, "\t\tb.WriteString(\"null\")")?;
        }
        writeln!(go, "\t\tb.WriteByte('}}')")?;
        writeln!(go, "\t}} else {{")?;
        writeln!(go, "\t\treturn false")?;
        writeln!(go, "\t}}")
    } else {
        writeln!(go, "\tif flickrt.IsTag(v, \"Success\") {{")?;
        writeln!(go, "\t\tb.WriteString(\"{{\\\"ok\\\":\")")?;
        let ok_un = unbox_plan_expr("flickrt.Get(v, 0)", ok);
        emit_write_stmt(go, "\t\t", ok, &ok_un)?;
        writeln!(go, "\t\tb.WriteByte('}}')")?;
        writeln!(go, "\t}} else if flickrt.IsTag(v, \"Failure\") {{")?;
        writeln!(go, "\t\tb.WriteString(\"{{\\\"err\\\":\")")?;
        let err_un = unbox_plan_expr("flickrt.Get(v, 0)", err);
        emit_write_stmt(go, "\t\t", err, &err_un)?;
        writeln!(go, "\t\tb.WriteByte('}}')")?;
        writeln!(go, "\t}} else {{")?;
        writeln!(go, "\t\treturn false")?;
        writeln!(go, "\t}}")
    }
}
