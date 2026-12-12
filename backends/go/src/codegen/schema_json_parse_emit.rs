//! Emission of streaming JSON parsers (`ParseDecodeJSON_*`, `parseJSON_*`) for
//! `schema_json.go`.

use std::fmt::{self, Write};

use super::adt::AdtShape;
use super::go_type::OptRepr;
use super::names;
use super::schema_json_emit::{box_plan_expr, full_mask};
use super::schema_plan::{AdtPlanVariant, SchemaPlan};

pub(super) fn emit_parse_top_fn(go: &mut String, plan: &SchemaPlan) -> fmt::Result {
    let ty = plan.go_type_str();
    let top = plan.parse_decode_fn();
    let helper = plan.parse_helper_fn();
    writeln!(go, "\nfunc {top}(s string) ({ty}, bool) {{")?;
    writeln!(go, "\tr := flickrt.NewJsonReader(s)")?;
    writeln!(go, "\tv, ok := {helper}(&r)")?;
    writeln!(go, "\tif !ok || !r.EOF() {{")?;
    writeln!(go, "\t\tvar zero {ty}")?;
    writeln!(go, "\t\treturn zero, false")?;
    writeln!(go, "\t}}")?;
    writeln!(go, "\treturn v, true")?;
    writeln!(go, "}}")
}

fn scalar_reader(plan: &SchemaPlan) -> Option<&'static str> {
    Some(match plan {
        SchemaPlan::Number => "ReadFloat64",
        SchemaPlan::Float32 => "ReadFloat32",
        SchemaPlan::Int => "ReadInt32",
        SchemaPlan::Int8 => "ReadInt8",
        SchemaPlan::Int16 => "ReadInt16",
        SchemaPlan::Int64 => "ReadInt64String",
        SchemaPlan::UInt8 => "ReadUInt8",
        SchemaPlan::UInt16 => "ReadUInt16",
        SchemaPlan::UInt32 => "ReadUInt32",
        SchemaPlan::UInt64 => "ReadUInt64String",
        SchemaPlan::String => "ReadString",
        SchemaPlan::Bool => "ReadBool",
        _ => return None,
    })
}

fn emit_parse_expr(
    go: &mut String,
    indent: &str,
    plan: &SchemaPlan,
    var: &str,
    fail: &str,
) -> fmt::Result {
    if let Some(method) = scalar_reader(plan) {
        return writeln!(
            go,
            "{indent}{var}, ok := r.{method}()\n{indent}if !ok {{ {fail} }}"
        );
    }
    match plan {
        SchemaPlan::BigInt => {
            writeln!(
                go,
                "{indent}{var}_s, ok := r.ReadString()\n{indent}if !ok {{ {fail} }}"
            )?;
            writeln!(
                go,
                "{indent}{var}, ok := flickrt.JsonBigIntParse({var}_s)\n{indent}if !ok {{ {fail} }}"
            )
        }
        SchemaPlan::Decimal => {
            writeln!(
                go,
                "{indent}{var}_s, ok := r.ReadString()\n{indent}if !ok {{ {fail} }}"
            )?;
            writeln!(
                go,
                "{indent}{var}, ok := flickrt.JsonDecimalParse({var}_s)\n{indent}if !ok {{ {fail} }}"
            )
        }
        SchemaPlan::Unit => {
            writeln!(go, "{indent}if !r.ReadNull() {{ {fail} }}")?;
            writeln!(go, "{indent}{var} := flickrt.Unit")
        }
        _ => writeln!(
            go,
            "{indent}{var}, ok := {}(r)\n{indent}if !ok {{ {fail} }}",
            plan.parse_helper_fn()
        ),
    }
}

pub(super) fn emit_parse_fn(go: &mut String, plan: &SchemaPlan) -> fmt::Result {
    let ty = plan.go_type_str();
    let helper = plan.parse_helper_fn();
    writeln!(go, "\nfunc {helper}(r *flickrt.JsonReader) ({ty}, bool) {{")?;
    writeln!(go, "\tvar out {ty}")?;
    match plan {
        SchemaPlan::Option { inner, repr } => emit_parse_option(go, &ty, inner, repr.as_ref())?,
        SchemaPlan::List(inner) => emit_parse_list(go, plan, &ty, inner)?,
        SchemaPlan::Tuple { shape, items } => emit_parse_tuple(go, shape.is_some(), items)?,
        SchemaPlan::Result { shape, err, ok } => emit_parse_result(go, shape.as_ref(), err, ok)?,
        SchemaPlan::Record { fields, .. } => emit_parse_record(go, fields)?,
        SchemaPlan::Adt { shape, variants } => emit_parse_adt(go, shape, variants)?,
        _ => {
            emit_parse_expr(go, "\t", plan, "v", "return out, false")?;
            writeln!(go, "\treturn v, true")?;
        }
    }
    writeln!(go, "}}")
}

fn emit_parse_option(
    go: &mut String,
    ty: &str,
    inner: &SchemaPlan,
    repr: Option<&OptRepr>,
) -> fmt::Result {
    writeln!(go, "\tif r.PeekByte() == 'n' {{")?;
    writeln!(go, "\t\tif !r.ReadNull() {{ return out, false }}")?;
    match repr {
        Some(OptRepr::BoolSentinel) => writeln!(go, "\t\treturn flickrt.OptBoolNone, true")?,
        Some(OptRepr::RefSentinel) => writeln!(go, "\t\treturn flickrt.NoneRef, true")?,
        Some(OptRepr::Flag(_)) => writeln!(go, "\t\treturn out, true")?,
        None => writeln!(go, "\t\treturn flickrt.None, true")?,
    }
    writeln!(go, "\t}}")?;
    emit_parse_expr(go, "\t", inner, "v", "return out, false")?;
    match repr {
        Some(OptRepr::BoolSentinel) => writeln!(go, "\treturn flickrt.SomeBool(v), true"),
        Some(OptRepr::RefSentinel) => {
            writeln!(
                go,
                "\treturn flickrt.SomeRef({}), true",
                box_plan_expr("v", inner)
            )
        }
        Some(OptRepr::Flag(_)) => writeln!(go, "\treturn {ty}{{Val: v, Ok: true}}, true"),
        None => writeln!(
            go,
            "\treturn flickrt.Some({}), true",
            box_plan_expr("v", inner)
        ),
    }
}

fn emit_parse_list(
    go: &mut String,
    plan: &SchemaPlan,
    ty: &str,
    inner: &SchemaPlan,
) -> fmt::Result {
    writeln!(go, "\tif !r.ConsumeByte('[') {{ return out, false }}")?;
    let slice_ty = if plan.go_type().is_some() {
        ty
    } else {
        "[]flickrt.Value"
    };
    writeln!(
        go,
        "\tif r.ConsumeByte(']') {{ return {slice_ty}{{}}, true }}"
    )?;
    writeln!(go, "\txs := make({slice_ty}, 0, 4)")?;
    writeln!(go, "\tfor {{")?;
    emit_parse_expr(go, "\t\t", inner, "elem", "return out, false")?;
    if plan.go_type().is_some() {
        writeln!(go, "\t\txs = append(xs, elem)")?;
    } else {
        writeln!(go, "\t\txs = append(xs, {})", box_plan_expr("elem", inner))?;
    }
    writeln!(go, "\t\tif r.ConsumeByte(',') {{ continue }}")?;
    writeln!(go, "\t\tif r.ConsumeByte(']') {{ return xs, true }}")?;
    writeln!(go, "\t\treturn out, false")?;
    writeln!(go, "\t}}")
}

fn emit_parse_tuple(go: &mut String, typed: bool, items: &[SchemaPlan]) -> fmt::Result {
    writeln!(go, "\tif !r.ConsumeByte('[') {{ return out, false }}")?;
    if !typed {
        writeln!(go, "\txs := make([]flickrt.Value, {})", items.len())?;
    }
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            writeln!(go, "\tif !r.ConsumeByte(',') {{ return out, false }}")?;
        }
        emit_parse_expr(go, "\t", item, &format!("v{i}"), "return out, false")?;
        if typed {
            writeln!(go, "\tout.f{i} = v{i}")?;
        } else {
            writeln!(go, "\txs[{i}] = {}", box_plan_expr(&format!("v{i}"), item))?;
        }
    }
    writeln!(go, "\tif !r.ConsumeByte(']') {{ return out, false }}")?;
    if typed {
        writeln!(go, "\treturn out, true")
    } else {
        writeln!(go, "\treturn xs, true")
    }
}

fn emit_parse_record(go: &mut String, fields: &[(String, SchemaPlan)]) -> fmt::Result {
    writeln!(go, "\tif !r.ConsumeByte('{{') {{ return out, false }}")?;
    if fields.is_empty() {
        writeln!(go, "\tif !r.ConsumeByte('}}') {{ return out, false }}")?;
        return writeln!(go, "\treturn out, true");
    }
    writeln!(go, "\tvar seen uint64")?;
    writeln!(go, "\tif !r.ConsumeByte('}}') {{")?;
    writeln!(go, "\t\tfor {{")?;
    writeln!(go, "\t\t\tk, ok := r.ReadString()")?;
    writeln!(
        go,
        "\t\t\tif !ok || !r.ConsumeByte(':') {{ return out, false }}"
    )?;
    writeln!(go, "\t\t\tswitch k {{")?;
    for (i, (label, fp)) in fields.iter().enumerate() {
        writeln!(go, "\t\t\tcase {}:", names::string(label))?;
        writeln!(
            go,
            "\t\t\t\tif seen&(uint64(1)<<{i}) != 0 {{ return out, false }}"
        )?;
        writeln!(go, "\t\t\t\tseen |= uint64(1) << {i}")?;
        emit_parse_expr(go, "\t\t\t\t", fp, "v", "return out, false")?;
        writeln!(go, "\t\t\t\tout.f{i} = v")?;
    }
    writeln!(go, "\t\t\tdefault:")?;
    writeln!(go, "\t\t\t\treturn out, false")?;
    writeln!(go, "\t\t\t}}")?;
    writeln!(go, "\t\t\tif r.ConsumeByte(',') {{ continue }}")?;
    writeln!(go, "\t\t\tif r.ConsumeByte('}}') {{ break }}")?;
    writeln!(go, "\t\t\treturn out, false")?;
    writeln!(go, "\t\t}}")?;
    writeln!(go, "\t}}")?;
    writeln!(
        go,
        "\tif seen != {:#x} {{ return out, false }}",
        full_mask(fields.len())
    )?;
    writeln!(go, "\treturn out, true")
}

fn emit_parse_adt(go: &mut String, shape: &AdtShape, variants: &[AdtPlanVariant]) -> fmt::Result {
    writeln!(go, "\tif !r.ConsumeByte('{{') {{ return out, false }}")?;
    writeln!(go, "\tk, ok := r.ReadString()")?;
    writeln!(
        go,
        "\tif !ok || k != \"_tag\" || !r.ConsumeByte(':') {{ return out, false }}"
    )?;
    writeln!(go, "\ttag, ok := r.ReadString()")?;
    writeln!(go, "\tif !ok {{ return out, false }}")?;
    writeln!(go, "\tswitch tag {{")?;
    let disc = shape.has_discriminant();
    for (vi, (v_plan, v_shape)) in variants.iter().zip(shape.variants.iter()).enumerate() {
        writeln!(go, "\tcase {}:", names::string(&v_plan.name))?;
        if disc {
            writeln!(go, "\t\tout.tag = {vi}")?;
        }
        if v_plan.fields.is_empty() {
            writeln!(go, "\t\tif !r.ConsumeByte('}}') {{ return out, false }}")?;
            writeln!(go, "\t\treturn out, true")?;
            continue;
        }
        writeln!(go, "\t\tvar seen uint64")?;
        writeln!(go, "\t\tfor r.ConsumeByte(',') {{")?;
        writeln!(go, "\t\t\tfk, ok := r.ReadString()")?;
        writeln!(
            go,
            "\t\t\tif !ok || !r.ConsumeByte(':') {{ return out, false }}"
        )?;
        writeln!(go, "\t\t\tswitch fk {{")?;
        for (fi, (fp, af)) in v_plan.fields.iter().zip(v_shape.fields.iter()).enumerate() {
            writeln!(go, "\t\t\tcase \"_{fi}\":")?;
            writeln!(
                go,
                "\t\t\t\tif seen&(uint64(1)<<{fi}) != 0 {{ return out, false }}"
            )?;
            writeln!(go, "\t\t\t\tseen |= uint64(1) << {fi}")?;
            if let Some(pool) = af.pool {
                emit_parse_expr(go, "\t\t\t\t", fp, "v", "return out, false")?;
                writeln!(go, "\t\t\t\tout.f{pool} = v")?;
            } else {
                writeln!(go, "\t\t\t\tif !r.ReadNull() {{ return out, false }}")?;
            }
        }
        writeln!(go, "\t\t\tdefault:")?;
        writeln!(go, "\t\t\t\treturn out, false")?;
        writeln!(go, "\t\t\t}}")?;
        writeln!(go, "\t\t}}")?;
        writeln!(
            go,
            "\t\tif !r.ConsumeByte('}}') || seen != {:#x} {{ return out, false }}",
            full_mask(v_plan.fields.len())
        )?;
        writeln!(go, "\t\treturn out, true")?;
    }
    writeln!(go, "\tdefault:")?;
    writeln!(go, "\t\treturn out, false")?;
    writeln!(go, "\t}}")
}

fn emit_parse_result(
    go: &mut String,
    shape: Option<&AdtShape>,
    err: &SchemaPlan,
    ok: &SchemaPlan,
) -> fmt::Result {
    writeln!(go, "\tif !r.ConsumeByte('{{') {{ return out, false }}")?;
    writeln!(go, "\tk, ok := r.ReadString()")?;
    writeln!(
        go,
        "\tif !ok || !r.ConsumeByte(':') {{ return out, false }}"
    )?;
    writeln!(go, "\tswitch k {{")?;
    writeln!(go, "\tcase \"ok\":")?;
    emit_parse_expr(go, "\t\t", ok, "v", "return out, false")?;
    writeln!(go, "\t\tif !r.ConsumeByte('}}') {{ return out, false }}")?;
    if let Some(s) = shape {
        let ok_vi = s.variants.iter().position(|v| v.name == "Ok").unwrap_or(0);
        writeln!(go, "\t\tout.tag = {ok_vi}")?;
        if let Some(p) = s.variants[ok_vi].fields.first().and_then(|f| f.pool) {
            writeln!(go, "\t\tout.f{p} = v")?;
        } else {
            writeln!(go, "\t\t_ = v")?;
        }
        writeln!(go, "\t\treturn out, true")?;
    } else {
        writeln!(
            go,
            "\t\treturn flickrt.Ok({}), true",
            box_plan_expr("v", ok)
        )?;
    }
    writeln!(go, "\tcase \"err\":")?;
    emit_parse_expr(go, "\t\t", err, "v", "return out, false")?;
    writeln!(go, "\t\tif !r.ConsumeByte('}}') {{ return out, false }}")?;
    if let Some(s) = shape {
        let err_vi = s.variants.iter().position(|v| v.name == "Err").unwrap_or(1);
        writeln!(go, "\t\tout.tag = {err_vi}")?;
        if let Some(p) = s.variants[err_vi].fields.first().and_then(|f| f.pool) {
            writeln!(go, "\t\tout.f{p} = v")?;
        } else {
            writeln!(go, "\t\t_ = v")?;
        }
        writeln!(go, "\t\treturn out, true")?;
    } else {
        writeln!(
            go,
            "\t\treturn flickrt.Err({}), true",
            box_plan_expr("v", err)
        )?;
    }
    writeln!(go, "\tdefault:")?;
    writeln!(go, "\t\treturn out, false")?;
    writeln!(go, "\t}}")
}
