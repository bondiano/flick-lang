//! Emission of already-parsed JSON `Value` decoders (`DecodeValueJSON_*`) for
//! `schema_json.go`.

use std::fmt::{self, Write};

use super::adt::AdtShape;
use super::go_type::OptRepr;
use super::names;
use super::schema_json_emit::{box_plan_expr, full_mask};
use super::schema_plan::{AdtPlanVariant, SchemaPlan};

fn scalar_val_helper(plan: &SchemaPlan) -> Option<&'static str> {
    Some(match plan {
        SchemaPlan::Number => "JsonValFloat64",
        SchemaPlan::Float32 => "JsonValFloat32",
        SchemaPlan::Int => "JsonValInt32",
        SchemaPlan::Int8 => "JsonValInt8",
        SchemaPlan::Int16 => "JsonValInt16",
        SchemaPlan::Int64 => "JsonValInt64",
        SchemaPlan::UInt8 => "JsonValUInt8",
        SchemaPlan::UInt16 => "JsonValUInt16",
        SchemaPlan::UInt32 => "JsonValUInt32",
        SchemaPlan::UInt64 => "JsonValUInt64",
        SchemaPlan::String => "JsonValString",
        SchemaPlan::Bool => "JsonValBool",
        _ => return None,
    })
}

fn emit_decode_val_expr(
    go: &mut String,
    indent: &str,
    plan: &SchemaPlan,
    var: &str,
    in_expr: &str,
    fail: &str,
) -> fmt::Result {
    if let Some(helper) = scalar_val_helper(plan) {
        return writeln!(
            go,
            "{indent}{var}, ok := flickrt.{helper}({in_expr})\n{indent}if !ok {{ {fail} }}"
        );
    }
    match plan {
        SchemaPlan::BigInt => {
            writeln!(
                go,
                "{indent}{var}_s, ok := flickrt.JsonValString({in_expr})\n{indent}if !ok {{ {fail} }}"
            )?;
            writeln!(
                go,
                "{indent}{var}, ok := flickrt.JsonBigIntParse({var}_s)\n{indent}if !ok {{ {fail} }}"
            )
        }
        SchemaPlan::Decimal => {
            writeln!(
                go,
                "{indent}{var}_s, ok := flickrt.JsonValString({in_expr})\n{indent}if !ok {{ {fail} }}"
            )?;
            writeln!(
                go,
                "{indent}{var}, ok := flickrt.JsonDecimalParse({var}_s)\n{indent}if !ok {{ {fail} }}"
            )
        }
        SchemaPlan::Unit => {
            writeln!(
                go,
                "{indent}if !flickrt.JsonValUnit({in_expr}) {{ {fail} }}"
            )?;
            writeln!(go, "{indent}{var} := flickrt.Unit")
        }
        _ => writeln!(
            go,
            "{indent}{var}, ok := {}({in_expr})\n{indent}if !ok {{ {fail} }}",
            plan.decode_val_fn()
        ),
    }
}

pub(super) fn emit_decode_val_fn(go: &mut String, plan: &SchemaPlan) -> fmt::Result {
    let ty = plan.go_type_str();
    let dec = plan.decode_val_fn();
    writeln!(go, "\nfunc {dec}(in flickrt.Value) ({ty}, bool) {{")?;
    writeln!(go, "\tvar out {ty}")?;
    match plan {
        SchemaPlan::Option { inner, repr } => {
            emit_decode_val_option(go, &ty, inner, repr.as_ref())?;
        }
        SchemaPlan::List(inner) => emit_decode_val_list(go, plan, &ty, inner)?,
        SchemaPlan::Tuple { shape, items } => emit_decode_val_tuple(go, shape.is_some(), items)?,
        SchemaPlan::Result { shape, err, ok } => {
            emit_decode_val_result(go, shape.as_ref(), err, ok)?;
        }
        SchemaPlan::Record { fields, .. } => emit_decode_val_record(go, fields)?,
        SchemaPlan::Adt { shape, variants } => emit_decode_val_adt(go, shape, variants)?,
        _ => {
            emit_decode_val_expr(go, "\t", plan, "v", "in", "return out, false")?;
            writeln!(go, "\treturn v, true")?;
        }
    }
    writeln!(go, "}}")
}

fn emit_decode_val_option(
    go: &mut String,
    ty: &str,
    inner: &SchemaPlan,
    repr: Option<&OptRepr>,
) -> fmt::Result {
    writeln!(go, "\tif in == flickrt.JsonNull {{")?;
    match repr {
        Some(OptRepr::BoolSentinel) => writeln!(go, "\t\treturn flickrt.OptBoolNone, true")?,
        Some(OptRepr::RefSentinel) => writeln!(go, "\t\treturn flickrt.NoneRef, true")?,
        Some(OptRepr::Flag(_)) => writeln!(go, "\t\treturn out, true")?,
        None => writeln!(go, "\t\treturn flickrt.None, true")?,
    }
    writeln!(go, "\t}}")?;
    emit_decode_val_expr(go, "\t", inner, "v", "in", "return out, false")?;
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

fn emit_decode_val_list(
    go: &mut String,
    plan: &SchemaPlan,
    ty: &str,
    inner: &SchemaPlan,
) -> fmt::Result {
    writeln!(go, "\txs, ok := in.([]flickrt.Value)")?;
    writeln!(go, "\tif !ok {{ return out, false }}")?;
    let slice_ty = if plan.go_type().is_some() {
        ty
    } else {
        "[]flickrt.Value"
    };
    writeln!(go, "\tres := make({slice_ty}, len(xs))")?;
    writeln!(go, "\tfor i, x := range xs {{")?;
    emit_decode_val_expr(go, "\t\t", inner, "v", "x", "return out, false")?;
    if plan.go_type().is_some() {
        writeln!(go, "\t\tres[i] = v")?;
    } else {
        writeln!(go, "\t\tres[i] = {}", box_plan_expr("v", inner))?;
    }
    writeln!(go, "\t}}")?;
    writeln!(go, "\treturn res, true")
}

fn emit_decode_val_tuple(go: &mut String, typed: bool, items: &[SchemaPlan]) -> fmt::Result {
    writeln!(go, "\txs, ok := in.([]flickrt.Value)")?;
    writeln!(
        go,
        "\tif !ok || len(xs) != {} {{ return out, false }}",
        items.len()
    )?;
    if !typed {
        writeln!(go, "\tres := make([]flickrt.Value, {})", items.len())?;
    }
    for (i, item) in items.iter().enumerate() {
        emit_decode_val_expr(
            go,
            "\t",
            item,
            &format!("v{i}"),
            &format!("xs[{i}]"),
            "return out, false",
        )?;
        if typed {
            writeln!(go, "\tout.f{i} = v{i}")?;
        } else {
            writeln!(go, "\tres[{i}] = {}", box_plan_expr(&format!("v{i}"), item))?;
        }
    }
    if typed {
        writeln!(go, "\treturn out, true")
    } else {
        writeln!(go, "\treturn res, true")
    }
}

fn emit_decode_val_record(go: &mut String, fields: &[(String, SchemaPlan)]) -> fmt::Result {
    writeln!(go, "\trec, ok := in.(flickrt.RecordView)")?;
    writeln!(
        go,
        "\tif !ok || rec.Len() != {} {{ return out, false }}",
        fields.len()
    )?;
    if fields.is_empty() {
        return writeln!(go, "\treturn out, true");
    }
    writeln!(go, "\tvar seen uint64")?;
    writeln!(go, "\tfor i, k := range rec.Keys() {{")?;
    writeln!(go, "\t\tswitch k {{")?;
    for (i, (label, fp)) in fields.iter().enumerate() {
        writeln!(go, "\t\tcase {}:", names::string(label))?;
        writeln!(
            go,
            "\t\t\tif seen&(uint64(1)<<{i}) != 0 {{ return out, false }}"
        )?;
        writeln!(go, "\t\t\tseen |= uint64(1) << {i}")?;
        emit_decode_val_expr(go, "\t\t\t", fp, "v", "rec.At(i)", "return out, false")?;
        writeln!(go, "\t\t\tout.f{i} = v")?;
    }
    writeln!(go, "\t\tdefault:")?;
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

fn emit_decode_val_adt(
    go: &mut String,
    shape: &AdtShape,
    variants: &[AdtPlanVariant],
) -> fmt::Result {
    writeln!(go, "\trec, ok := in.(flickrt.RecordView)")?;
    writeln!(go, "\tif !ok {{ return out, false }}")?;
    writeln!(go, "\trawTag, ok := rec.Lookup(\"_tag\")")?;
    writeln!(go, "\tif !ok {{ return out, false }}")?;
    writeln!(go, "\ttag, ok := rawTag.(string)")?;
    writeln!(go, "\tif !ok {{ return out, false }}")?;
    writeln!(go, "\tswitch tag {{")?;
    let disc = shape.has_discriminant();
    for (vi, (v_plan, v_shape)) in variants.iter().zip(shape.variants.iter()).enumerate() {
        writeln!(go, "\tcase {}:", names::string(&v_plan.name))?;
        if disc {
            writeln!(go, "\t\tout.tag = {vi}")?;
        }
        writeln!(
            go,
            "\t\tif rec.Len() != {} {{ return out, false }}",
            v_plan.fields.len() + 1
        )?;
        if v_plan.fields.is_empty() {
            writeln!(go, "\t\treturn out, true")?;
            continue;
        }
        writeln!(go, "\t\tvar seen uint64")?;
        writeln!(go, "\t\tfor i, k := range rec.Keys() {{")?;
        writeln!(go, "\t\t\tif k == \"_tag\" {{ continue }}")?;
        writeln!(go, "\t\t\tswitch k {{")?;
        for (fi, (fp, af)) in v_plan.fields.iter().zip(v_shape.fields.iter()).enumerate() {
            writeln!(go, "\t\t\tcase \"_{fi}\":")?;
            writeln!(
                go,
                "\t\t\t\tif seen&(uint64(1)<<{fi}) != 0 {{ return out, false }}"
            )?;
            writeln!(go, "\t\t\t\tseen |= uint64(1) << {fi}")?;
            if let Some(pool) = af.pool {
                emit_decode_val_expr(go, "\t\t\t\t", fp, "v", "rec.At(i)", "return out, false")?;
                writeln!(go, "\t\t\t\tout.f{pool} = v")?;
            } else {
                writeln!(
                    go,
                    "\t\t\t\tif !flickrt.JsonValUnit(rec.At(i)) {{ return out, false }}"
                )?;
            }
        }
        writeln!(go, "\t\t\tdefault:")?;
        writeln!(go, "\t\t\t\treturn out, false")?;
        writeln!(go, "\t\t\t}}")?;
        writeln!(go, "\t\t}}")?;
        writeln!(
            go,
            "\t\tif seen != {:#x} {{ return out, false }}",
            full_mask(v_plan.fields.len())
        )?;
        writeln!(go, "\t\treturn out, true")?;
    }
    writeln!(go, "\tdefault:")?;
    writeln!(go, "\t\treturn out, false")?;
    writeln!(go, "\t}}")
}

fn emit_decode_val_result(
    go: &mut String,
    shape: Option<&AdtShape>,
    err: &SchemaPlan,
    ok: &SchemaPlan,
) -> fmt::Result {
    writeln!(go, "\trec, ok := in.(flickrt.RecordView)")?;
    writeln!(go, "\tif !ok || rec.Len() != 1 {{ return out, false }}")?;
    writeln!(go, "\tk := rec.Keys()[0]")?;
    writeln!(go, "\tswitch k {{")?;
    writeln!(go, "\tcase \"ok\":")?;
    emit_decode_val_expr(go, "\t\t", ok, "v", "rec.At(0)", "return out, false")?;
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
    emit_decode_val_expr(go, "\t\t", err, "v", "rec.At(0)", "return out, false")?;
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
