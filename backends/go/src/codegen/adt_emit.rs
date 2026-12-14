//! Emission of `adt_types.go`: Go value structs, `Box_A_*` / `As_A_*` erased
//! boundary adapters, and typed `Eq_A_*` / `EqualWith_A_*` helpers for every
//! by-value closed ADT reached by a program.

use std::collections::BTreeMap;
use std::fmt::{self, Write};

use super::adt::{AdtField, AdtOps, AdtRepr, AdtShape, AdtSlot, AdtVariant};
use super::adt_ops_emit::{write_hash, write_ord, write_show, write_tag};
use super::slot_ops::{
    adt_slot_box_expr, adt_slot_eq_expr, adt_slot_equal_with_expr, adt_slot_unbox_expr,
};
use super::{names, own};
use crate::inline::uses_package_ident;

/// Emits `adt_types.go` declaring every reached closed ADT value struct and
/// its boundary / derived helpers.
pub(super) fn file(
    shapes: &BTreeMap<AdtShape, AdtOps>,
    records: &own::Records,
    ctor_fields: &own::CtorFields,
) -> String {
    let mut body = String::new();
    for (shape, ops) in shapes {
        let _ = write_shape(&mut body, shape, *ops, records, ctor_fields);
    }
    let header = if uses_package_ident(&body, "big") {
        "package main\n\nimport \"math/big\"\nimport \"flick.app/flickrt\"\n"
    } else {
        "package main\n\nimport \"flick.app/flickrt\"\n"
    };
    format!("{header}{body}")
}

fn own_held(
    shape: &AdtShape,
    variant: &AdtVariant,
    records: &own::Records,
    ctor_fields: &own::CtorFields,
) -> own::Held {
    if variant.fields.is_empty() {
        return own::Held::Zero;
    }
    if variant.fields.len() == 1
        && let Some(rec) = records.get(&(shape.module.clone(), variant.name.clone()))
    {
        return own::Held::Record(rec.clone());
    }
    let slots = ctor_fields
        .get(&(
            shape.module.clone(),
            shape.name.clone(),
            variant.name.clone(),
        ))
        .filter(|s| s.len() == variant.fields.len())
        .cloned()
        .unwrap_or_else(|| vec![None; variant.fields.len()]);
    own::Held::Fields(slots)
}

fn write_shape(
    go: &mut String,
    shape: &AdtShape,
    ops: AdtOps,
    records: &own::Records,
    ctor_fields: &own::CtorFields,
) -> fmt::Result {
    debug_assert!(
        !shape.variants.is_empty(),
        "ADT `{}.{}` reached adt_emit without resolved variants",
        shape.module,
        shape.name
    );
    let stem = shape.go_type_stem();
    let ty = shape.go_type();
    if shape.slots.is_empty() && !shape.has_discriminant() {
        writeln!(go, "\ntype {stem} struct{{}}")?;
    } else {
        writeln!(go, "\ntype {stem} struct {{")?;
        for (i, slot) in shape.slots.iter().enumerate() {
            writeln!(go, "\tf{i} {}", slot.go_type())?;
        }
        if shape.has_discriminant() {
            writeln!(go, "\ttag uint8")?;
        }
        writeln!(go, "}}")?;
    }
    if matches!(shape.repr, AdtRepr::PtrTagged { .. }) {
        for (vi, variant) in shape.variants.iter().enumerate() {
            if variant.fields.is_empty() {
                let sname = shape.singleton_name(vi);
                if shape.has_discriminant() && vi != 0 {
                    writeln!(go, "\nvar {sname} = &{stem}{{tag: {vi}}}")?;
                } else {
                    writeln!(go, "\nvar {sname} = &{stem}{{}}")?;
                }
            }
        }
    }
    write_box(go, shape, &ty, records, ctor_fields)?;
    write_unbox(go, shape, &ty, records, ctor_fields)?;
    if !shape.is_go_comparable() {
        write_eq(go, shape, &ty, false)?;
    }
    if ops.has(AdtOps::EQ_WITH) {
        write_eq(go, shape, &ty, true)?;
    }
    if ops.has(AdtOps::ORD) {
        write_ord(go, shape, &ty)?;
    }
    if ops.has(AdtOps::HASH) {
        write_hash(go, shape, &ty)?;
    }
    if ops.has(AdtOps::SHOW) {
        write_show(go, shape, &ty)?;
    }
    if ops.has(AdtOps::TAG) {
        write_tag(go, shape, &ty)?;
    }
    Ok(())
}

fn write_box_variant(
    go: &mut String,
    shape: &AdtShape,
    variant: &AdtVariant,
    indent: &str,
    records: &own::Records,
    ctor_fields: &own::CtorFields,
) -> fmt::Result {
    if shape.is_result {
        let helper = if variant.tag == "Success" {
            "flickrt.Ok"
        } else {
            "flickrt.Err"
        };
        let arg = variant_field_box_expr("v", &variant.fields[0]);
        return writeln!(go, "{indent}return {helper}({arg})");
    }
    let own_ty = names::own_type(&shape.module, &variant.name);
    match own_held(shape, variant, records, ctor_fields) {
        own::Held::Zero => writeln!(go, "{indent}return flickrt.Value({own_ty}{{}})"),
        own::Held::Record(own_rec) => {
            let field = &variant.fields[0];
            let raw = field_read("v", field.pool);
            if matches!(&field.slot, AdtSlot::Record(r) if *r == own_rec) {
                writeln!(go, "{indent}return {}({raw})", own::make(&own_ty))
            } else {
                writeln!(go, "{indent}return {}({raw})", own::of(&own_ty))
            }
        }
        own::Held::Fields(own_slots) => {
            let args: Vec<String> = variant
                .fields
                .iter()
                .enumerate()
                .map(|(k, field)| {
                    if own_slots[k].is_some() {
                        field_read("v", field.pool)
                    } else {
                        variant_field_box_expr("v", field)
                    }
                })
                .collect();
            writeln!(
                go,
                "{indent}return {}({})",
                own::make(&own_ty),
                args.join(", ")
            )
        }
    }
}

fn write_box(
    go: &mut String,
    shape: &AdtShape,
    ty: &str,
    records: &own::Records,
    ctor_fields: &own::CtorFields,
) -> fmt::Result {
    let box_fn = shape.box_fn();
    writeln!(go, "\nfunc {box_fn}(v {ty}) flickrt.Value {{")?;
    if let AdtRepr::PtrNil {
        nullary_vi,
        payload_vi,
        ..
    } = shape.repr
    {
        let nullary_own = names::own_type(&shape.module, &shape.variants[nullary_vi].name);
        writeln!(
            go,
            "\tif v == nil {{\n\t\treturn flickrt.Value({nullary_own}{{}})\n\t}}"
        )?;
        write_box_variant(
            go,
            shape,
            &shape.variants[payload_vi],
            "\t",
            records,
            ctor_fields,
        )?;
        return writeln!(go, "}}");
    }
    if shape.has_discriminant() {
        writeln!(go, "\tswitch v.tag {{")?;
    }
    for (vi, variant) in shape.variants.iter().enumerate() {
        let indent = if shape.has_discriminant() {
            writeln!(go, "\tcase {vi}:")?;
            "\t\t"
        } else {
            "\t"
        };
        write_box_variant(go, shape, variant, indent, records, ctor_fields)?;
    }
    if shape.has_discriminant() {
        writeln!(
            go,
            "\t}}\n\tpanic(flickrt.Defect{{Message: \"invalid ADT tag\"}})"
        )?;
    }
    writeln!(go, "}}")
}

fn write_unbox(
    go: &mut String,
    shape: &AdtShape,
    ty: &str,
    records: &own::Records,
    ctor_fields: &own::CtorFields,
) -> fmt::Result {
    let as_fn = shape.unbox_fn();
    let nil_fallback = match shape.repr {
        AdtRepr::Value => format!("{ty}{{}}"),
        AdtRepr::PtrNil { .. } => shape.nil_literal(),
        AdtRepr::PtrTagged { .. } => literal_init(shape, 0, &[]),
    };
    writeln!(
        go,
        "\nfunc {as_fn}(v flickrt.Value) {ty} {{\n\tif v == nil {{\n\t\treturn {nil_fallback}\n\t}}"
    )?;
    if shape.is_result {
        writeln!(go, "\tif d, ok := v.(*flickrt.Data); ok {{")?;
        write_tag_unbox_switch(go, shape, "d.Tag", "d.Fields()", "\t\t")?;
        writeln!(go, "\t}}")?;
        writeln!(go, "\tc := v.(flickrt.Constructed)")?;
        write_tag_unbox_switch(go, shape, "c.TagName()", "c.Fields()", "\t")?;
        return writeln!(
            go,
            "\tpanic(flickrt.Defect{{Message: \"unexpected Result tag\"}})\n}}"
        );
    }

    let uses_x = shape
        .variants
        .iter()
        .any(|v| v.fields.iter().any(|f| f.pool.is_some()));
    if uses_x {
        writeln!(go, "\tswitch x := v.(type) {{")?;
    } else {
        writeln!(go, "\tswitch v.(type) {{")?;
    }
    for (vi, variant) in shape.variants.iter().enumerate() {
        let own_ty = names::own_type(&shape.module, &variant.name);
        match own_held(shape, variant, records, ctor_fields) {
            own::Held::Zero => {
                writeln!(go, "\tcase {own_ty}:")?;
                writeln!(go, "\t\treturn {}", literal_init(shape, vi, &[]))?;
            }
            own::Held::Record(own_rec) => {
                writeln!(go, "\tcase *{own_ty}:")?;
                let field = &variant.fields[0];
                let mut pairs = Vec::new();
                if let Some(pool) = field.pool {
                    let expr = if matches!(&field.slot, AdtSlot::Record(r) if *r == own_rec) {
                        "x.rec".to_owned()
                    } else {
                        adt_slot_unbox_expr("x.rec", &field.slot)
                    };
                    pairs.push((pool, expr));
                }
                writeln!(go, "\t\treturn {}", literal_init(shape, vi, &pairs))?;
            }
            own::Held::Fields(own_slots) => {
                writeln!(go, "\tcase *{own_ty}:")?;
                let has_scalars = own_slots.iter().any(Option::is_some);
                let mut pairs = Vec::new();
                for (k, field) in variant.fields.iter().enumerate() {
                    if let Some(pool) = field.pool {
                        let expr = if own_slots[k].is_some() {
                            format!("x.f{k}")
                        } else if has_scalars {
                            adt_slot_unbox_expr(&format!("x.f{k}"), &field.slot)
                        } else {
                            adt_slot_unbox_expr(&format!("x.f[{k}]"), &field.slot)
                        };
                        pairs.push((pool, expr));
                    }
                }
                writeln!(go, "\t\treturn {}", literal_init(shape, vi, &pairs))?;
            }
        }
    }
    writeln!(go, "\t}}")?;
    writeln!(go, "\tc := v.(flickrt.Constructed)")?;
    write_tag_unbox_switch(go, shape, "c.TagName()", "c.Fields()", "\t")?;
    writeln!(
        go,
        "\tpanic(flickrt.Defect{{Message: \"unexpected ADT tag\"}})\n}}"
    )
}

fn write_tag_unbox_switch(
    go: &mut String,
    shape: &AdtShape,
    tag_expr: &str,
    fields_expr: &str,
    indent: &str,
) -> fmt::Result {
    let any_fields = shape
        .variants
        .iter()
        .any(|v| v.fields.iter().any(|f| f.pool.is_some()));
    writeln!(go, "{indent}switch {tag_expr} {{")?;
    for (vi, variant) in shape.variants.iter().enumerate() {
        let q = names::string(&variant.tag);
        writeln!(go, "{indent}case {q}:")?;
        let has_pooled = variant.fields.iter().any(|f| f.pool.is_some());
        let mut pairs = Vec::new();
        if has_pooled && any_fields {
            writeln!(go, "{indent}\tfs := {fields_expr}")?;
            for (k, field) in variant.fields.iter().enumerate() {
                if let Some(pool) = field.pool {
                    pairs.push((pool, adt_slot_unbox_expr(&format!("fs[{k}]"), &field.slot)));
                }
            }
        }
        writeln!(go, "{indent}\treturn {}", literal_init(shape, vi, &pairs))?;
    }
    writeln!(go, "{indent}}}")
}

fn literal_init(shape: &AdtShape, vi: usize, fields: &[(usize, String)]) -> String {
    if shape.is_nil_variant(vi) {
        return shape.nil_literal();
    }
    if matches!(shape.repr, AdtRepr::PtrTagged { .. })
        && shape.variants[vi].fields.is_empty()
        && fields.is_empty()
    {
        return shape.singleton_name(vi);
    }
    let stem = shape.go_type_stem();
    let prefix = if shape.is_pointer() { "&" } else { "" };
    let mut parts = Vec::with_capacity(fields.len() + 1);
    if shape.has_discriminant() && (vi != 0 || !fields.is_empty()) {
        parts.push(format!("tag: {vi}"));
    }
    for (pool, expr) in fields {
        parts.push(format!("f{pool}: {expr}"));
    }
    if parts.is_empty() {
        format!("{prefix}{stem}{{}}")
    } else {
        format!("{prefix}{stem}{{{}}}", parts.join(", "))
    }
}

fn variant_eq_cond(variant: &AdtVariant, strict_param: bool) -> String {
    let parts: Vec<String> = variant
        .fields
        .iter()
        .filter_map(|f| {
            let pool = f.pool?;
            let lhs = format!("a.f{pool}");
            let rhs = format!("b.f{pool}");
            Some(if strict_param {
                adt_slot_equal_with_expr(&lhs, &rhs, &f.slot)
            } else {
                adt_slot_eq_expr(&lhs, &rhs, &f.slot)
            })
        })
        .collect();
    if parts.is_empty() {
        "true".to_owned()
    } else {
        parts.join(" && ")
    }
}

fn write_eq(go: &mut String, shape: &AdtShape, ty: &str, strict_param: bool) -> fmt::Result {
    let (fn_name, params) = if strict_param {
        (shape.equal_with_fn(), format!("a, b {ty}, strictZero bool"))
    } else {
        (shape.eq_fn(), format!("a, b {ty}"))
    };
    writeln!(go, "\nfunc {fn_name}({params}) bool {{")?;
    if shape.is_pointer() {
        if strict_param {
            writeln!(go, "\tif !strictZero && a == b {{\n\t\treturn true\n\t}}")?;
        } else {
            writeln!(go, "\tif a == b {{\n\t\treturn true\n\t}}")?;
        }
        writeln!(go, "\tif a == nil || b == nil {{\n\t\treturn false\n\t}}")?;
    }
    if let AdtRepr::PtrNil { payload_vi, .. } = shape.repr {
        let cond = variant_eq_cond(&shape.variants[payload_vi], strict_param);
        return writeln!(go, "\treturn {cond}\n}}");
    }
    if shape.has_discriminant() {
        writeln!(
            go,
            "\tif a.tag != b.tag {{\n\t\treturn false\n\t}}\n\tswitch a.tag {{"
        )?;
    }
    for (vi, variant) in shape.variants.iter().enumerate() {
        let indent = if shape.has_discriminant() {
            writeln!(go, "\tcase {vi}:")?;
            "\t\t"
        } else {
            "\t"
        };
        let cond = variant_eq_cond(variant, strict_param);
        writeln!(go, "{indent}return {cond}")?;
    }
    if shape.has_discriminant() {
        writeln!(go, "\t}}\n\treturn false")?;
    }
    writeln!(go, "}}")
}

fn field_read(var: &str, pool: Option<usize>) -> String {
    match pool {
        Some(idx) => format!("{var}.f{idx}"),
        None => "flickrt.Unit".to_owned(),
    }
}

fn variant_field_box_expr(var: &str, field: &AdtField) -> String {
    match field.pool {
        Some(idx) => adt_slot_box_expr(&format!("{var}.f{idx}"), &field.slot),
        None => "flickrt.Unit".to_owned(),
    }
}
