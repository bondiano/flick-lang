//! Emission of on-demand derived `Cmp_A_*` / `Hash_A_*` / `Show_A_*` /
//! `Tag_A_*` helpers for `adt_types.go`.

use std::fmt::{self, Write};

use super::adt::{AdtRepr, AdtShape, AdtSlot};
use super::names;
use super::slot_ops::{adt_slot_cmp_expr, adt_slot_hash_expr, adt_slot_show_expr};

pub(super) fn write_ord(go: &mut String, shape: &AdtShape, ty: &str) -> fmt::Result {
    let cmp_fn = shape.cmp_fn();
    writeln!(go, "\nfunc {cmp_fn}(a, b {ty}) int8 {{")?;
    if shape.is_pointer() {
        writeln!(go, "\tif a == b {{\n\t\treturn 0\n\t}}")?;
    }
    if let AdtRepr::PtrNil {
        nullary_vi,
        payload_vi,
        ..
    } = shape.repr
    {
        let (a_nil, b_nil) = if nullary_vi < payload_vi {
            ("-1", "1")
        } else {
            ("1", "-1")
        };
        writeln!(
            go,
            "\tif a == nil {{\n\t\treturn {a_nil}\n\t}}\n\tif b == nil {{\n\t\treturn {b_nil}\n\t}}"
        )?;
        for f in &shape.variants[payload_vi].fields {
            if let Some(pool) = f.pool {
                let expr = adt_slot_cmp_expr(&format!("a.f{pool}"), &format!("b.f{pool}"), &f.slot);
                writeln!(go, "\tif c := {expr}; c != 0 {{\n\t\treturn c\n\t}}")?;
            }
        }
        return writeln!(go, "\treturn 0\n}}");
    }
    if shape.is_pointer() {
        writeln!(
            go,
            "\tif a == nil {{\n\t\treturn -1\n\t}}\n\tif b == nil {{\n\t\treturn 1\n\t}}"
        )?;
    }
    if shape.has_discriminant() {
        writeln!(
            go,
            "\tif a.tag < b.tag {{\n\t\treturn -1\n\t}}\n\tif a.tag > b.tag {{\n\t\treturn 1\n\t}}"
        )?;
        let any_fields = shape
            .variants
            .iter()
            .any(|v| v.fields.iter().any(|f| f.pool.is_some()));
        if !any_fields {
            return writeln!(go, "\treturn 0\n}}");
        }
        writeln!(go, "\tswitch a.tag {{")?;
    }
    for (vi, variant) in shape.variants.iter().enumerate() {
        let indent = if shape.has_discriminant() {
            writeln!(go, "\tcase {vi}:")?;
            "\t\t"
        } else {
            "\t"
        };
        for f in &variant.fields {
            if let Some(pool) = f.pool {
                let expr = adt_slot_cmp_expr(&format!("a.f{pool}"), &format!("b.f{pool}"), &f.slot);
                writeln!(
                    go,
                    "{indent}if c := {expr}; c != 0 {{\n{indent}\treturn c\n{indent}}}"
                )?;
            }
        }
        writeln!(go, "{indent}return 0")?;
    }
    if shape.has_discriminant() {
        writeln!(go, "\t}}\n\treturn 0")?;
    }
    writeln!(go, "}}")
}

pub(super) fn write_hash(go: &mut String, shape: &AdtShape, ty: &str) -> fmt::Result {
    let hash_fn = shape.hash_fn();
    writeln!(go, "\nfunc {hash_fn}(v {ty}) int32 {{")?;
    if let AdtRepr::PtrNil {
        nullary_vi,
        payload_vi,
        ..
    } = shape.repr
    {
        writeln!(go, "\tif v == nil {{\n\t\treturn int32({nullary_vi})\n\t}}")?;
        writeln!(go, "\th := int32({payload_vi})")?;
        for f in &shape.variants[payload_vi].fields {
            let h = field_hash_expr("v", f.pool, &f.slot);
            writeln!(go, "\th = flickrt.CombineHash(h, {h})")?;
        }
        return writeln!(go, "\treturn h\n}}");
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
        if shape.is_result {
            let f = &variant.fields[0];
            let h = field_hash_expr("v", f.pool, &f.slot);
            if variant.tag == "Success" {
                writeln!(go, "{indent}return {h}")?;
            } else {
                writeln!(go, "{indent}return int32(1) + {h}")?;
            }
            continue;
        }
        if variant.fields.is_empty() {
            writeln!(go, "{indent}return int32({vi})")?;
            continue;
        }
        writeln!(go, "{indent}h := int32({vi})")?;
        for f in &variant.fields {
            let h = field_hash_expr("v", f.pool, &f.slot);
            writeln!(go, "{indent}h = flickrt.CombineHash(h, {h})")?;
        }
        writeln!(go, "{indent}return h")?;
    }
    if shape.has_discriminant() {
        writeln!(go, "\t}}\n\treturn 0")?;
    }
    writeln!(go, "}}")
}

pub(super) fn write_show(go: &mut String, shape: &AdtShape, ty: &str) -> fmt::Result {
    let show_fn = shape.show_fn();
    writeln!(go, "\nfunc {show_fn}(v {ty}) string {{")?;
    if let AdtRepr::PtrNil {
        nullary_vi,
        payload_vi,
        ..
    } = shape.repr
    {
        let nullary = &shape.variants[nullary_vi];
        let nullary_display = nullary.name.rsplit('$').next().unwrap_or(&nullary.name);
        writeln!(
            go,
            "\tif v == nil {{\n\t\treturn {}\n\t}}",
            names::string(nullary_display)
        )?;
        let payload = &shape.variants[payload_vi];
        let payload_display = payload.name.rsplit('$').next().unwrap_or(&payload.name);
        let mut expr = names::string(payload_display);
        for f in &payload.fields {
            let shown = field_show_expr("v", f.pool, &f.slot);
            if adt_slot_needs_show_arg(&f.slot) {
                let _ = write!(expr, " + \" \" + flickrt.ShowArg({shown})");
            } else {
                let _ = write!(expr, " + \" \" + {shown}");
            }
        }
        return writeln!(go, "\treturn {expr}\n}}");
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
        let display_name = variant.name.rsplit('$').next().unwrap_or(&variant.name);
        let mut expr = names::string(display_name);
        for f in &variant.fields {
            let shown = field_show_expr("v", f.pool, &f.slot);
            if adt_slot_needs_show_arg(&f.slot) {
                let _ = write!(expr, " + \" \" + flickrt.ShowArg({shown})");
            } else {
                let _ = write!(expr, " + \" \" + {shown}");
            }
        }
        writeln!(go, "{indent}return {expr}")?;
    }
    if shape.has_discriminant() {
        writeln!(go, "\t}}\n\treturn \"\"")?;
    }
    writeln!(go, "}}")
}

pub(super) fn write_tag(go: &mut String, shape: &AdtShape, ty: &str) -> fmt::Result {
    let tag_fn = shape.tag_fn();
    writeln!(go, "\nfunc {tag_fn}(v {ty}) string {{")?;
    if let AdtRepr::PtrNil {
        nullary_vi,
        payload_vi,
        ..
    } = shape.repr
    {
        return writeln!(
            go,
            "\tif v == nil {{\n\t\treturn {}\n\t}}\n\treturn {}\n}}",
            names::string(&shape.variants[nullary_vi].tag),
            names::string(&shape.variants[payload_vi].tag)
        );
    }
    if !shape.has_discriminant() {
        return writeln!(go, "\treturn {}\n}}", names::string(&shape.variants[0].tag));
    }
    writeln!(go, "\tswitch v.tag {{")?;
    for (vi, variant) in shape.variants.iter().enumerate() {
        writeln!(
            go,
            "\tcase {vi}:\n\t\treturn {}",
            names::string(&variant.tag)
        )?;
    }
    writeln!(go, "\t}}\n\treturn \"\"\n}}")
}

fn field_hash_expr(var: &str, pool: Option<usize>, slot: &AdtSlot) -> String {
    match pool {
        Some(idx) => adt_slot_hash_expr(&format!("{var}.f{idx}"), slot),
        None => "int32(0)".to_owned(),
    }
}

fn field_show_expr(var: &str, pool: Option<usize>, slot: &AdtSlot) -> String {
    match pool {
        Some(idx) => adt_slot_show_expr(&format!("{var}.f{idx}"), slot),
        None => "\"()\"".to_owned(),
    }
}

fn adt_slot_needs_show_arg(slot: &AdtSlot) -> bool {
    match slot {
        AdtSlot::Value
        | AdtSlot::Scalar(_)
        | AdtSlot::Ordering
        | AdtSlot::Unit
        | AdtSlot::Record(_)
        | AdtSlot::Tuple(_)
        | AdtSlot::List(_) => false,
        AdtSlot::Adt(inner) => {
            inner.is_pointer()
                || inner.variants.is_empty()
                || !inner.variants.iter().all(|v| {
                    v.fields.is_empty()
                        && !v.name.rsplit('$').next().unwrap_or(&v.name).contains(' ')
                })
        }
        AdtSlot::Opt(_) => true,
    }
}
