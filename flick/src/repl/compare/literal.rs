//! Plain-data [`PrintableValue`] to Flick source literal serialization for
//! `:compare`, plus non-data classification for clear refusal messages.

use flick_core::repl::{PrintableValue, TypePrintContext, escape_flick_string};
use flick_core::types::{Elem, Row, Type, show_type};

/// Converts a plain-data [`PrintableValue`] into a valid Flick source
/// expression so `:compare` can seed `let!` bindings without re-running their
/// effects. Returns a human-readable non-data reason (e.g. `"a host resource"`)
/// when the value cannot be serialized as pure data.
pub fn printable_to_flick_literal(
    value: &PrintableValue,
    ty: Option<&Type>,
    ctx: &TypePrintContext,
) -> Result<String, &'static str> {
    emit_value(value, ty, ctx, false)
}

/// Formats a pure `let` declaration binding `name` to the literalized value of
/// a prior `let!` binder, adding a type annotation when needed for disambiguation
/// (e.g. empty lists or polymorphic constructors).
pub fn let_declaration_for_binder(
    name: &str,
    value: &PrintableValue,
    ty: Option<&Type>,
    ctx: &TypePrintContext,
) -> Result<String, &'static str> {
    let expr = printable_to_flick_literal(value, ty, ctx)?;
    if let Some(ty) = ty
        && needs_type_annotation(value)
        && is_closed_simple_type(ty, ctx)
    {
        return Ok(format!("let {name} : {} = {expr}", show_type(ty)));
    }
    Ok(format!("let {name} = {expr}"))
}

fn emit_value(
    value: &PrintableValue,
    ty: Option<&Type>,
    ctx: &TypePrintContext,
    atom: bool,
) -> Result<String, &'static str> {
    let norm = ty.map(|t| ctx.normalize(t));
    match value {
        PrintableValue::Unit => Ok("()".to_owned()),
        PrintableValue::Bool(b) => Ok(if *b { "true" } else { "false" }.to_owned()),
        PrintableValue::Number(text) => Ok(format_number_literal(text, norm.as_ref(), atom)),
        PrintableValue::String(s) => Ok(escape_flick_string(s)),
        PrintableValue::List { items, truncated } => {
            if *truncated > 0 {
                return Err("too large to serialize");
            }
            let elem_ty = norm.as_ref().and_then(|t| ctx.list_elem_type(t));
            let mut rendered = Vec::with_capacity(items.len());
            for item in items {
                rendered.push(emit_value(item, elem_ty.as_ref(), ctx, false)?);
            }
            Ok(format!("[{}]", rendered.join(", ")))
        }
        PrintableValue::Tuple(items) => {
            let item_tys = norm.as_ref().and_then(|t| ctx.tuple_elem_types(t));
            let mut rendered = Vec::with_capacity(items.len());
            for (idx, item) in items.iter().enumerate() {
                let item_ty = item_tys.as_ref().and_then(|tys| tys.get(idx));
                rendered.push(emit_value(item, item_ty, ctx, false)?);
            }
            Ok(format!("({})", rendered.join(", ")))
        }
        PrintableValue::Record { fields, truncated } => {
            if *truncated > 0 {
                return Err("too large to serialize");
            }
            let row_types = norm.as_ref().and_then(|t| record_field_types(t, ctx));
            let mut rendered = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                let f_ty = row_types
                    .as_ref()
                    .and_then(|map| map.iter().find(|(n, _)| n == k).map(|(_, t)| t));
                let val_src = emit_value(v, f_ty, ctx, false)?;
                rendered.push(format!("{k} = {val_src}"));
            }
            if rendered.is_empty() {
                Ok("{}".to_owned())
            } else {
                Ok(format!("{{ {} }}", rendered.join(", ")))
            }
        }
        PrintableValue::Constructor { name, fields } => {
            if fields.is_empty() {
                return Ok(name.clone());
            }
            let arg_tys = norm.as_ref().map(|t| ctx.constructor_field_types(t, name));
            let mut args = Vec::with_capacity(fields.len());
            for (idx, field) in fields.iter().enumerate() {
                let field_ty = arg_tys
                    .as_ref()
                    .and_then(|tys| tys.get(idx))
                    .and_then(Option::as_ref);
                args.push(emit_value(field, field_ty, ctx, true)?);
            }
            let app = format!("{name} {}", args.join(" "));
            if atom {
                Ok(format!("({app})"))
            } else {
                Ok(app)
            }
        }
        PrintableValue::Opaque(_) => Err("a host resource"),
        PrintableValue::Ref(_) => Err("a mutable Ref"),
        PrintableValue::Function => Err("a function closure"),
        PrintableValue::Task => Err("an unevaluated task"),
        PrintableValue::Cycle => Err("a cyclic value"),
        PrintableValue::Ellipsis => Err("too deeply nested to serialize"),
        PrintableValue::Shown(_) => Err("an opaque Show value"),
    }
}

fn format_number_literal(raw: &str, ty: Option<&Type>, atom: bool) -> String {
    let type_name = ty.and_then(|t| match t.spine().0 {
        Type::Con { name, .. } => Some(name.as_str()),
        _ => None,
    });
    let lit = match type_name {
        Some("Int8") => append_suffix(raw, "i8"),
        Some("Int16") => append_suffix(raw, "i16"),
        Some("Int64") => append_suffix(raw, "i64"),
        Some("UInt8" | "Byte") => append_suffix(raw, "u8"),
        Some("UInt16") => append_suffix(raw, "u16"),
        Some("UInt32") => append_suffix(raw, "u32"),
        Some("UInt64") => append_suffix(raw, "u64"),
        Some("BigInt") => append_suffix(raw, "n"),
        Some("Float") => format_float_literal(raw, ""),
        Some("Float32") => format_float_literal(raw, "f32"),
        _ => raw.to_owned(),
    };
    if atom && lit.starts_with('-') && !lit.starts_with('(') {
        format!("({lit})")
    } else {
        lit
    }
}

fn append_suffix(raw: &str, suffix: &str) -> String {
    if raw.ends_with(suffix) {
        raw.to_owned()
    } else {
        format!("{raw}{suffix}")
    }
}

fn format_float_literal(raw: &str, suffix: &str) -> String {
    match raw {
        "NaN" => format!("(0.0{suffix} / 0.0{suffix})"),
        "Infinity" | "+Infinity" => format!("(1.0{suffix} / 0.0{suffix})"),
        "-Infinity" => format!("(-1.0{suffix} / 0.0{suffix})"),
        "-0" | "-0.0" => format!("(-0.0{suffix})"),
        other => {
            let trimmed = other.strip_suffix("f32").unwrap_or(other);
            let with_dot = if trimmed.contains('.') || trimmed.contains(['e', 'E']) {
                trimmed.to_owned()
            } else {
                format!("{trimmed}.0")
            };
            format!("{with_dot}{suffix}")
        }
    }
}

fn record_field_types(ty: &Type, ctx: &TypePrintContext) -> Option<Vec<(String, Type)>> {
    let Type::Record(row) = ty else {
        return None;
    };
    let mut fields = Vec::new();
    collect_row(row, ctx, &mut fields);
    Some(fields)
}

fn collect_row(row: &Row, ctx: &TypePrintContext, out: &mut Vec<(String, Type)>) {
    for (elem, ty) in &row.entries {
        if let Elem::Named(name) = elem {
            out.push((name.clone(), ty.clone()));
        }
    }
    if let Some(tail) = &row.tail
        && let Type::Row(inner) = ctx.normalize(tail)
    {
        collect_row(&inner, ctx, out);
    }
}

fn needs_type_annotation(value: &PrintableValue) -> bool {
    match value {
        PrintableValue::List { items, .. } => {
            items.is_empty() || items.iter().any(needs_type_annotation)
        }
        PrintableValue::Tuple(items) => items.iter().any(needs_type_annotation),
        PrintableValue::Record { fields, .. } => {
            fields.iter().any(|(_, v)| needs_type_annotation(v))
        }
        PrintableValue::Constructor { name, fields } => {
            matches!(name.as_str(), "None" | "Ok" | "Err")
                || fields.iter().any(needs_type_annotation)
        }
        _ => false,
    }
}

fn is_closed_simple_type(ty: &Type, ctx: &TypePrintContext) -> bool {
    let norm = ctx.normalize(ty);
    match norm {
        Type::Con { .. } => true,
        Type::App { head, arg } => {
            is_closed_simple_type(&head, ctx) && is_closed_simple_type(&arg, ctx)
        }
        Type::Record(row) => {
            row.tail.is_none()
                && row
                    .entries
                    .iter()
                    .all(|(_, t)| is_closed_simple_type(t, ctx))
        }
        _ => false,
    }
}
