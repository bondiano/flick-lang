//! Typed value extraction to [`PrintableValue`] and cause classification for
//! REPL output.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_core::repl::{
    PrintLimits, PrintOptions, PrintableValue, TypePrintContext, format_printable,
};
use flick_core::types::Type;

use crate::primitives;
use flick_vm_core::{
    CauseToken, Data, DefectCode, Error, Heap, ObjectId, ObjectToken, Reason, Value,
};

/// Renders a live heap value without type metadata in plain Flick syntax.
pub fn render_value(heap: &Heap, value: &Value) -> Result<String, Error> {
    let view = view_value(heap, value)?;
    Ok(format_printable(&view, &PrintOptions::plain()))
}

/// The [`PrintableValue`] of a live heap value without type metadata.
pub fn view_value(heap: &Heap, value: &Value) -> Result<PrintableValue, Error> {
    let ctx = TypePrintContext::default();
    extract_value(heap, value, None, &ctx, &PrintLimits::default())
}

/// Extracts an engine-independent [`PrintableValue`] from a live VM heap value
/// under optional type metadata, enforcing opaque-type hiding, depth/length
/// limits, and cycle detection through `Ref` cells.
pub fn extract_value(
    heap: &Heap,
    value: &Value,
    ty: Option<&Type>,
    ctx: &TypePrintContext,
    limits: &PrintLimits,
) -> Result<PrintableValue, Error> {
    let mut visiting = BTreeSet::new();
    extract_inner(heap, value, ty, ctx, limits, 0, &mut visiting)
}

/// Extracts a raw UTF-8 string from a live VM string value (`Data::String` or
/// `Data::Utf16`), returning `None` if `value` is not a string object.
pub fn extract_string(heap: &Heap, value: &Value) -> Result<Option<String>, Error> {
    let Value::Object(token) = value else {
        return Ok(None);
    };
    match &heap.object(token.id())?.data {
        Data::String(text) => Ok(Some(text.clone())),
        Data::Utf16(units) => Ok(Some(String::from_utf16_lossy(units))),
        _ => Ok(None),
    }
}

fn extract_inner(
    heap: &Heap,
    value: &Value,
    ty: Option<&Type>,
    ctx: &TypePrintContext,
    limits: &PrintLimits,
    depth: usize,
    visiting: &mut BTreeSet<ObjectId>,
) -> Result<PrintableValue, Error> {
    if depth >= limits.max_depth {
        return Ok(PrintableValue::Ellipsis);
    }
    if let Some(ty) = ty
        && let Some(opaque_name) = ctx.opaque_type_name(ty)
    {
        return Ok(PrintableValue::Opaque(opaque_name));
    }
    match value {
        Value::Unit => Ok(PrintableValue::Unit),
        Value::Bool(b) => Ok(PrintableValue::Bool(*b)),
        Value::Int(n) => Ok(PrintableValue::Number(n.to_string())),
        Value::Int8(n) => Ok(PrintableValue::Number(n.to_string())),
        Value::Int16(n) => Ok(PrintableValue::Number(n.to_string())),
        Value::Int64(n) => Ok(PrintableValue::Number(n.to_string())),
        Value::UInt8(n) => Ok(PrintableValue::Number(n.to_string())),
        Value::UInt16(n) => Ok(PrintableValue::Number(n.to_string())),
        Value::UInt32(n) => Ok(PrintableValue::Number(n.to_string())),
        Value::UInt64(n) => Ok(PrintableValue::Number(n.to_string())),
        Value::Float(f) => Ok(PrintableValue::Number(format_float(*f))),
        Value::Float32(f) => Ok(PrintableValue::Number(format_float(f64::from(*f)))),
        Value::Cell(cell) => extract_cell(heap, cell.id(), ty, ctx, limits, depth, visiting),
        Value::Object(token) => extract_object(heap, token.id(), ty, ctx, limits, depth, visiting),
        Value::Aggregate {
            tag,
            ordinary_fields,
            fields,
        } => extract_tagged(
            heap,
            tag,
            &fields[..(*ordinary_fields).min(fields.len())],
            ty,
            ctx,
            limits,
            depth,
            visiting,
        ),
        Value::Var(_) => Ok(PrintableValue::Opaque("var".to_owned())),
        Value::Lazy(_) => Ok(PrintableValue::Opaque("lazy".to_owned())),
        Value::Iterator(_) => Ok(PrintableValue::Opaque("iterator".to_owned())),
        Value::Owner(_) => Ok(PrintableValue::Opaque("owner".to_owned())),
        Value::Arena(_) => Ok(PrintableValue::Opaque("arena".to_owned())),
        Value::ArenaView(_) => Ok(PrintableValue::Opaque("arena-view".to_owned())),
        Value::ReuseNull => Ok(PrintableValue::Opaque("reuse-null".to_owned())),
    }
}

fn format_float(f: f64) -> String {
    if f.is_nan() {
        "NaN".to_owned()
    } else if f.is_infinite() {
        if f.is_sign_positive() {
            "Infinity".to_owned()
        } else {
            "-Infinity".to_owned()
        }
    } else if f.fract() == 0.0 && f.abs() < 1e16 {
        let mut out = String::new();
        let _ = write!(out, "{f:.1}");
        out
    } else {
        f.to_string()
    }
}

fn extract_cell(
    heap: &Heap,
    id: ObjectId,
    ty: Option<&Type>,
    ctx: &TypePrintContext,
    limits: &PrintLimits,
    depth: usize,
    visiting: &mut BTreeSet<ObjectId>,
) -> Result<PrintableValue, Error> {
    if !visiting.insert(id) {
        return Ok(PrintableValue::Cycle);
    }
    let result = match &heap.object(id)?.data {
        Data::Cell {
            contents: Some(val),
            ..
        } => {
            let inner_ty = ty.and_then(|t| ctx.ref_inner_type(t));
            let inner = extract_inner(
                heap,
                val,
                inner_ty.as_ref(),
                ctx,
                limits,
                depth + 1,
                visiting,
            )?;
            Ok(PrintableValue::Ref(Box::new(inner)))
        }
        _ => Ok(PrintableValue::Opaque("ref".to_owned())),
    };
    visiting.remove(&id);
    result
}

fn extract_object(
    heap: &Heap,
    id: ObjectId,
    ty: Option<&Type>,
    ctx: &TypePrintContext,
    limits: &PrintLimits,
    depth: usize,
    visiting: &mut BTreeSet<ObjectId>,
) -> Result<PrintableValue, Error> {
    match &heap.object(id)?.data {
        Data::String(text) => Ok(PrintableValue::String(text.clone())),
        Data::Utf16(units) => Ok(PrintableValue::String(String::from_utf16_lossy(units))),
        Data::BigInt(text) => Ok(PrintableValue::Number(format!("{text}n"))),
        Data::JsonNull => Ok(PrintableValue::Shown("null".to_owned())),
        Data::Bytes(bytes) => Ok(PrintableValue::Opaque(format!("bytes:{}", bytes.len()))),
        Data::BoxedAggregate { value, .. } => {
            extract_inner(heap, value, ty, ctx, limits, depth, visiting)
        }
        Data::Tagged {
            tag,
            ordinary_fields,
            fields,
            ..
        } => {
            let visible = &fields[..(*ordinary_fields).min(fields.len())];
            extract_tagged(heap, tag, visible, ty, ctx, limits, depth, visiting)
        }
        Data::ListSlice {
            backing,
            offset,
            len,
        } => {
            let Value::Object(btok) = backing else {
                return Ok(PrintableValue::List {
                    items: Vec::new(),
                    truncated: 0,
                });
            };
            let Data::Tagged { fields, .. } = &heap.object(btok.id())?.data else {
                return Ok(PrintableValue::List {
                    items: Vec::new(),
                    truncated: 0,
                });
            };
            extract_list(
                heap,
                &fields[*offset..*offset + *len],
                ty,
                ctx,
                limits,
                depth,
                visiting,
            )
        }
        Data::Record(fields) => {
            let shown = fields.len().min(limits.max_record_fields);
            let truncated = fields.len().saturating_sub(shown);
            let mut out = Vec::with_capacity(shown);
            for (label, val) in fields.iter().take(shown) {
                let field_ty = ty.and_then(|t| ctx.record_field_type(t, label));
                let view = extract_inner(
                    heap,
                    val,
                    field_ty.as_ref(),
                    ctx,
                    limits,
                    depth + 1,
                    visiting,
                )?;
                out.push((label.clone(), view));
            }
            Ok(PrintableValue::Record {
                fields: out,
                truncated,
            })
        }
        Data::Cell { .. } => extract_cell(heap, id, ty, ctx, limits, depth, visiting),
        Data::Closure { .. } | Data::MaskRestore { .. } => Ok(PrintableValue::Function),
        Data::Task { .. }
        | Data::MaskedTask { .. }
        | Data::CachedRunTask { .. }
        | Data::CachedInvalidateTask { .. }
        | Data::ExitTask(_) => Ok(PrintableValue::Task),
        Data::Layer(_) => Ok(PrintableValue::Opaque("Layer".to_owned())),
        Data::Context(_) => Ok(PrintableValue::Opaque("Context".to_owned())),
        Data::ServiceTag { key } => {
            let short = key.rsplit('.').next().unwrap_or(key);
            Ok(PrintableValue::Opaque(format!("service {short}")))
        }
        Data::BigDecimal { .. } | Data::RegExp { .. } | Data::Duration(_) => {
            let val = Value::Object(ObjectToken::from_raw(id));
            Ok(PrintableValue::Shown(primitives::show_value(heap, &val)?))
        }
        Data::Defect(spec) => Ok(PrintableValue::Opaque(format!(
            "defect: {}",
            spec.message()
        ))),
        Data::Label(label) => Ok(PrintableValue::String(label.clone())),
        Data::NativeHandle(_) => Ok(PrintableValue::Opaque("C handle".to_owned())),
        _ => Ok(PrintableValue::Opaque("value".to_owned())),
    }
}

fn extract_list(
    heap: &Heap,
    items: &[Value],
    ty: Option<&Type>,
    ctx: &TypePrintContext,
    limits: &PrintLimits,
    depth: usize,
    visiting: &mut BTreeSet<ObjectId>,
) -> Result<PrintableValue, Error> {
    let elem_ty = ty.and_then(|t| ctx.list_elem_type(t));
    let shown = items.len().min(limits.max_list_items);
    let truncated = items.len().saturating_sub(shown);
    let mut out = Vec::with_capacity(shown);
    for item in items.iter().take(shown) {
        out.push(extract_inner(
            heap,
            item,
            elem_ty.as_ref(),
            ctx,
            limits,
            depth + 1,
            visiting,
        )?);
    }
    Ok(PrintableValue::List {
        items: out,
        truncated,
    })
}

#[expect(clippy::too_many_arguments, reason = "recursive tagged extraction")]
fn extract_tagged(
    heap: &Heap,
    tag: &str,
    fields: &[Value],
    ty: Option<&Type>,
    ctx: &TypePrintContext,
    limits: &PrintLimits,
    depth: usize,
    visiting: &mut BTreeSet<ObjectId>,
) -> Result<PrintableValue, Error> {
    if tag == "$list" {
        return extract_list(heap, fields, ty, ctx, limits, depth, visiting);
    }
    if tag == "$tuple" {
        let elem_tys = ty.and_then(|t| ctx.tuple_elem_types(t));
        let mut out = Vec::with_capacity(fields.len());
        for (i, field) in fields.iter().enumerate() {
            let field_ty = elem_tys.as_ref().and_then(|ts| ts.get(i));
            out.push(extract_inner(
                heap,
                field,
                field_ty,
                ctx,
                limits,
                depth + 1,
                visiting,
            )?);
        }
        return Ok(PrintableValue::Tuple(out));
    }
    let short = tag.rsplit('.').next().unwrap_or(tag).to_owned();
    let field_tys = ty.map_or_default(|t| ctx.constructor_field_types(t, tag));
    let mut out = Vec::with_capacity(fields.len());
    for (i, field) in fields.iter().enumerate() {
        let field_ty = field_tys.get(i).and_then(Option::as_ref);
        out.push(extract_inner(
            heap,
            field,
            field_ty,
            ctx,
            limits,
            depth + 1,
            visiting,
        )?);
    }
    Ok(PrintableValue::Constructor {
        name: short,
        fields: out,
    })
}

/// Checks whether a failed cause represents an unhandled effect operation.
pub fn extract_unhandled_effect(heap: &Heap, cause: &CauseToken) -> Option<(String, String)> {
    let reasons = heap.cause_reasons(cause).ok()?;
    for reason in reasons {
        if let Reason::Die(val) = reason
            && let Ok(spec) = heap.defect(val)
            && let DefectCode::MissingHandler { effect, op } = spec.code()
        {
            return Some((effect.clone(), op.clone()));
        }
    }
    None
}

/// Checks whether a failed cause consists solely of interruption reasons.
pub fn is_interrupt_cause(heap: &Heap, cause: &CauseToken) -> bool {
    heap.cause_reasons(cause).is_ok_and(|mut reasons| {
        reasons.len() > 0 && reasons.all(|r| matches!(r, Reason::Interrupt { .. }))
    })
}

/// Formats a non-ordinary failure cause for display.
pub fn describe_cause(heap: &Heap, cause: &CauseToken) -> String {
    let Ok(reasons) = heap.cause_reasons(cause) else {
        return "runtime failure".to_owned();
    };
    let mut parts = Vec::new();
    for reason in reasons {
        match reason {
            Reason::Fail(v) => {
                let text = render_value(heap, v).unwrap_or_else(|_| "<error>".to_owned());
                parts.push(text);
            }
            Reason::Die(d) => {
                let text = primitives::describe_defect(heap, d)
                    .unwrap_or_else(|_| "runtime defect".to_owned());
                parts.push(text);
            }
            Reason::Interrupt { .. } => parts.push("interrupted".to_owned()),
        }
    }
    if parts.is_empty() {
        "runtime failure".to_owned()
    } else {
        parts.join("; ")
    }
}
