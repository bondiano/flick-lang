//! Converts cached serializable `#1012` [`WireValue`] data from a prior `let!`
//! phrase into an exact Go literal expression for `backends/go` replay mode.

use flick_backend::session::protocol::{ValueShape, WireValue};
use flick_backend_support::Known;
use flick_backend_support::names as js_names;
use flick_ir::{Constructor, IrType, ItemKind, Lang, Module, Rep, TypeRef};

use crate::codegen::names;

/// Converts a plain-data [`WireValue`] into a Go expression of type `flickrt.Value`,
/// using the binding's `IrType` (when available), optional [`ValueShape`], and
/// the program's modules (for exact hashed constructor tags).
pub(super) fn wire_to_go_literal(
    value: &WireValue,
    ty: Option<&IrType>,
    shape: Option<&ValueShape>,
    modules: &[&Module],
    lang: &Known,
) -> Option<String> {
    match value {
        WireValue::Unit => Some("flickrt.Unit".to_owned()),
        WireValue::Bool { value } => Some(if *value { "true" } else { "false" }.to_owned()),
        WireValue::Number { text } => Some(number_literal(text, ty, shape, lang)),
        WireValue::String { value } => Some(names::string(value)),
        WireValue::List { items, truncated } => {
            if *truncated > 0 {
                return None;
            }
            let elem_ty = list_elem_ir_type(ty, lang);
            let elem_shape = match shape {
                Some(ValueShape::List { elem }) => Some(elem.as_ref()),
                _ => None,
            };
            let mut out = String::from("[]flickrt.Value{");
            for (idx, item) in items.iter().enumerate() {
                if idx > 0 {
                    out.push_str(", ");
                }
                out.push_str(&wire_to_go_literal(
                    item, elem_ty, elem_shape, modules, lang,
                )?);
            }
            out.push('}');
            Some(out)
        }
        WireValue::Tuple { items } => {
            let item_tys = tuple_elem_ir_types(ty);
            let item_shapes = match shape {
                Some(ValueShape::Tuple { items }) => Some(items.as_slice()),
                _ => None,
            };
            let mut out = String::from("[]flickrt.Value{");
            for (idx, item) in items.iter().enumerate() {
                if idx > 0 {
                    out.push_str(", ");
                }
                let et = item_tys.and_then(|ts| ts.get(idx)).map(|t| &**t);
                let es = item_shapes.and_then(|ss| ss.get(idx));
                out.push_str(&wire_to_go_literal(item, et, es, modules, lang)?);
            }
            out.push('}');
            Some(out)
        }
        WireValue::Record { fields, truncated } => {
            if *truncated > 0 {
                return None;
            }
            let mut out = String::from("flickrt.Rec(");
            for (idx, (k, v)) in fields.iter().enumerate() {
                if idx > 0 {
                    out.push_str(", ");
                }
                let ft = record_field_ir_type(ty, k);
                let fs = record_field_shape(shape, k);
                out.push_str(&names::string(k));
                out.push_str(", ");
                out.push_str(&wire_to_go_literal(v, ft, fs, modules, lang)?);
            }
            out.push(')');
            Some(out)
        }
        WireValue::Constructor { name, fields } => {
            let (tag, field_tys) = resolve_constructor_tag(name, fields.len(), ty, modules, lang)?;
            let mut out = String::from("flickrt.Construct(");
            out.push_str(&names::string(&tag));
            for (idx, field) in fields.iter().enumerate() {
                out.push_str(", ");
                let ft = field_tys.get(idx);
                out.push_str(&wire_to_go_literal(field, ft, None, modules, lang)?);
            }
            out.push(')');
            Some(out)
        }
        WireValue::Function
        | WireValue::Task
        | WireValue::Ref { .. }
        | WireValue::Opaque { .. }
        | WireValue::Shown { .. }
        | WireValue::Cycle
        | WireValue::Ellipsis => None,
    }
}

fn number_literal(
    text: &str,
    ty: Option<&IrType>,
    shape: Option<&ValueShape>,
    lang: &Known,
) -> String {
    if let Some(digits) = text.strip_suffix('n') {
        return format!("flickrt.BigLit({})", names::string(digits));
    }
    if matches!(shape, Some(ValueShape::BigInt))
        || matches!(ty, Some(IrType::Named { module, name, .. }) if lang.is(Lang::BigInt, module, name))
    {
        return format!("flickrt.BigLit({})", names::string(text));
    }
    if let Some(IrType::Named { module, name, .. }) = ty {
        if lang.is(Lang::Int, module, name) {
            return format!("int32({text})");
        }
        if lang.is(Lang::Int8, module, name) {
            return format!("int8({text})");
        }
        if lang.is(Lang::Int16, module, name) {
            return format!("int16({text})");
        }
        if lang.is(Lang::Int64, module, name) {
            return format!("int64({text})");
        }
        if lang.is(Lang::UInt8, module, name) {
            return format!("uint8({text})");
        }
        if lang.is(Lang::UInt16, module, name) {
            return format!("uint16({text})");
        }
        if lang.is(Lang::UInt32, module, name) {
            return format!("uint32({text})");
        }
        if lang.is(Lang::UInt64, module, name) {
            return format!("uint64({text})");
        }
        if lang.is(Lang::Float32, module, name) {
            return float32_literal(text);
        }
        if lang.is(Lang::Float, module, name) {
            return float64_literal(text);
        }
    }
    match shape {
        Some(ValueShape::Int64) => format!("int64({text})"),
        Some(ValueShape::UInt64) => format!("uint64({text})"),
        Some(ValueShape::Float) => float64_literal(text),
        _ => {
            if matches!(text, "NaN" | "Infinity" | "-Infinity" | "-0")
                || text.contains('.')
                || text.contains('e')
                || text.contains('E')
            {
                float64_literal(text)
            } else if text.parse::<i32>().is_ok() {
                format!("int32({text})")
            } else if text.parse::<i64>().is_ok() {
                format!("int64({text})")
            } else if text.parse::<u64>().is_ok() {
                format!("uint64({text})")
            } else {
                format!("flickrt.BigLit({})", names::string(text))
            }
        }
    }
}

fn float64_literal(text: &str) -> String {
    match text {
        "NaN" => "flickrt.NaN".to_owned(),
        "Infinity" => "flickrt.Inf".to_owned(),
        "-Infinity" => "flickrt.NegInf".to_owned(),
        "-0" | "-0.0" => "flickrt.NegZero".to_owned(),
        other => format!("float64({other})"),
    }
}

fn float32_literal(text: &str) -> String {
    match text {
        "NaN" => "flickrt.NaN32".to_owned(),
        "Infinity" => "flickrt.Inf32".to_owned(),
        "-Infinity" => "flickrt.NegInf32".to_owned(),
        "-0" | "-0.0" => "flickrt.NegZero32".to_owned(),
        other => format!("float32({other})"),
    }
}

fn list_elem_ir_type<'a>(ty: Option<&'a IrType>, lang: &Known) -> Option<&'a IrType> {
    if let Some(IrType::Named { module, name, args }) = ty
        && lang.is(Lang::List, module, name)
    {
        return args.first().map(|t| &**t);
    }
    None
}

fn tuple_elem_ir_types(ty: Option<&IrType>) -> Option<&[TypeRef]> {
    match ty {
        Some(IrType::Tuple(items)) => Some(items.as_slice()),
        _ => None,
    }
}

fn record_field_ir_type<'a>(ty: Option<&'a IrType>, key: &str) -> Option<&'a IrType> {
    match ty {
        Some(IrType::Record { fields, .. }) => fields
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, field_ty)| &**field_ty),
        _ => None,
    }
}

fn record_field_shape<'a>(shape: Option<&'a ValueShape>, key: &str) -> Option<&'a ValueShape> {
    match shape {
        Some(ValueShape::Record { fields }) => {
            fields.iter().find(|(k, _)| k == key).map(|(_, s)| s)
        }
        _ => None,
    }
}

fn resolve_constructor_tag(
    ctor_name: &str,
    arity: usize,
    ty: Option<&IrType>,
    modules: &[&Module],
    lang: &Known,
) -> Option<(String, Vec<IrType>)> {
    match (ctor_name, arity) {
        ("None", 0) => return Some(("None".to_owned(), Vec::new())),
        ("Some", 1) => {
            let elem = match ty {
                Some(IrType::Named { args, .. }) => {
                    args.first().map(|t| (**t).clone()).into_iter().collect()
                }
                _ => Vec::new(),
            };
            return Some(("Some".to_owned(), elem));
        }
        ("Ok", 1) => {
            let ok_ty = match ty {
                Some(IrType::Named { args, .. }) => {
                    args.get(1).map(|t| (**t).clone()).into_iter().collect()
                }
                _ => Vec::new(),
            };
            return Some(("Success".to_owned(), ok_ty));
        }
        ("Err", 1) => {
            let err_ty = match ty {
                Some(IrType::Named { args, .. }) => {
                    args.first().map(|t| (**t).clone()).into_iter().collect()
                }
                _ => Vec::new(),
            };
            return Some(("Failure".to_owned(), err_ty));
        }
        _ => {}
    }

    // Prefer exact match against the declared `IrType::Named { module, name, .. }`.
    if let Some(IrType::Named { module, name, .. }) = ty
        && let Some(m) = modules.iter().find(|m| m.name == *module)
        && let Some(decl) = m.types.iter().find(|d| d.name == *name)
        && let Some(ctor) = decl
            .constructors
            .iter()
            .find(|c| c.name == ctor_name && c.fields.len() == arity)
    {
        let c = Constructor {
            module: m.name.clone(),
            ty: decl.name.clone(),
            name: ctor.name.clone(),
            arity,
            dicts: 0,
            rep: Rep::Tagged,
            fields: ctor.fields.clone(),
            type_args: Vec::new(),
        };
        let tag = compute_tag(&c, m, lang);
        return Some((tag, ctor.fields.iter().map(|t| (**t).clone()).collect()));
    }

    // Fallback: search newest phrase modules first, then remaining modules.
    for m in modules.iter().rev() {
        for decl in &m.types {
            if let Some(ctor) = decl
                .constructors
                .iter()
                .find(|c| c.name == ctor_name && c.fields.len() == arity)
            {
                let c = Constructor {
                    module: m.name.clone(),
                    ty: decl.name.clone(),
                    name: ctor.name.clone(),
                    arity,
                    dicts: 0,
                    rep: Rep::Tagged,
                    fields: ctor.fields.clone(),
                    type_args: Vec::new(),
                };
                let tag = compute_tag(&c, m, lang);
                return Some((tag, ctor.fields.iter().map(|t| (**t).clone()).collect()));
            }
        }
        for item in &m.items {
            if let ItemKind::Constructor(c) = &item.kind
                && c.name == ctor_name
                && c.arity == arity
            {
                let tag = compute_tag(c, m, lang);
                return Some((tag, c.fields.iter().map(|t| (**t).clone()).collect()));
            }
        }
    }
    None
}

fn compute_tag(c: &Constructor, module: &Module, lang: &Known) -> String {
    match js_names::native(lang, c) {
        Some(js_names::Native::Some) => "Some".to_owned(),
        Some(js_names::Native::None) => "None".to_owned(),
        Some(js_names::Native::Ok) => "Success".to_owned(),
        Some(js_names::Native::Err) => "Failure".to_owned(),
        None => js_names::tag(c, module.package.as_deref()),
    }
}
