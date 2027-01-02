//! Checked allocation of [`EmbedValue`] onto [`crate::reference::Heap`] against
//! closed [`flick_core::types::Type`] metadata.

use std::collections::BTreeMap;

use flick_core::iface::{Interface, Namespace};
use flick_core::ir::Lit;
use flick_core::types::{Elem, Row, Type, show_type};

use super::EmbedError;
use super::value::{
    EmbedValue, MAX_VALUE_DEPTH, map_heap_err, normalize_type, strip_wrappers, subst_type,
};
use crate::reference::{Data, Heap, Value};

/// Allocates `value` on `heap` after validating it against `expected` (when supplied).
/// On any validation or allocation error, releases every intermediate heap slot.
pub(crate) fn to_heap_value(
    heap: &mut Heap,
    value: &EmbedValue,
    expected: Option<&Type>,
    interfaces: &BTreeMap<String, Interface>,
    context: &str,
) -> Result<Value, EmbedError> {
    to_heap_inner(heap, value, expected, interfaces, context, 0)
}

fn to_heap_inner(
    heap: &mut Heap,
    value: &EmbedValue,
    expected: Option<&Type>,
    interfaces: &BTreeMap<String, Interface>,
    context: &str,
    depth: usize,
) -> Result<Value, EmbedError> {
    if depth >= MAX_VALUE_DEPTH {
        return Err(EmbedError::HostError(format!(
            "value nesting depth exceeds {MAX_VALUE_DEPTH} in {context}"
        )));
    }
    let Some(expected_ty) = expected else {
        return to_heap_untyped(heap, value, context, depth);
    };
    let norm = normalize_type(expected_ty, interfaces);
    if matches!(norm, Type::Var(_)) {
        return to_heap_untyped(heap, value, context, depth);
    }
    match &norm {
        Type::Tuple(elem_tys) => {
            let EmbedValue::Tuple(items) = value else {
                return Err(mismatch(context, &norm, value.type_name()));
            };
            if items.len() != elem_tys.len() {
                return Err(EmbedError::TypeMismatch {
                    context: context.to_owned(),
                    expected: show_type(&norm),
                    actual: format!("{}-element tuple", items.len()),
                });
            }
            let mut allocated = Vec::with_capacity(items.len());
            for (i, (item, elem_ty)) in items.iter().zip(elem_tys.iter()).enumerate() {
                let child_ctx = format!("{context}.{i}");
                match to_heap_inner(heap, item, Some(elem_ty), interfaces, &child_ctx, depth + 1) {
                    Ok(v) => allocated.push(v),
                    Err(err) => {
                        let _ = heap.drop_values(allocated);
                        return Err(err);
                    }
                }
            }
            heap.construct("$tuple", allocated).map_err(map_heap_err)
        }
        Type::Record(row) => {
            let EmbedValue::Record(fields) = value else {
                return Err(mismatch(context, &norm, value.type_name()));
            };
            validate_and_alloc_record(heap, fields, row, &norm, interfaces, context, depth)
        }
        _ => {
            let (con_head, args) = norm.spine();
            let Type::Con { module, name } = con_head else {
                return Err(mismatch(context, &norm, value.type_name()));
            };
            to_heap_con(
                heap, value, module, name, &args, &norm, interfaces, context, depth,
            )
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "typed constructor dispatch")]
fn to_heap_con(
    heap: &mut Heap,
    value: &EmbedValue,
    module: &str,
    name: &str,
    args: &[&Type],
    norm: &Type,
    interfaces: &BTreeMap<String, Interface>,
    context: &str,
    depth: usize,
) -> Result<Value, EmbedError> {
    if module == "Prelude" {
        match (name, args) {
            ("Unit", []) => {
                return match value {
                    EmbedValue::Unit => Ok(Value::Unit),
                    _ => Err(mismatch(context, norm, value.type_name())),
                };
            }
            ("Bool", []) => {
                return match value {
                    EmbedValue::Bool(b) => Ok(Value::Bool(*b)),
                    _ => Err(mismatch(context, norm, value.type_name())),
                };
            }
            ("Int", []) => {
                return match value {
                    EmbedValue::Int(n) => Ok(Value::Int(*n)),
                    _ => Err(mismatch(context, norm, value.type_name())),
                };
            }
            ("Int64", []) => {
                return match value {
                    EmbedValue::Int64(n) => Ok(Value::Int64(*n)),
                    _ => Err(mismatch(context, norm, value.type_name())),
                };
            }
            ("Float", []) => {
                return match value {
                    EmbedValue::Float(f) => Ok(Value::Float(*f)),
                    _ => Err(mismatch(context, norm, value.type_name())),
                };
            }
            ("String", []) => {
                return match value {
                    EmbedValue::String(s) => {
                        heap.literal(&Lit::String(s.clone())).map_err(map_heap_err)
                    }
                    _ => Err(mismatch(context, norm, value.type_name())),
                };
            }
            ("List", [elem_ty]) => {
                let EmbedValue::List(items) = value else {
                    return Err(mismatch(context, norm, value.type_name()));
                };
                let mut allocated = Vec::with_capacity(items.len());
                for (i, item) in items.iter().enumerate() {
                    let child_ctx = format!("{context}[{i}]");
                    match to_heap_inner(
                        heap,
                        item,
                        Some(elem_ty),
                        interfaces,
                        &child_ctx,
                        depth + 1,
                    ) {
                        Ok(v) => allocated.push(v),
                        Err(err) => {
                            let _ = heap.drop_values(allocated);
                            return Err(err);
                        }
                    }
                }
                return heap.construct("$list", allocated).map_err(map_heap_err);
            }
            ("Option", [inner_ty]) => {
                return alloc_option_variant(
                    heap, value, inner_ty, norm, interfaces, context, depth,
                );
            }
            ("Result", [err_ty, ok_ty]) => {
                return alloc_result_variant(
                    heap, value, err_ty, ok_ty, norm, interfaces, context, depth,
                );
            }
            _ => {}
        }
    }
    if module == "Bytes" && name == "Bytes" && args.is_empty() {
        return match value {
            EmbedValue::Bytes(bytes) => heap
                .try_allocate(Data::Bytes(bytes.clone().into()))
                .map_err(map_heap_err),
            _ => Err(mismatch(context, norm, value.type_name())),
        };
    }
    alloc_user_adt_variant(
        heap, value, module, name, args, norm, interfaces, context, depth,
    )
}

fn validate_and_alloc_record(
    heap: &mut Heap,
    fields: &BTreeMap<String, EmbedValue>,
    row: &Row,
    norm: &Type,
    interfaces: &BTreeMap<String, Interface>,
    context: &str,
    depth: usize,
) -> Result<Value, EmbedError> {
    let mut expected_map: BTreeMap<String, &Type> = BTreeMap::new();
    for (elem, fty) in &row.entries {
        if let Elem::Named(label) = elem {
            expected_map.insert(label.clone(), fty);
        }
    }
    for req_label in expected_map.keys() {
        if !fields.contains_key(req_label) {
            return Err(EmbedError::TypeMismatch {
                context: context.to_owned(),
                expected: show_type(norm),
                actual: format!("record missing required field `{req_label}`"),
            });
        }
    }
    if row.tail.is_none() {
        for actual_label in fields.keys() {
            if !expected_map.contains_key(actual_label) {
                return Err(EmbedError::TypeMismatch {
                    context: context.to_owned(),
                    expected: show_type(norm),
                    actual: format!("record has unexpected field `{actual_label}`"),
                });
            }
        }
    }
    let mut allocated: Vec<(String, Value)> = Vec::with_capacity(fields.len());
    for (label, fval) in fields {
        let fty = expected_map.get(label).copied();
        let child_ctx = format!("{context}.{label}");
        match to_heap_inner(heap, fval, fty, interfaces, &child_ctx, depth + 1) {
            Ok(v) => allocated.push((label.clone(), v)),
            Err(err) => {
                let vals: Vec<Value> = allocated.into_iter().map(|(_, v)| v).collect();
                let _ = heap.drop_values(vals);
                return Err(err);
            }
        }
    }
    heap.record(allocated).map_err(map_heap_err)
}

fn alloc_option_variant(
    heap: &mut Heap,
    value: &EmbedValue,
    inner_ty: &Type,
    norm: &Type,
    interfaces: &BTreeMap<String, Interface>,
    context: &str,
    depth: usize,
) -> Result<Value, EmbedError> {
    let EmbedValue::Variant { tag, fields } = value else {
        return Err(mismatch(context, norm, value.type_name()));
    };
    match tag.as_str() {
        "None" | "Prelude.Option.None" => {
            if !fields.is_empty() {
                return Err(EmbedError::TypeMismatch {
                    context: context.to_owned(),
                    expected: "Option.None (0 fields)".to_owned(),
                    actual: format!("{tag} ({} fields)", fields.len()),
                });
            }
            heap.construct("Prelude.Option.None", Vec::new())
                .map_err(map_heap_err)
        }
        "Some" | "Prelude.Option.Some" => {
            let [only] = fields.as_slice() else {
                return Err(EmbedError::TypeMismatch {
                    context: context.to_owned(),
                    expected: "Option.Some (1 field)".to_owned(),
                    actual: format!("{tag} ({} fields)", fields.len()),
                });
            };
            let v = to_heap_inner(
                heap,
                only,
                Some(inner_ty),
                interfaces,
                &format!("{context}.Some"),
                depth + 1,
            )?;
            heap.construct("Prelude.Option.Some", vec![v])
                .map_err(map_heap_err)
        }
        _ => Err(EmbedError::TypeMismatch {
            context: context.to_owned(),
            expected: show_type(norm),
            actual: format!("unknown Option constructor `{tag}`"),
        }),
    }
}

#[expect(clippy::too_many_arguments, reason = "Result ADT variant builder")]
fn alloc_result_variant(
    heap: &mut Heap,
    value: &EmbedValue,
    err_ty: &Type,
    ok_ty: &Type,
    norm: &Type,
    interfaces: &BTreeMap<String, Interface>,
    context: &str,
    depth: usize,
) -> Result<Value, EmbedError> {
    let EmbedValue::Variant { tag, fields } = value else {
        return Err(mismatch(context, norm, value.type_name()));
    };
    match tag.as_str() {
        "Ok" | "Prelude.Result.Ok" => {
            let [only] = fields.as_slice() else {
                return Err(EmbedError::TypeMismatch {
                    context: context.to_owned(),
                    expected: "Result.Ok (1 field)".to_owned(),
                    actual: format!("{tag} ({} fields)", fields.len()),
                });
            };
            let v = to_heap_inner(
                heap,
                only,
                Some(ok_ty),
                interfaces,
                &format!("{context}.Ok"),
                depth + 1,
            )?;
            heap.construct("Prelude.Result.Ok", vec![v])
                .map_err(map_heap_err)
        }
        "Err" | "Prelude.Result.Err" => {
            let [only] = fields.as_slice() else {
                return Err(EmbedError::TypeMismatch {
                    context: context.to_owned(),
                    expected: "Result.Err (1 field)".to_owned(),
                    actual: format!("{tag} ({} fields)", fields.len()),
                });
            };
            let v = to_heap_inner(
                heap,
                only,
                Some(err_ty),
                interfaces,
                &format!("{context}.Err"),
                depth + 1,
            )?;
            heap.construct("Prelude.Result.Err", vec![v])
                .map_err(map_heap_err)
        }
        _ => Err(EmbedError::TypeMismatch {
            context: context.to_owned(),
            expected: show_type(norm),
            actual: format!("unknown Result constructor `{tag}`"),
        }),
    }
}

#[expect(clippy::too_many_arguments, reason = "user ADT variant validation")]
fn alloc_user_adt_variant(
    heap: &mut Heap,
    value: &EmbedValue,
    module: &str,
    type_name: &str,
    type_args: &[&Type],
    norm: &Type,
    interfaces: &BTreeMap<String, Interface>,
    context: &str,
    depth: usize,
) -> Result<Value, EmbedError> {
    let EmbedValue::Variant { tag, fields } = value else {
        return Err(mismatch(context, norm, value.type_name()));
    };
    let short_ctor = tag.rsplit('.').next().unwrap_or(tag.as_str());
    let canonical_tag = format!("{module}.{type_name}.{short_ctor}");
    if tag != short_ctor && tag != &canonical_tag {
        return Err(EmbedError::TypeMismatch {
            context: context.to_owned(),
            expected: show_type(norm),
            actual: format!("variant `{tag}`"),
        });
    }
    let Some(iface) = interfaces.get(module) else {
        return Err(mismatch(context, norm, value.type_name()));
    };
    let Some(ctor_export) = iface.exports.iter().find(|e| {
        e.entity.namespace == Namespace::Constructor
            && e.entity.module == module
            && e.entity.name == short_ctor
            && e.parent.as_deref() == Some(type_name)
    }) else {
        return Err(EmbedError::TypeMismatch {
            context: context.to_owned(),
            expected: show_type(norm),
            actual: format!("unknown constructor `{tag}` for `{module}.{type_name}`"),
        });
    };
    let Some(ctor_scheme) = &ctor_export.scheme else {
        return Err(mismatch(context, norm, value.type_name()));
    };
    let field_tys = instantiate_ctor_fields(ctor_scheme, type_args);
    if fields.len() != field_tys.len() {
        return Err(EmbedError::TypeMismatch {
            context: context.to_owned(),
            expected: format!("{short_ctor} ({} field(s))", field_tys.len()),
            actual: format!("{tag} ({} field(s))", fields.len()),
        });
    }
    let mut allocated = Vec::with_capacity(fields.len());
    for (i, (field_val, field_ty)) in fields.iter().zip(field_tys.iter()).enumerate() {
        let child_ctx = format!("{context}.{short_ctor}[{i}]");
        match to_heap_inner(
            heap,
            field_val,
            Some(field_ty),
            interfaces,
            &child_ctx,
            depth + 1,
        ) {
            Ok(v) => allocated.push(v),
            Err(err) => {
                let _ = heap.drop_values(allocated);
                return Err(err);
            }
        }
    }
    heap.construct(&canonical_tag, allocated)
        .map_err(map_heap_err)
}

fn instantiate_ctor_fields(ctor_scheme: &Type, type_args: &[&Type]) -> Vec<Type> {
    let (vars, body) = match ctor_scheme {
        Type::Forall { vars, body, .. } => (vars.as_slice(), body.as_ref()),
        other => (&[][..], other),
    };
    let mut subst = BTreeMap::new();
    for (binder, arg) in vars.iter().zip(type_args.iter()) {
        subst.insert(binder.name.clone(), (*arg).clone());
    }
    let mut cur = subst_type(body, &subst);
    let mut fields = Vec::new();
    while let Type::Fun { param, result, .. } = strip_wrappers(&cur).clone() {
        fields.push(*param);
        cur = *result;
    }
    fields
}

fn to_heap_untyped(
    heap: &mut Heap,
    value: &EmbedValue,
    context: &str,
    depth: usize,
) -> Result<Value, EmbedError> {
    if depth >= MAX_VALUE_DEPTH {
        return Err(EmbedError::HostError(format!(
            "value nesting depth exceeds {MAX_VALUE_DEPTH} in {context}"
        )));
    }
    match value {
        EmbedValue::Unit => Ok(Value::Unit),
        EmbedValue::Bool(b) => Ok(Value::Bool(*b)),
        EmbedValue::Int(n) => Ok(Value::Int(*n)),
        EmbedValue::Int64(n) => Ok(Value::Int64(*n)),
        EmbedValue::Float(f) => Ok(Value::Float(*f)),
        EmbedValue::String(s) => heap.literal(&Lit::String(s.clone())).map_err(map_heap_err),
        EmbedValue::Bytes(bytes) => heap
            .try_allocate(Data::Bytes(bytes.clone().into()))
            .map_err(map_heap_err),
        EmbedValue::List(items) => {
            let allocated = alloc_untyped_vec(heap, items, context, depth + 1)?;
            heap.construct("$list", allocated).map_err(map_heap_err)
        }
        EmbedValue::Tuple(items) => {
            let allocated = alloc_untyped_vec(heap, items, context, depth + 1)?;
            heap.construct("$tuple", allocated).map_err(map_heap_err)
        }
        EmbedValue::Record(fields) => {
            let mut allocated = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                match to_heap_untyped(heap, v, context, depth + 1) {
                    Ok(hv) => allocated.push((k.clone(), hv)),
                    Err(err) => {
                        let vals: Vec<Value> = allocated.into_iter().map(|(_, v)| v).collect();
                        let _ = heap.drop_values(vals);
                        return Err(err);
                    }
                }
            }
            heap.record(allocated).map_err(map_heap_err)
        }
        EmbedValue::Variant { tag, fields } => {
            let allocated = alloc_untyped_vec(heap, fields, context, depth + 1)?;
            heap.construct(tag, allocated).map_err(map_heap_err)
        }
        EmbedValue::Lease(_) => Err(EmbedError::TypeMismatch {
            context: context.to_owned(),
            expected: "plain data value".to_owned(),
            actual: value.type_name().to_owned(),
        }),
    }
}

fn alloc_untyped_vec(
    heap: &mut Heap,
    items: &[EmbedValue],
    context: &str,
    depth: usize,
) -> Result<Vec<Value>, EmbedError> {
    let mut allocated = Vec::with_capacity(items.len());
    for item in items {
        match to_heap_untyped(heap, item, context, depth) {
            Ok(v) => allocated.push(v),
            Err(err) => {
                let _ = heap.drop_values(allocated);
                return Err(err);
            }
        }
    }
    Ok(allocated)
}

fn mismatch(context: &str, expected: &Type, actual: &str) -> EmbedError {
    EmbedError::TypeMismatch {
        context: context.to_owned(),
        expected: show_type(expected),
        actual: actual.to_owned(),
    }
}
