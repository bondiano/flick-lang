//! Pure `TypeRef` query and construction helpers for container-aware stage lifting.

use flick_ir::{Expr, TypeRef};

#[cfg(not(target_arch = "wasm32"))]
use flick_ir::{IrType, Stage};

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn con_curried_type(fields: &[TypeRef], result_ty: Option<&TypeRef>) -> Option<TypeRef> {
    let mut ty = result_ty?.clone();
    for field in fields.iter().rev() {
        ty = TypeRef::new(IrType::Fun {
            param: field.clone(),
            stage: Stage::Pure,
            result: ty,
        });
    }
    Some(ty)
}

#[cfg(target_arch = "wasm32")]
pub(super) fn con_curried_type(
    _fields: &[TypeRef],
    _result_ty: Option<&TypeRef>,
) -> Option<TypeRef> {
    None
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn cur_result_type(ty: Option<&IrType>) -> Option<TypeRef> {
    match ty? {
        IrType::Fun { result, .. } => Some(result.clone()),
        _ => None,
    }
}

#[cfg(target_arch = "wasm32")]
pub(super) fn cur_result_type(_ty: Option<&flick_ir::IrType>) -> Option<TypeRef> {
    None
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn fun_parts(ty: Option<&IrType>) -> (Option<TypeRef>, Option<TypeRef>) {
    match ty {
        Some(IrType::Fun { param, result, .. }) => (Some(param.clone()), Some(result.clone())),
        _ => (None, None),
    }
}

#[cfg(target_arch = "wasm32")]
pub(super) fn fun_parts(_ty: Option<&flick_ir::IrType>) -> (Option<TypeRef>, Option<TypeRef>) {
    (None, None)
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn single_type_arg(ty: Option<&IrType>) -> Option<TypeRef> {
    match ty? {
        IrType::Named { args, .. } if args.len() == 1 => Some(args[0].clone()),
        _ => None,
    }
}

#[cfg(target_arch = "wasm32")]
pub(super) fn single_type_arg(_ty: Option<&flick_ir::IrType>) -> Option<TypeRef> {
    None
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn named_type_args(ty: Option<&IrType>) -> Vec<TypeRef> {
    match ty {
        Some(IrType::Named { args, .. }) => args.clone(),
        _ => Vec::new(),
    }
}

#[cfg(target_arch = "wasm32")]
pub(super) fn named_type_args(_ty: Option<&flick_ir::IrType>) -> Vec<TypeRef> {
    Vec::new()
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn record_field_ty(ty: Option<&IrType>, label: &str) -> Option<TypeRef> {
    match ty? {
        IrType::Record { fields, .. } => fields
            .iter()
            .find(|(l, _)| l == label)
            .map(|(_, t)| t.clone()),
        _ => None,
    }
}

#[cfg(target_arch = "wasm32")]
pub(super) fn record_field_ty(_ty: Option<&flick_ir::IrType>, _label: &str) -> Option<TypeRef> {
    None
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn record_ty_from_fields(fields: &[(String, Expr)]) -> Option<TypeRef> {
    let mut tys: Vec<(String, TypeRef)> = fields
        .iter()
        .map(|(l, e)| Some((l.clone(), e.ty.clone()?)))
        .collect::<Option<_>>()?;
    flick_ir::sort_by_utf16(&mut tys, |(l, _)| l);
    Some(TypeRef::new(IrType::Record {
        fields: tys,
        tail: None,
    }))
}

#[cfg(target_arch = "wasm32")]
pub(super) fn record_ty_from_fields(_fields: &[(String, Expr)]) -> Option<TypeRef> {
    None
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn tuple_elems(ty: Option<&IrType>) -> Option<Vec<TypeRef>> {
    match ty? {
        IrType::Tuple(items) => Some(items.clone()),
        _ => None,
    }
}

#[cfg(target_arch = "wasm32")]
pub(super) fn tuple_elems(_ty: Option<&flick_ir::IrType>) -> Option<Vec<TypeRef>> {
    None
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn tuple_ty_from_items(items: &[Expr]) -> Option<TypeRef> {
    let tys: Vec<TypeRef> = items.iter().map(|e| e.ty.clone()).collect::<Option<_>>()?;
    Some(TypeRef::new(IrType::Tuple(tys)))
}

#[cfg(target_arch = "wasm32")]
pub(super) fn tuple_ty_from_items(_items: &[Expr]) -> Option<TypeRef> {
    None
}
