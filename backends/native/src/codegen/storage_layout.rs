//! Pre-monomorphization region closure and slot layout queries for `storage.local`.

use std::borrow::Cow;
use std::collections::BTreeMap;

use flick_ir::{
    Expr, ExprKind, IrType, ItemKind, Program, Span, Stage, StorageFieldMode, StorageLayout,
    StorageOp, StorageOwner, TypeDecl, TypeInterner, TypeRef,
};

use super::CodegenError;

/// Closes lexical region binders before monomorphization so local storage helpers
/// called at distinct element types get distinct concrete specializations.
pub(super) fn for_layout(mut program: Cow<'_, Program>) -> Cow<'_, Program> {
    let reqs = program.storage_requirements();
    if !reqs.contains("storage.local") && !reqs.contains(flick_ir::HOST_STACK_CAPABILITY) {
        return program;
    }
    let concrete = program.to_mut();
    let mut types = TypeInterner::new();
    for module in &mut concrete.modules {
        for item in &mut module.items {
            match &mut item.kind {
                ItemKind::Value {
                    ty,
                    type_params,
                    body,
                    ..
                } => {
                    if let Some(ty) = ty {
                        *ty = close_signature(ty, &mut types);
                    }
                    close_expr(body, &mut types, Some(type_params));
                }
                ItemKind::Destructure { body, .. } => close_expr(body, &mut types, None),
                ItemKind::Instance { methods, .. } => {
                    for (_, body) in methods {
                        close_expr(body, &mut types, None);
                    }
                }
                _ => {}
            }
        }
    }
    if !concrete.modules.iter().any(|m| m.name == "$storage") {
        concrete.modules.push(flick_ir::Module {
            name: "$storage".into(),
            builtin: true,
            items: Vec::new(),
            types: vec![TypeDecl {
                name: "Local".into(),
                params: vec!["region".into(), "row".into()],
                error: false,
                constructors: Vec::new(),
                alias: None,
                foreign_forms: Vec::new(),
            }],
            preambles: Vec::new(),
            labels: BTreeMap::new(),
            initialization: flick_ir::Initialization::default(),
            records: BTreeMap::new(),
            package: None,
            exports: flick_ir::Exports::default(),
        });
    }
    program
}

fn erased_writer(ty: &TypeRef) -> Option<(&str, &TypeRef)> {
    fn independent(ty: &IrType, region: &str) -> bool {
        match ty {
            IrType::Var(name) => return name != region,
            IrType::Record { tail: Some(_), .. }
            | IrType::Forall { .. }
            | IrType::Exists { .. } => return false,
            _ => {}
        }
        let mut valid = true;
        ty.each_child(&mut |child| valid = valid && independent(child, region));
        valid
    }

    let IrType::Forall {
        vars,
        constraints,
        body,
    } = &**ty
    else {
        return None;
    };
    let [region] = vars.as_slice() else {
        return None;
    };
    if !constraints.is_empty()
        || !matches!(
            &**body,
            IrType::Fun {
                stage: Stage::Sync,
                ..
            }
        )
    {
        return None;
    }
    independent(body, region).then_some((region, body))
}

fn close_signature(ty: &TypeRef, types: &mut TypeInterner) -> TypeRef {
    let IrType::Fun {
        param,
        stage,
        result,
    } = &**ty
    else {
        return ty.clone();
    };
    let lowered = close_signature(result, types);
    let writer = erased_writer(param);
    if writer.is_none() && result.ptr_eq(&lowered) {
        return ty.clone();
    }
    types.fun(
        writer.map_or(param, |(_, body)| body).clone(),
        *stage,
        lowered,
    )
}

fn close_expr(e: &mut Expr, types: &mut TypeInterner, enclosing: Option<&[String]>) {
    let mut bind = |operand: &mut Expr, region: &str| {
        let marker = types.named("$native-region", region, Vec::new());
        operand.each_type_ref_mut(&mut |ty| *ty = ty.substitute(&[(region, &marker)], types));
    };
    match &mut e.kind {
        ExprKind::Storage(storage) => {
            if let StorageOp::Region { region } = &storage.op {
                for operand in &mut storage.operands {
                    bind(operand, region);
                }
            }
        }
        ExprKind::App { func, arg, .. } => {
            if let Some(IrType::Fun { param, .. }) = func.ty.as_deref()
                && let Some((region, _)) = erased_writer(param)
                && enclosing.is_some_and(|vars| !vars.iter().any(|v| v == region))
                && matches!(arg.kind, ExprKind::Lambda { .. })
            {
                bind(arg, region);
            }
        }
        _ => {}
    }
    e.each_child_mut(&mut |child| close_expr(child, types, enclosing));
}

pub(super) fn storage_layout_of(ty: &IrType) -> Option<StorageLayout<'_>> {
    if let Some(layout) = StorageLayout::from_type(ty) {
        return Some(layout);
    }
    let IrType::Named { module, name, args } = ty else {
        return None;
    };
    if module != "$storage" {
        return None;
    }
    let (owner, row) = match (name.as_str(), args.as_slice()) {
        ("Local", [region, row]) => (StorageOwner::Local(region.to_string()), row),
        ("Confined", [row]) => (StorageOwner::Confined, row),
        ("Exclusive", [row]) => (StorageOwner::Exclusive, row),
        ("Shared", [row]) => (StorageOwner::Shared, row),
        _ => return None,
    };
    let IrType::Record { fields, tail } = &**row else {
        return None;
    };
    Some(StorageLayout {
        owner,
        fields,
        tail: tail.as_deref(),
    })
}

pub(super) fn local_record_slot(
    ty: Option<&TypeRef>,
    field: &str,
    write: bool,
    span: Span,
) -> Result<(usize, TypeRef), CodegenError> {
    let bad = || CodegenError::at(span, "expected a closed local storage record layout");
    let ty = ty.ok_or_else(bad)?;
    let layout = storage_layout_of(ty).ok_or_else(bad)?;
    if layout.tail.is_some() {
        return Err(bad());
    }
    let (mode, fty) = layout.slot(field).ok_or_else(bad)?;
    if mode != StorageFieldMode::Mutable
        && (write || !matches!(mode, StorageFieldMode::Plain | StorageFieldMode::Atomic))
    {
        return Err(bad());
    }
    let index = layout
        .fields
        .iter()
        .position(|(n, _)| n == field)
        .ok_or_else(bad)?;
    Ok((index, fty.clone()))
}

pub(super) fn array_elem_type_from_expr(ty: Option<&TypeRef>) -> Option<&TypeRef> {
    let IrType::Named { args, .. } = &**ty? else {
        return None;
    };
    args.last()
}

pub(super) fn is_atomic_record_layout(ty: Option<&TypeRef>) -> bool {
    let Some(ty) = ty else {
        return false;
    };
    let Some(layout) = storage_layout_of(ty) else {
        return false;
    };
    layout.owner == StorageOwner::Shared
        || layout
            .fields
            .iter()
            .any(|(n, _)| matches!(layout.slot(n), Some((StorageFieldMode::Atomic, _))))
}

pub(super) fn atomic_record_fields(
    ty: Option<&TypeRef>,
    span: Span,
) -> Result<Vec<(String, StorageFieldMode, TypeRef)>, CodegenError> {
    let bad = || CodegenError::at(span, "expected a closed atomic storage record layout");
    let ty = ty.ok_or_else(bad)?;
    let layout = storage_layout_of(ty).ok_or_else(bad)?;
    if layout.tail.is_some() {
        return Err(bad());
    }
    let mut out = Vec::with_capacity(layout.fields.len());
    for (name, _) in layout.fields {
        let (mode, fty) = layout.slot(name).ok_or_else(bad)?;
        out.push((name.clone(), mode, fty.clone()));
    }
    Ok(out)
}
