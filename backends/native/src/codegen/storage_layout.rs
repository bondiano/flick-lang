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
pub(super) fn for_layout(program: &Program) -> Cow<'_, Program> {
    if !program.storage_requirements().contains("storage.local") {
        return Cow::Borrowed(program);
    }
    let mut concrete = program.clone();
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
    Cow::Owned(concrete)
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

pub(super) fn local_record_slot(
    ty: Option<&TypeRef>,
    field: &str,
    write: bool,
    span: Span,
) -> Result<(usize, TypeRef), CodegenError> {
    let bad = || CodegenError::at(span, "expected a closed local storage record layout");
    let ty = ty.ok_or_else(bad)?;
    let IrType::Named { module, name, args } = &**ty else {
        return Err(bad());
    };
    let [region, row] = args.as_slice() else {
        return Err(bad());
    };
    if module != "$storage" || name != "Local" {
        return Err(bad());
    }
    let IrType::Record { fields, tail: None } = &**row else {
        return Err(bad());
    };
    let layout = StorageLayout {
        owner: StorageOwner::Local(region.to_string()),
        fields,
        tail: None,
    };
    let (mode, fty) = layout.slot(field).ok_or_else(bad)?;
    if mode != StorageFieldMode::Mutable && (write || mode != StorageFieldMode::Plain) {
        return Err(bad());
    }
    let index = fields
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
