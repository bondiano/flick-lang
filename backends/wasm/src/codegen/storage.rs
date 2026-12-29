//! A local slot stores one carrier. Managed slots also remember their edge
//! node, so replacing a value never searches or rebuilds the parent's edges.
//! Immutable lists keep their packed element layout at the copy boundary.

use std::borrow::Cow;
use std::collections::BTreeMap;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind};
use flick_ir::{
    Expr, ExprKind, IrType, ItemKind, Program, Span, Stage, StorageFieldMode, StorageLayout,
    StorageOp, StorageOwner, TypeDecl, TypeInterner, TypeRef,
};
use wasm_encoder::{Instruction as I, ValType};

use super::aggregate::{as_u32, list_item, typed};
use super::body::{Body, mem};
use super::module::Generator;
use super::ownership::Kind;
use super::runtime::REGION;
use super::{CodegenError, Result};

// Region arguments are bound by a lexical storage operation, not by an
// enclosing type parameter. Close them before monomorphization so a helper
// called for two different element layouts gets two concrete bodies. This
// representation is private to the emitter, after portable IR validation.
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
                        *ty = signature(ty, &mut types);
                    }
                    close(body, &mut types, Some(type_params));
                }
                ItemKind::Destructure { body, .. } => close(body, &mut types, None),
                ItemKind::Instance { methods, .. } => {
                    for (_, body) in methods {
                        close(body, &mut types, None);
                    }
                }
                _ => {}
            }
        }
    }
    // Like other opaque runtime handles, a Local occupies one pointer even
    // when it is nested inside an aggregate (e.g. Result Errors (Local s r)).
    concrete.modules.push(flick_ir::Module {
        name: "$storage".into(),
        builtin: true,
        items: vec![],
        types: vec![TypeDecl {
            name: "Local".into(),
            params: vec!["region".into(), "row".into()],
            error: false,
            constructors: vec![],
            alias: None,
            foreign_forms: vec![],
        }],
        preambles: vec![],
        labels: BTreeMap::new(),
        initialization: flick_ir::Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: flick_ir::Exports::default(),
    });
    Cow::Owned(concrete)
}

// A local writer can retain a region binder solely for its effect. Once
// lowered to a synchronous arrow, that binder must have no remaining use
// in the value layout. Keep genuine polymorphism and dictionaries intact.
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

// Only the definition signature drives the specializer's boxed fallback.
// Keep the original application types so close can identify callback binders.
pub(super) fn signature(ty: &TypeRef, types: &mut TypeInterner) -> TypeRef {
    let IrType::Fun {
        param,
        stage,
        result,
    } = &**ty
    else {
        return ty.clone();
    };
    let lowered = signature(result, types);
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

fn close(e: &mut Expr, types: &mut TypeInterner, enclosing: Option<&[String]>) {
    let mut bind = |operand: &mut Expr, region: &str| {
        let marker = types.named("$wasm-region", region, vec![]);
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
        // Helpers used in the writer still take the region as a type
        // argument, even when the lambda was reduced to a section.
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
    e.each_child_mut(&mut |child| close(child, types, enclosing));
}

// [i64 carrier, i32 outgoing edge, i32 next touched slot]
const SLOT: u32 = 16;
pub(super) const SLOT_EDGE: u64 = 8;
pub(super) const SLOT_NEXT: u64 = 12;

fn slot(ty: &TypeRef, field: &str, write: bool, span: Span) -> Result<u64> {
    let bad = || CodegenError::at(span, "expected a closed local storage slot");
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
    let (mode, _) = layout.slot(field).ok_or_else(bad)?;
    if mode != StorageFieldMode::Mutable && (write || mode != StorageFieldMode::Plain) {
        return Err(bad());
    }
    let index = fields
        .iter()
        .position(|(name, _)| name == field)
        .ok_or_else(bad)?;
    Ok(index as u64 * u64::from(SLOT))
}

fn check_evidence(e: &SpecExpr, op: &StorageOp) -> Result<()> {
    if let SpecExprKind::Storage(_, _, Some(request)) = &e.kind {
        request
            .validate(op)
            .map_err(|why| CodegenError::at(e.span, why))?;
        if let Some(name) = request
            .required
            .iter()
            .find_map(flick_ir::MemoryProperty::capability)
        {
            return Err(CodegenError::at(
                e.span,
                format!("unsupported Wasm memory capability {name}"),
            ));
        }
    }
    Ok(())
}

impl Body {
    pub(super) fn storage(
        &mut self,
        g: &mut Generator<'_>,
        e: &SpecExpr,
        op: &StorageOp,
        args: &[SpecExpr],
        tail: bool,
    ) -> Result<bool> {
        use StorageOp as S;
        check_evidence(e, op)?;
        let span = e.span;
        let unsupported = || CodegenError::at(span, "unsupported Wasm seed expression: storage");
        refuse_slot(op, span)?;
        if op.capability() != "storage.local" {
            return Err(unsupported());
        }
        if let (S::Region { .. }, [body]) = (op, args) {
            self.enter_region();
            self.expr(g, body, false)?;
            return Ok(true);
        }
        if let (S::RegionParam { .. } | S::AtOnce, [body]) = (op, args) {
            self.expr(g, body, tail)?;
            return Ok(true);
        }
        let mut operands = Vec::with_capacity(args.len());
        for arg in args {
            self.lower(g, arg)?;
            operands.push(self.save(ValType::I64));
        }
        match (op, operands.as_slice()) {
            (S::Alloc { labels, .. }, values) if labels.len() == values.len() => {
                let bytes = as_u32(labels.len() as u64 * u64::from(SLOT), span)?;
                let ptr = self.allocate(g, bytes, 8);
                for ((label, &value), arg) in labels.iter().zip(values).zip(args) {
                    let offset = slot(typed(e)?, label, false, span)?;
                    self.ops([
                        I::LocalGet(ptr),
                        I::I32Const(as_u32(offset, span)?.cast_signed()),
                        I::I32Add,
                    ]);
                    let dest = self.save(ValType::I32);
                    let kind = self.value_kind(g, arg)?;
                    self.write_slot(g, ptr, dest, value, kind, true);
                }
                self.ops([I::LocalGet(ptr), I::I64ExtendI32U]);
            }
            (S::Load { field, .. }, [receiver]) => {
                let offset = slot(typed(&args[0])?, field, false, span)?;
                self.ops([
                    I::LocalGet(*receiver),
                    I::I32WrapI64,
                    I::I64Load(mem(offset, 3)),
                ]);
            }
            (S::Store { field, .. }, [receiver, value]) => {
                let offset = slot(typed(&args[0])?, field, true, span)?;
                self.ops([I::LocalGet(*receiver), I::I32WrapI64]);
                let parent = self.save(ValType::I32);
                self.ops([
                    I::LocalGet(parent),
                    I::I32Const(as_u32(offset, span)?.cast_signed()),
                    I::I32Add,
                ]);
                let dest = self.save(ValType::I32);
                let kind = self.value_kind(g, &args[1])?;
                self.write_slot(g, parent, dest, *value, kind, false);
                self.op(I::I64Const(0));
            }
            (S::ArrayMake { .. }, [len, value]) => {
                let kind = self.value_kind(g, &args[1])?;
                let data = self.array(g, *len, SLOT, 8);
                self.for_index(*len, |b, i| {
                    b.address(data, i, SLOT);
                    let dest = b.save(ValType::I32);
                    b.write_slot(g, data, dest, *value, kind, true);
                    Ok(())
                })?;
                self.descriptor(g, data, *len);
            }
            (S::ArrayLength, [a]) => self.length(*a),
            (S::ArrayLoad { .. }, [a, i]) => {
                self.checked_slot(*a, *i);
                self.op(I::I64Load(mem(0, 3)));
            }
            (S::ArrayStore { .. }, [a, i, value]) => {
                self.checked_slot(*a, *i);
                let dest = self.save(ValType::I32);
                self.ops([I::LocalGet(*a), I::I32WrapI64, I::I32Load(mem(0, 2))]);
                let parent = self.save(ValType::I32);
                let kind = self.value_kind(g, &args[2])?;
                self.write_slot(g, parent, dest, *value, kind, false);
                self.op(I::I64Const(0));
            }
            (S::ArrayFromList { .. } | S::ArrayToList { .. }, [source]) => {
                let into_list = matches!(op, S::ArrayToList { .. });
                let list = if into_list { e } else { &args[0] };
                self.copy_array(g, list, *source, into_list, span)?;
            }
            _ => return Err(unsupported()),
        }
        Ok(false)
    }

    fn copy_array(
        &mut self,
        g: &mut Generator<'_>,
        list: &SpecExpr,
        source: u32,
        into_list: bool,
        span: Span,
    ) -> Result<()> {
        let layout = g.layout(list_item(typed(list)?, span)?)?;
        let stride = as_u32(layout.size, span)?;
        self.length(source);
        let len = self.save(ValType::I64);
        let data = if into_list {
            self.array(g, len, stride, as_u32(layout.align, span)?)
        } else {
            self.array(g, len, SLOT, 8)
        };
        self.for_index(len, |b, i| {
            if into_list {
                b.index(source, i, SLOT);
                b.op(I::I64Load(mem(0, 3)));
                let value = b.save(ValType::I64);
                b.address(data, i, stride);
                let dest = b.save(ValType::I32);
                b.link_stored(g, data, &layout, false, value, span)?;
                b.store_value(&layout, false, 0, dest, value, span)?;
            } else {
                b.index(source, i, stride);
                b.load_value(&layout, false, 0, span)?;
                let value = b.save(ValType::I64);
                b.address(data, i, SLOT);
                let dest = b.save(ValType::I32);
                b.write_slot(g, data, dest, value, Kind::of(&layout), true);
            }
            Ok(())
        })?;
        self.descriptor(g, data, len);
        Ok(())
    }

    fn checked_slot(&mut self, a: u32, i: u32) {
        // The public API already raises IndexError. A malformed unchecked
        // primitive must still never address bytes outside its backing.
        self.op(I::LocalGet(i));
        self.length(a);
        self.op(I::I64GeU);
        self.trap_if();
        self.index(a, i, SLOT);
    }

    fn write_slot(
        &mut self,
        g: &Generator<'_>,
        parent: u32,
        dest: u32,
        value: u32,
        kind: Kind,
        fresh: bool,
    ) {
        if kind != Kind::Immediate {
            if fresh {
                // Clear both the edge node and the region list link.
                self.ops([
                    I::LocalGet(dest),
                    I::I64Const(0),
                    I::I64Store(mem(SLOT_EDGE, 3)),
                ]);
            } else {
                self.ops([
                    I::LocalGet(dest),
                    I::I32Load(mem(SLOT_NEXT, 2)),
                    I::I32Eqz,
                    I::If(wasm_encoder::BlockType::Empty),
                    I::LocalGet(parent),
                    I::Call(g.retain),
                    I::LocalGet(dest),
                    I::GlobalGet(REGION),
                    I::I32Store(mem(SLOT_NEXT, 2)),
                    I::LocalGet(dest),
                    I::GlobalSet(REGION),
                    I::End,
                ]);
            }
            self.ops([I::LocalGet(parent), I::LocalGet(dest)]);
            kind.address(self, value);
            self.op(I::Call(g.replace_edge));
        }
        self.ops([
            I::LocalGet(dest),
            I::LocalGet(value),
            I::I64Store(mem(0, 3)),
        ]);
    }
}

/// A buffer pool slot lives in an arena block, and direct Wasm has no arena
/// allocator.
fn refuse_slot(op: &StorageOp, span: Span) -> Result<()> {
    use StorageOp as S;
    if op.is_stack_buffer() {
        return Err(CodegenError::at(
            span,
            "direct Wasm linear scratch cannot certify physical host stack placement (`FLICK-T150`)",
        ));
    }
    if matches!(
        op,
        S::SlotLength | S::SlotLoad { .. } | S::SlotStore { .. } | S::SlotToList { .. }
    ) {
        return Err(CodegenError::at(
            span,
            "direct Wasm does not support arenas or buffer pools: a pool slot needs the vm, js \
             or go target",
        ));
    }
    Ok(())
}
