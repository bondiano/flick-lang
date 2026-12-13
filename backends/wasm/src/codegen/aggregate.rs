use flick_backend_support::layout::{
    DataLayout, Discriminant, FieldLayout, Primitive, TypeLayout, TypeRepr,
};
use flick_backend_support::specialize::{SpecExpr, SpecExprKind as E};
use flick_ir::{IrType, Span, TypeRef};
use wasm_encoder::{Instruction as I, ValType};

use super::body::{Body, mem};
use super::module::Generator;
use super::{CodegenError, Result};

pub(super) fn typed(e: &SpecExpr) -> Result<&TypeRef> {
    if let Some(ty) = &e.ty {
        return Ok(ty);
    }
    match &e.kind {
        E::Box {
            from_ty: Some(ty), ..
        }
        | E::Unbox { to_ty: ty, .. } => Ok(ty),
        E::App { func, .. } => {
            if let IrType::Fun { result, .. } = &**typed(func)? {
                Ok(result)
            } else {
                Err(CodegenError::at(
                    e.span,
                    "application has no concrete result type",
                ))
            }
        }
        _ => Err(CodegenError::at(
            e.span,
            "Wasm seed needs concrete layout for this value",
        )),
    }
}

/// Box and unbox share a carrier in the direct backend. Inspect the expression
/// beneath those coercions when recognizing a literal or a local operand.
pub(super) fn uncoerced(mut expr: &SpecExpr) -> &SpecExpr {
    while let E::Box { expr: inner, .. } | E::Unbox { expr: inner, .. } = &expr.kind {
        expr = inner;
    }
    expr
}

pub(super) fn list_item(ty: &TypeRef, span: Span) -> Result<&TypeRef> {
    if let IrType::Named { args, .. } = &**ty
        && let [item] = args.as_slice()
    {
        return Ok(item);
    }
    Err(CodegenError::at(span, "list has no concrete element type"))
}

pub(super) fn integer_load(size: u64, signed: bool, offset: u64) -> I<'static> {
    match (size, signed) {
        (1, true) => I::I64Load8S(mem(offset, 0)),
        (1, false) => I::I64Load8U(mem(offset, 0)),
        (2, true) => I::I64Load16S(mem(offset, 1)),
        (2, false) => I::I64Load16U(mem(offset, 1)),
        (4, true) => I::I64Load32S(mem(offset, 2)),
        (4, false) => I::I64Load32U(mem(offset, 2)),
        (8, _) => I::I64Load(mem(offset, 3)),
        _ => unreachable!("scalar size"),
    }
}

fn integer_store(size: u64, offset: u64) -> I<'static> {
    match size {
        1 => I::I64Store8(mem(offset, 0)),
        2 => I::I64Store16(mem(offset, 1)),
        4 => I::I64Store32(mem(offset, 2)),
        8 => I::I64Store(mem(offset, 3)),
        _ => unreachable!("scalar size"),
    }
}

pub(super) fn as_u32(n: u64, span: Span) -> Result<u32> {
    u32::try_from(n)
        .map_err(|_| CodegenError::at(span, "value layout exceeds wasm32 address space"))
}

impl Body {
    pub fn load_value(
        &mut self,
        layout: &TypeLayout,
        indirect: bool,
        offset: u64,
        span: Span,
    ) -> Result<()> {
        if indirect {
            self.op(integer_load(4, false, offset));
        } else if matches!(layout.repr, TypeRepr::Primitive(_)) {
            if layout.size == 0 {
                self.ops([I::Drop, I::I64Const(0)]);
            } else {
                let signed = matches!(
                    layout.repr,
                    TypeRepr::Primitive(Primitive::Int | Primitive::Int8 | Primitive::Int16)
                );
                self.op(integer_load(layout.size, signed, offset));
            }
        } else {
            self.ops([
                I::I32Const(as_u32(offset, span)?.cast_signed()),
                I::I32Add,
                I::I64ExtendI32U,
            ]);
        }
        Ok(())
    }

    pub fn store_value(
        &mut self,
        layout: &TypeLayout,
        indirect: bool,
        offset: u64,
        base: u32,
        value: u32,
        span: Span,
    ) -> Result<()> {
        if indirect || matches!(layout.repr, TypeRepr::Primitive(_)) {
            let size = if indirect { 4 } else { layout.size };
            if size > 0 {
                self.ops([
                    I::LocalGet(base),
                    I::LocalGet(value),
                    integer_store(size, offset),
                ]);
            }
        } else if layout.size > 0 {
            self.ops([
                I::LocalGet(base),
                I::I32Const(as_u32(offset, span)?.cast_signed()),
                I::I32Add,
                I::LocalGet(value),
                I::I32WrapI64,
                I::I32Const(as_u32(layout.size, span)?.cast_signed()),
                I::MemoryCopy {
                    src_mem: 0,
                    dst_mem: 0,
                },
            ]);
        }
        Ok(())
    }

    pub fn read_field(
        &mut self,
        genr: &mut Generator<'_>,
        base: u32,
        field: &FieldLayout,
        span: Span,
    ) -> Result<()> {
        let layout = genr.layout(&field.ty)?;
        self.ops([I::LocalGet(base), I::I32WrapI64]);
        self.load_value(&layout, field.is_pointer(), field.offset, span)
    }

    pub fn write_field(
        &mut self,
        genr: &mut Generator<'_>,
        base: u32,
        field: &FieldLayout,
        value: u32,
        span: Span,
    ) -> Result<()> {
        let layout = genr.layout(&field.ty)?;
        self.link_stored(genr, base, &layout, field.is_pointer(), value, span)?;
        self.store_value(&layout, field.is_pointer(), field.offset, base, value, span)
    }

    pub fn new_value(
        &mut self,
        genr: &Generator<'_>,
        layout: &TypeLayout,
        span: Span,
    ) -> Result<u32> {
        Ok(self.allocate(
            genr,
            as_u32(layout.size, span)?,
            as_u32(layout.align, span)?,
        ))
    }

    pub fn aggregate(&mut self, genr: &mut Generator<'_>, e: &SpecExpr) -> Result<()> {
        if matches!(&e.kind,E::List(items) if items.is_empty()) {
            // All empty sequences have the same immutable two-word descriptor.
            // No element is stored, so its polymorphic layout is immaterial.
            self.op(I::I64Const(i64::from(genr.string("")?)));
            return Ok(());
        }
        let ty = typed(e)?;
        let layout = genr.layout(ty)?;
        let ptr = match &e.kind {
            E::Record { fields, .. } => {
                let TypeRepr::Record(record) = &layout.repr else {
                    return Err(CodegenError::at(e.span, "expected a closed record layout"));
                };
                let ptr = self.new_value(genr, &layout, e.span)?;
                let tag = genr.layout_tag(ty)?;
                self.ops([I::LocalGet(ptr), I::I32Const(tag), I::Call(genr.set_layout)]);
                for (name, expr) in fields {
                    let field =
                        record
                            .fields
                            .iter()
                            .find(|f| f.label == *name)
                            .ok_or_else(|| {
                                CodegenError::at(
                                    expr.span,
                                    format!("missing field `{name}` in record layout"),
                                )
                            })?;
                    self.lower(genr, expr)?;
                    let value = self.save(ValType::I64);
                    self.write_field(genr, ptr, &field.field, value, expr.span)?;
                }
                ptr
            }
            E::Tuple(items) => {
                let TypeRepr::Tuple(tuple) = &layout.repr else {
                    return Err(CodegenError::at(e.span, "expected a tuple layout"));
                };
                let ptr = self.new_value(genr, &layout, e.span)?;
                for (field, expr) in tuple.fields.iter().zip(items) {
                    self.lower(genr, expr)?;
                    let value = self.save(ValType::I64);
                    self.write_field(genr, ptr, field, value, expr.span)?;
                }
                ptr
            }
            E::FieldOffset { record, label, .. } | E::FieldByLabel { record, label } => {
                let base = genr.layout(typed(record)?)?;
                let TypeRepr::Record(shape) = base.repr else {
                    return Err(CodegenError::at(e.span, "missing record shape"));
                };
                let field = shape
                    .fields
                    .iter()
                    .find(|f| f.label == *label)
                    .ok_or_else(|| CodegenError::at(e.span, "missing field layout"))?;
                return self.project_record_field(genr, record, &field.field, e.span);
            }
            E::RecordOverlay(left, right) => {
                self.overlay(genr, left, right, ty, &layout, e.span)?
            }
            E::UpdateByLabel { record, fields } => self.updated_record(
                genr,
                record,
                fields.iter().map(|(label, e)| (label.as_str(), e)),
                ty,
                &layout,
                e.span,
            )?,
            E::UpdateOffset { record, fields } => self.updated_record(
                genr,
                record,
                fields.iter().map(|(label, _, _, e)| (label.as_str(), e)),
                ty,
                &layout,
                e.span,
            )?,
            E::List(items) => self.list_literal(genr, items, ty, e.span)?,
            E::Construct { ctor, dicts, .. } if dicts.is_empty() => {
                return self.constructor(genr, ty, ctor, e.span);
            }
            _ => {
                return Err(CodegenError::at(
                    e.span,
                    "unsupported boxed aggregate in Wasm seed",
                ));
            }
        };
        self.ops([I::LocalGet(ptr), I::I64ExtendI32U]);
        Ok(())
    }

    fn constructor(
        &mut self,
        genr: &mut Generator<'_>,
        ty: &TypeRef,
        ctor: &flick_ir::Constructor,
        span: Span,
    ) -> Result<()> {
        let mut result = ty;
        for _ in 0..ctor.arity {
            let IrType::Fun { result: next, .. } = &**result else {
                return Err(CodegenError::at(
                    span,
                    "constructor arity disagrees with its type",
                ));
            };
            result = next;
        }
        let layout = genr.layout(result)?;
        let (params, kind) = genr.signature_kinds(ty, ctor.arity, span)?;
        let tag = genr.layout_tag(result)?;
        self.curry(genr, &params, kind, &mut |b, g, args| {
            let ptr = b.new_value(g, &layout, span)?;
            b.ops([I::LocalGet(ptr), I::I32Const(tag), I::Call(g.set_layout)]);
            b.write_variant(g, &layout, &ctor.name, args, span, ptr)?;
            Ok(false)
        })
    }

    fn list_literal(
        &mut self,
        genr: &mut Generator<'_>,
        items: &[SpecExpr],
        ty: &TypeRef,
        span: Span,
    ) -> Result<u32> {
        let item_layout = genr.layout(list_item(ty, span)?)?;
        let size = item_layout
            .size
            .checked_mul(items.len() as u64)
            .ok_or_else(|| CodegenError::at(span, "list exceeds wasm32 address space"))?;
        let data = self.allocate(genr, as_u32(size, span)?, as_u32(item_layout.align, span)?);
        for (i, item) in items.iter().enumerate() {
            self.lower(genr, item)?;
            let value = self.save(ValType::I64);
            self.link_stored(genr, data, &item_layout, false, value, item.span)?;
            self.store_value(
                &item_layout,
                false,
                (i as u64) * item_layout.size,
                data,
                value,
                item.span,
            )?;
        }
        let desc = self.allocate(genr, 8, 4);
        self.ops([I::LocalGet(desc), I::LocalGet(data), I::Call(genr.link)]);
        self.ops([
            I::LocalGet(desc),
            I::LocalGet(data),
            I::I32Store(mem(0, 2)),
            I::LocalGet(desc),
            I::I32Const(as_u32(items.len() as u64, span)?.cast_signed()),
            I::I32Store(mem(4, 2)),
        ]);
        Ok(desc)
    }

    pub fn variant(
        &mut self,
        genr: &mut Generator<'_>,
        layout: &TypeLayout,
        name: &str,
        args: &[u32],
        span: Span,
    ) -> Result<()> {
        let ptr = self.new_value(genr, layout, span)?;
        self.write_variant(genr, layout, name, args, span, ptr)
    }

    pub(super) fn write_variant(
        &mut self,
        genr: &mut Generator<'_>,
        layout: &TypeLayout,
        name: &str,
        args: &[u32],
        span: Span,
        ptr: u32,
    ) -> Result<()> {
        let TypeRepr::Data(data) = &layout.repr else {
            return Err(CodegenError::at(span, "missing variant layout"));
        };
        let variant = data
            .variants
            .iter()
            .find(|v| v.name == name)
            .ok_or_else(|| CodegenError::at(span, format!("constructor {name} has no layout")))?;
        if args.len() != variant.fields.len() {
            return Err(CodegenError::at(
                span,
                "constructor field count disagrees with layout",
            ));
        }
        if let Some(tag) = variant.tag {
            match &data.discriminant {
                Discriminant::Tag { width, offset } | Discriminant::Niche { width, offset, .. } => {
                    self.ops([
                        I::LocalGet(ptr),
                        I::I64Const(tag.cast_signed()),
                        integer_store(*width, *offset),
                    ]);
                }
                Discriminant::None => {}
            }
        }
        for (&value, field) in args.iter().zip(&variant.fields) {
            self.write_field(genr, ptr, field, value, span)?;
        }
        self.ops([I::LocalGet(ptr), I::I64ExtendI32U]);
        Ok(())
    }

    pub fn tag_matches(&mut self, base: u32, data: &DataLayout, tag: Option<u64>) {
        let (offset, width) = match &data.discriminant {
            Discriminant::None => {
                self.op(I::I32Const(1));
                return;
            }
            Discriminant::Tag { offset, width } | Discriminant::Niche { offset, width, .. } => {
                (*offset, *width)
            }
        };
        self.ops([
            I::LocalGet(base),
            I::I32WrapI64,
            integer_load(width, false, offset),
        ]);
        if let Some(tag) = tag {
            self.ops([I::I64Const(tag.cast_signed()), I::I64Eq]);
        } else if let Discriminant::Niche {
            niche_start,
            niche_end,
            ..
        } = data.discriminant
        {
            self.ops([
                I::I64Const(niche_start.cast_signed()),
                I::I64Sub,
                I::I64Const((niche_end - niche_start).cast_signed()),
                I::I64GtU,
            ]);
        } else {
            self.op(I::Unreachable);
        }
    }
}
