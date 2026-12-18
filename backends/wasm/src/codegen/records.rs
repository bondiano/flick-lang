//! Record projections and ownership-preserving reconstruction of reusable cells.
use std::collections::BTreeMap;

use flick_backend_support::layout::{FieldLayout, TypeLayout, TypeRepr};
use flick_backend_support::specialize::{SpecExpr, SpecExprKind as E};
use flick_ir::{Span, TypeRef};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::aggregate::{as_u32, typed, uncoerced};
use super::body::Body;
use super::module::Generator;
use super::{CodegenError, Result};

impl Body {
    pub(super) fn project_record_field(
        &mut self,
        genr: &mut Generator<'_>,
        record: &SpecExpr,
        field: &FieldLayout,
        span: Span,
    ) -> Result<()> {
        // A scalar projection borrows its base until the load (including bounded
        // read-only loans on potentially shared parents, `#1678`). A last read
        // releases the owning slot after the scalar is on the operand stack.
        if let E::Local(name) | E::Var(name) = &record.kind
            && !field.is_pointer()
            && genr.kind(&field.ty)? == super::ownership::Kind::Immediate
        {
            let local = self.binding(name, record.span)?;
            self.read_field(genr, local, field, span)?;
            if self.ownership.plan.takes(record) {
                self.drop_slot(genr, local);
            }
            return Ok(());
        }
        if let E::Local(name) | E::Var(name) = &record.kind
            && self.ownership.plan.is_read_loan_param(name)
            && !self.ownership.plan.takes(record)
        {
            // `Body::expr` calls `own_borrowed` once on the returned borrowed
            // field value; the parent stays live without a redundant retain/release.
            let local = self.binding(name, record.span)?;
            self.read_field(genr, local, field, span)?;
            return Ok(());
        }
        self.lower(genr, record)?;
        let saved = self.save(ValType::I64);
        self.read_field(genr, saved, field, span)
    }

    pub(super) fn overlay(
        &mut self,
        genr: &mut Generator<'_>,
        left: &SpecExpr,
        right: &SpecExpr,
        ty: &TypeRef,
        result: &TypeLayout,
        span: Span,
    ) -> Result<u32> {
        // A same-shape spread with literal replacements needs only the field
        // values. Evaluate them in order before changing the old record.
        if let E::Record { fields, .. } = &uncoerced(right).kind
            && typed(left)? == ty
        {
            return self.updated_record(
                genr,
                left,
                fields.iter().map(|(name, e)| (name.as_str(), e)),
                ty,
                result,
                span,
            );
        }
        let TypeRepr::Record(result_fields) = &result.repr else {
            return Err(CodegenError::at(
                span,
                "record spread requires a concrete result layout",
            ));
        };
        self.expr(genr, left, false)?;
        let first = self.save(ValType::I64);
        self.own(first, super::ownership::Kind::Pointer);
        self.lower(genr, right)?;
        let second = self.save(ValType::I64);
        let TypeRepr::Record(a) = genr.layout(typed(left)?)?.repr else {
            return Err(CodegenError::at(
                left.span,
                "record spread requires a concrete left operand",
            ));
        };
        let TypeRepr::Record(b) = genr.layout(typed(right)?)?.repr else {
            return Err(CodegenError::at(
                right.span,
                "record spread requires a concrete right operand",
            ));
        };
        let tag = genr.layout_tag(ty)?;
        let reuse = typed(left)? == ty && self.ownership.plan.can_reuse(left);
        let (ptr, old_edges) =
            self.rebuild_cell(genr, reuse.then_some(first), result, tag, span)?;

        for dest in &result_fields.fields {
            let (src, field) = b
                .fields
                .iter()
                .find(|f| f.label == dest.label)
                .map(|f| (second, f))
                .or_else(|| {
                    a.fields
                        .iter()
                        .find(|f| f.label == dest.label)
                        .map(|f| (first, f))
                })
                .ok_or_else(|| CodegenError::at(span, "record spread has no source field"))?;
            self.read_field(genr, src, &field.field, span)?;
            let value = self.save(ValType::I64);
            self.write_field(genr, ptr, &dest.field, value, span)?;
        }
        self.finish_record(genr, first, ptr, old_edges);
        Ok(ptr)
    }

    pub(super) fn updated_record<'a>(
        &mut self,
        genr: &mut Generator<'_>,
        record: &SpecExpr,
        fields: impl Iterator<Item = (&'a str, &'a SpecExpr)>,
        ty: &TypeRef,
        layout: &TypeLayout,
        span: Span,
    ) -> Result<u32> {
        let TypeRepr::Record(shape) = &layout.repr else {
            return Err(CodegenError::at(span, "missing record shape"));
        };
        let original = self.temp(ValType::I64);
        let after_fields = self.ownership.plan.read_after_fields(record);
        if !after_fields {
            self.expr(genr, record, false)?;
            self.op(I::LocalSet(original));
            self.own(original, super::ownership::Kind::Pointer);
        }
        let mut replacements = BTreeMap::new();
        for (label, expr) in fields {
            self.lower(genr, expr)?;
            replacements.insert(label, self.save(ValType::I64));
        }
        if after_fields {
            self.expr(genr, record, false)?;
            self.op(I::LocalSet(original));
        }
        let reuse = self.ownership.plan.can_reuse(record) && typed(record)? == ty;
        let tag = genr.layout_tag(ty)?;
        let (ptr, old_edges) =
            self.rebuild_cell(genr, reuse.then_some(original), layout, tag, span)?;
        for dest in &shape.fields {
            let field = &dest.field;
            let value = if let Some(&v) = replacements.get(dest.label.as_str()) {
                v
            } else {
                self.read_field(genr, original, field, span)?;
                self.save(ValType::I64)
            };
            self.write_field(genr, ptr, field, value, span)?;
        }
        self.finish_record(genr, original, ptr, old_edges);
        Ok(ptr)
    }

    fn finish_record(
        &mut self,
        genr: &Generator<'_>,
        source: u32,
        dest: u32,
        old_edges: Option<u32>,
    ) {
        if let Some(chain) = old_edges {
            self.ops([I::LocalGet(chain), I::Call(genr.drop_edges)]);
            // A successful rewrite moves the source's reference into the result.
            self.ops([
                I::LocalGet(dest),
                I::LocalGet(source),
                I::I32WrapI64,
                I::I32Ne,
                I::If(BlockType::Empty),
            ]);
        }
        self.ops([I::LocalGet(source), I::I32WrapI64, I::Call(genr.release)]);
        if old_edges.is_some() {
            self.op(I::End);
        }
        // While evaluating replacements, failure must release the source.
        // On success the reference has already moved or been released.
        if self.owns(source) {
            self.ops([I::I64Const(0), I::LocalSet(source)]);
        }
    }

    /// Keep the source alive through field copying. A successful rewrite
    /// borrows its payload, whereas the fresh branch creates an owned cell.
    pub(super) fn rebuild_cell(
        &mut self,
        genr: &Generator<'_>,
        source: Option<u32>,
        layout: &TypeLayout,
        tag: i32,
        span: Span,
    ) -> Result<(u32, Option<u32>)> {
        let mut detached = None;
        if let Some(source) = source {
            let chain = self.temp(ValType::I32);
            self.ops([
                I::LocalGet(source),
                I::I32WrapI64,
                I::I32Const(tag),
                I::Call(genr.try_reuse),
                I::LocalTee(chain),
                I::I32Const(-1),
                I::I32Ne,
                I::If(BlockType::Result(ValType::I32)),
                I::LocalGet(source),
                I::I32WrapI64,
                I::Else,
                I::I32Const(0),
                I::LocalSet(chain),
            ]);
            detached = Some(chain);
        }
        self.ops([
            I::I32Const(as_u32(layout.size, span)?.max(1).cast_signed()),
            I::I32Const(as_u32(layout.align, span)?.cast_signed()),
            I::Call(genr.alloc),
        ]);
        let fresh = self.save(ValType::I32);
        self.ops([
            I::LocalGet(fresh),
            I::I32Const(tag),
            I::Call(genr.set_layout),
            I::LocalGet(fresh),
        ]);
        if source.is_some() {
            self.op(I::End);
        }
        Ok((self.save(ValType::I32), detached))
    }
}
