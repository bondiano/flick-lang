use flick_backend_support::layout::TypeRepr;
use flick_backend_support::specialize::{SpecArm, SpecExpr, SpecPat};
use flick_ir::{Lit, Span, TypeRef};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::aggregate::{as_u32, list_item};
use super::body::{Body, mem};
use super::byte_match::ByteRead;
use super::module::Generator;
use super::{CodegenError, Result};

/// What the arms of a match look at.
enum Matched {
    Value(u32),
    Byte(ByteRead),
}

impl Body {
    pub fn match_expr(
        &mut self,
        genr: &mut Generator<'_>,
        value: &SpecExpr,
        arms: &[SpecArm],
        span: Span,
        tail: bool,
    ) -> Result<()> {
        let matched = if let Some(read) = self.byte_read(genr, value, arms)? {
            Matched::Byte(read)
        } else {
            self.lower(genr, value)?;
            let base = self.save(ValType::I64);
            self.ownership.plan.enter_match(value, base);
            Matched::Value(base)
        };
        self.op(I::Block(BlockType::Result(ValType::I64)));
        for arm in arms {
            let outer = self.names.clone();
            self.shadow_pattern(&arm.pat);
            match &matched {
                Matched::Value(base) => {
                    self.pattern(genr, &arm.pat, *base, value.ty.as_ref(), span)?;
                }
                Matched::Byte(read) => self.byte_pattern(genr, &arm.pat, read, span)?,
            }
            self.op(I::If(BlockType::Empty));
            if let Some(guard) = &arm.guard {
                self.lower(genr, guard)?;
                self.ops([I::I32WrapI64, I::If(BlockType::Empty)]);
                self.expr(genr, &arm.body, tail)?;
                self.ops([I::Br(2), I::End]);
            } else {
                self.expr(genr, &arm.body, tail)?;
                self.op(I::Br(1));
            }
            self.op(I::End);
            self.names = outer;
        }
        self.ownership.plan.leave_match(value);
        self.ops([I::Unreachable, I::End]);
        Ok(())
    }

    pub fn bind(
        &mut self,
        genr: &mut Generator<'_>,
        pat: &SpecPat,
        value: u32,
        ty: Option<&TypeRef>,
        span: Span,
    ) -> Result<()> {
        self.shadow_pattern(pat);
        self.pattern(genr, pat, value, ty, span)?;
        self.op(I::I32Eqz);
        self.trap_if();
        Ok(())
    }

    pub(super) fn shadow_pattern(&mut self, pat: &SpecPat) {
        let mut names = Vec::new();
        binders(pat, &mut names);
        for name in names {
            self.names.remove(name);
        }
    }

    fn bind_pat_local(
        &mut self,
        genr: &mut Generator<'_>,
        name: &str,
        value: u32,
        ty: Option<&TypeRef>,
    ) -> Result<()> {
        let kind = match ty {
            Some(ty) => genr.kind(ty)?,
            None => self.local_kind(value),
        };
        let local = *self.names.entry(name.to_owned()).or_insert_with(|| value);
        self.ownership.kinds.insert(local, kind);
        if local != value {
            self.ops([I::LocalGet(value), I::LocalSet(local)]);
        }
        Ok(())
    }

    pub(super) fn pattern(
        &mut self,
        genr: &mut Generator<'_>,
        pat: &SpecPat,
        value: u32,
        ty: Option<&TypeRef>,
        span: Span,
    ) -> Result<()> {
        let required =
            || ty.ok_or_else(|| CodegenError::at(span, "missing type of aggregate pattern"));
        match pat {
            SpecPat::Wild => self.op(I::I32Const(1)),
            SpecPat::Bind(name) => {
                self.bind_pat_local(genr, name, value, ty)?;
                self.op(I::I32Const(1));
            }
            SpecPat::Lit(literal) => self.literal_pattern(genr, literal, value, span)?,
            SpecPat::Or(alternatives) => {
                self.op(I::Block(BlockType::Result(ValType::I32)));
                // All alternatives assign the same binders. Dedicated slots
                // avoid aliasing two independent bindings or the scrutinee.
                let mut names = vec![];
                if let Some(first) = alternatives.first() {
                    binders(first, &mut names);
                }
                for name in names {
                    let slot = self.temp(ValType::I64);
                    self.names.insert(name.into(), slot);
                }
                for p in alternatives {
                    self.op(I::I32Const(1));
                    self.pattern(genr, p, value, ty, span)?;
                    self.ops([I::BrIf(0), I::Drop]);
                }
                self.ops([I::I32Const(0), I::End]);
            }
            SpecPat::As(inner, name) => {
                self.pattern(genr, inner, value, ty, span)?;
                self.bind_pat_local(genr, name, value, ty)?;
            }
            SpecPat::Tuple(items) => {
                let TypeRepr::Tuple(layout) = genr.layout(required()?)?.repr else {
                    return Err(CodegenError::at(
                        span,
                        "tuple pattern has incompatible layout",
                    ));
                };
                self.start_pattern();
                for (p, field) in items.iter().zip(&layout.fields) {
                    self.read_field(genr, value, field, span)?;
                    let saved = self.save(ValType::I64);
                    self.subpattern(genr, p, saved, Some(&field.ty), span)?;
                }
                self.end_pattern();
            }
            SpecPat::Record {
                fields,
                boxed: false,
            } => {
                let TypeRepr::Record(layout) = genr.layout(required()?)?.repr else {
                    return Err(CodegenError::at(
                        span,
                        "record pattern has incompatible layout",
                    ));
                };
                self.start_pattern();
                for (name, _, p) in fields {
                    let field = &layout
                        .fields
                        .iter()
                        .find(|f| f.label == *name)
                        .ok_or_else(|| CodegenError::at(span, "record pattern field is missing"))?
                        .field;
                    self.read_field(genr, value, field, span)?;
                    let saved = self.save(ValType::I64);
                    self.subpattern(genr, p, saved, Some(&field.ty), span)?;
                }
                self.end_pattern();
            }
            SpecPat::Con { ctor, args, .. } => {
                self.variant_pattern(genr, &ctor.name, args, value, required()?, span)?;
            }
            SpecPat::List(items, rest) if items.is_empty() => {
                if let Some(rest) = rest {
                    self.pattern(genr, rest, value, ty, span)?;
                } else {
                    self.length(value);
                    self.op(I::I64Eqz);
                }
            }
            SpecPat::List(items, rest) => {
                self.list_pattern(genr, items, rest.as_deref(), value, required()?, span)?;
            }
            SpecPat::Record { boxed: true, .. } => {
                return Err(CodegenError::at(
                    span,
                    "Wasm seed needs concrete record pattern layout",
                ));
            }
        }
        Ok(())
    }

    fn literal_pattern(
        &mut self,
        genr: &mut Generator<'_>,
        literal: &Lit,
        value: u32,
        span: Span,
    ) -> Result<()> {
        self.literal(genr, literal, span)?;
        let expected = self.save(ValType::I64);
        if matches!(literal, Lit::String(_)) {
            self.compare_units(value, expected);
            self.op(I::I64Eqz);
        } else if matches!(literal, Lit::Float(_) | Lit::Float32(_)) {
            self.float_cmp(
                flick_ir::BinOp::Eq,
                value,
                expected,
                matches!(literal, Lit::Float(_)),
                span,
            )?;
        } else {
            self.ops([I::LocalGet(value), I::LocalGet(expected), I::I64Eq]);
        }
        Ok(())
    }
    fn variant_pattern(
        &mut self,
        genr: &mut Generator<'_>,
        name: &str,
        args: &[SpecPat],
        value: u32,
        ty: &TypeRef,
        span: Span,
    ) -> Result<()> {
        let TypeRepr::Data(layout) = genr.layout(ty)?.repr else {
            return Err(CodegenError::at(
                span,
                "constructor pattern has incompatible layout",
            ));
        };
        let variant = layout
            .variants
            .iter()
            .find(|v| v.name == name)
            .ok_or_else(|| CodegenError::at(span, "constructor pattern has unknown variant"))?;
        self.start_pattern();
        self.op(I::I32Const(0));
        self.tag_matches(value, &layout, variant.tag);
        self.require_match();
        for (p, field) in args.iter().zip(&variant.fields) {
            self.read_field(genr, value, field, span)?;
            let saved = self.save(ValType::I64);
            self.subpattern(genr, p, saved, Some(&field.ty), span)?;
        }
        self.end_pattern();
        Ok(())
    }

    fn list_pattern(
        &mut self,
        genr: &mut Generator<'_>,
        items: &[SpecPat],
        rest: Option<&SpecPat>,
        value: u32,
        list_ty: &TypeRef,
        span: Span,
    ) -> Result<()> {
        let item_ty = list_item(list_ty, span)?;
        let layout = genr.layout(item_ty)?;
        self.start_pattern();
        self.ops([
            I::I32Const(0),
            I::LocalGet(value),
            I::I32WrapI64,
            I::I32Load(mem(4, 2)),
            I::I32Const(as_u32(items.len() as u64, span)?.cast_signed()),
        ]);
        self.op(if rest.is_some() { I::I32GeU } else { I::I32Eq });
        self.require_match();
        let mut offset = 0;
        for p in items {
            self.ops([I::LocalGet(value), I::I32WrapI64, I::I32Load(mem(0, 2))]);
            self.load_value(&layout, false, offset, span)?;
            let saved = self.save(ValType::I64);
            self.subpattern(genr, p, saved, Some(item_ty), span)?;
            offset += layout.size;
        }
        if let Some(rest) = rest {
            let desc = self.allocate(genr, 8, 4);
            self.ops([
                I::LocalGet(desc),
                I::LocalGet(value),
                I::I32WrapI64,
                I::I32Load(mem(0, 2)),
                I::Call(genr.link),
            ]);
            self.ops([
                I::LocalGet(desc),
                I::LocalGet(value),
                I::I32WrapI64,
                I::I32Load(mem(0, 2)),
                I::I32Const(as_u32(offset, span)?.cast_signed()),
                I::I32Add,
                I::I32Store(mem(0, 2)),
            ]);
            self.ops([
                I::LocalGet(desc),
                I::LocalGet(value),
                I::I32WrapI64,
                I::I32Load(mem(4, 2)),
                I::I32Const(as_u32(items.len() as u64, span)?.cast_signed()),
                I::I32Sub,
                I::I32Store(mem(4, 2)),
                I::LocalGet(desc),
                I::I64ExtendI32U,
            ]);
            let saved = self.save(ValType::I64);
            self.subpattern(genr, rest, saved, Some(list_ty), span)?;
        }
        self.end_pattern();
        Ok(())
    }

    pub(super) fn start_pattern(&mut self) {
        self.op(I::Block(BlockType::Result(ValType::I32)));
    }
    pub(super) fn end_pattern(&mut self) {
        self.ops([I::I32Const(1), I::End]);
    }
    pub(super) fn require_match(&mut self) {
        self.ops([I::I32Eqz, I::BrIf(0), I::Drop]);
    }
    pub(super) fn subpattern(
        &mut self,
        genr: &mut Generator<'_>,
        pat: &SpecPat,
        value: u32,
        ty: Option<&TypeRef>,
        span: Span,
    ) -> Result<()> {
        self.op(I::I32Const(0));
        self.pattern(genr, pat, value, ty, span)?;
        self.require_match();
        Ok(())
    }
}

pub(super) fn binders<'a>(pat: &'a SpecPat, names: &mut Vec<&'a str>) {
    match pat {
        SpecPat::Bind(name) => names.push(name),
        SpecPat::Tuple(items) | SpecPat::Con { args: items, .. } => {
            for p in items {
                binders(p, names);
            }
        }
        SpecPat::Record { fields, .. } => {
            for (_, _, p) in fields {
                binders(p, names);
            }
        }
        SpecPat::List(items, rest) => {
            for p in items.iter().chain(rest.as_deref()) {
                binders(p, names);
            }
        }
        SpecPat::Or(items) => {
            if let Some(p) = items.first() {
                binders(p, names);
            }
        }
        SpecPat::As(inner, name) => {
            binders(inner, names);
            names.push(name);
        }
        SpecPat::Wild | SpecPat::Lit(_) => {}
    }
}
