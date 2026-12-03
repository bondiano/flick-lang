//! One comparison function per concrete type, including recursive types.
use flick_backend_support::layout::{FieldLayout, Primitive, TypeRepr};
use flick_ir::{BinOp, Span, TypeRef};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::aggregate::{as_u32, list_item};
use super::body::{Body, mem};
use super::module::Generator;
use super::{CodegenError, Result};

impl Generator<'_> {
    pub fn equality_function(&mut self, ty: &TypeRef, span: Span) -> Result<u32> {
        if let Some(&known) = self.equality.get(ty) {
            return Ok(known);
        }
        let index = self.reserve(vec![ValType::I64; 2], Some(ValType::I32));
        self.equality.insert(ty.clone(), index);
        let mut b = Body::new(2);
        match self.layout(ty)?.repr {
            TypeRepr::Primitive(Primitive::Float | Primitive::Float32) => {
                let wide = self.native(ty)? == ValType::F64;
                b.float_cmp(BinOp::Eq, 0, 1, wide, span)?;
            }
            TypeRepr::Primitive(Primitive::String) => {
                b.compare_units(0, 1);
                b.op(I::I64Eqz);
            }
            TypeRepr::Primitive(Primitive::Bytes) => b.sequence_equal(self, None, span)?,
            TypeRepr::Primitive(Primitive::Pointer) if self.list_type(ty) => {
                b.sequence_equal(self, Some(list_item(ty, span)?), span)?;
            }
            TypeRepr::Primitive(
                Primitive::Pointer | Primitive::Closure | Primitive::Never | Primitive::BigInt,
            ) => {
                return Err(CodegenError::at(
                    span,
                    "no structural equality for this Wasm seed type",
                ));
            }
            TypeRepr::Primitive(_) => b.ops([I::LocalGet(0), I::LocalGet(1), I::I64Eq]),
            TypeRepr::Record(r) => {
                b.equal_fields(self, r.fields.iter().map(|f| &f.field), span)?;
                b.op(I::I32Const(1));
            }
            TypeRepr::Tuple(t) => {
                b.equal_fields(self, &t.fields, span)?;
                b.op(I::I32Const(1));
            }
            TypeRepr::Data(d) => {
                for variant in &d.variants {
                    b.tag_matches(0, &d, variant.tag);
                    b.op(I::If(BlockType::Empty));
                    b.tag_matches(1, &d, variant.tag);
                    b.reject_mismatch();
                    b.equal_fields(self, &variant.fields, span)?;
                    b.ops([I::I32Const(1), I::Return, I::End]);
                }
                b.op(I::Unreachable);
            }
        }
        self.set(index, b);
        Ok(index)
    }
}

impl Body {
    fn reject_mismatch(&mut self) {
        self.ops([
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::I32Const(0),
            I::Return,
            I::End,
        ]);
    }

    fn equal_fields<'a>(
        &mut self,
        g: &mut Generator<'_>,
        fields: impl IntoIterator<Item = &'a FieldLayout>,
        span: Span,
    ) -> Result<()> {
        for field in fields {
            let compare = g.equality_function(&field.ty, span)?;
            for base in [0, 1] {
                self.read_field(g, base, field, span)?;
            }
            self.op(I::Call(compare));
            self.reject_mismatch();
        }
        Ok(())
    }

    fn sequence_equal(
        &mut self,
        g: &mut Generator<'_>,
        element: Option<&TypeRef>,
        span: Span,
    ) -> Result<()> {
        self.length(0);
        let len = self.save(ValType::I64);
        self.op(I::LocalGet(len));
        self.length(1);
        self.op(I::I64Eq);
        self.reject_mismatch();
        let info = element
            .map(|ty| Ok::<_, CodegenError>((g.layout(ty)?, g.equality_function(ty, span)?)))
            .transpose()?;
        self.for_index(len, |b, i| {
            if let Some((layout, compare)) = &info {
                for base in [0, 1] {
                    b.index(base, i, as_u32(layout.size, span)?);
                    b.load_value(layout, false, 0, span)?;
                }
                b.op(I::Call(*compare));
            } else {
                for base in [0, 1] {
                    b.index(base, i, 1);
                    b.op(I::I32Load8U(mem(0, 0)));
                }
                b.op(I::I32Eq);
            }
            b.reject_mismatch();
            Ok(())
        })?;
        self.op(I::I32Const(1));
        Ok(())
    }
}
