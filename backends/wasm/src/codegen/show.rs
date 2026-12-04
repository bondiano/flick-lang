use flick_backend_support::layout::{Primitive, TypeRepr};
use flick_ir::{Span, TypeRef};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::body::{Body, mem};
use super::module::Generator;
use super::{CodegenError, Result};

impl Body {
    pub fn show(
        &mut self,
        g: &mut Generator<'_>,
        value: u32,
        ty: &TypeRef,
        span: Span,
    ) -> Result<()> {
        match g.layout(ty)?.repr {
            TypeRepr::Primitive(Primitive::Bool) => {
                self.ops([
                    I::I64Const(i64::from(g.string("true")?)),
                    I::I64Const(i64::from(g.string("false")?)),
                    I::LocalGet(value),
                    I::I32WrapI64,
                    I::Select,
                ]);
            }
            TypeRepr::Primitive(
                Primitive::Int | Primitive::Int8 | Primitive::Int16 | Primitive::Int64,
            ) => self.decimal(g, value, true),
            TypeRepr::Primitive(
                Primitive::UInt8 | Primitive::UInt16 | Primitive::UInt32 | Primitive::UInt64,
            ) => self.decimal(g, value, false),
            _ => {
                return Err(CodegenError::at(
                    span,
                    "Wasm seed supports primitive show for integers and booleans",
                ));
            }
        }
        Ok(())
    }

    fn decimal(&mut self, g: &Generator<'_>, value: u32, signed: bool) {
        // The longest spelling is 20 UTF-16 units (u64::MAX or i64::MIN).
        let buffer = self.allocate(g, 40, 2);
        self.ops([I::LocalGet(buffer), I::I32Const(40), I::I32Add]);
        let cursor = self.save(ValType::I32);
        let neg = self.temp(ValType::I32);
        if signed {
            self.ops([
                I::LocalGet(value),
                I::I64Const(0),
                I::I64LtS,
                I::LocalSet(neg),
                I::I64Const(0),
                I::LocalGet(value),
                I::I64Sub,
                I::LocalGet(value),
                I::LocalGet(neg),
                I::Select,
            ]);
        } else {
            self.op(I::LocalGet(value));
        }
        let digits = self.save(ValType::I64);
        self.ops([
            I::Loop(BlockType::Empty),
            I::LocalGet(cursor),
            I::I32Const(2),
            I::I32Sub,
            I::LocalTee(cursor),
            I::LocalGet(digits),
            I::I64Const(10),
            I::I64RemU,
            I::I32WrapI64,
            I::I32Const(48),
            I::I32Add,
            I::I32Store16(mem(0, 1)),
            I::LocalGet(digits),
            I::I64Const(10),
            I::I64DivU,
            I::LocalTee(digits),
            I::I64Eqz,
            I::I32Eqz,
            I::BrIf(0),
            I::End,
        ]);
        if signed {
            self.ops([
                I::LocalGet(neg),
                I::If(BlockType::Empty),
                I::LocalGet(cursor),
                I::I32Const(2),
                I::I32Sub,
                I::LocalTee(cursor),
                I::I32Const(45),
                I::I32Store16(mem(0, 1)),
                I::End,
            ]);
        }
        self.ops([
            I::LocalGet(buffer),
            I::I32Const(40),
            I::I32Add,
            I::LocalGet(cursor),
            I::I32Sub,
            I::I32Const(1),
            I::I32ShrU,
            I::I64ExtendI32U,
        ]);
        let len = self.save(ValType::I64);
        self.descriptor(g, cursor, len);
    }
}
