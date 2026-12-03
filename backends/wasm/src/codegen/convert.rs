//! Numeric conversions retain integer width and the IEEE sign bit.
use flick_backend_support::layout::{Primitive, TypeRepr};
use flick_ir::{Span, TypeRef};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::body::Body;
use super::module::Generator;
use super::{CodegenError, Result};

fn integer(p: Primitive) -> Option<(u32, bool)> {
    Some(match p {
        Primitive::Int8 => (8, true),
        Primitive::Int16 => (16, true),
        Primitive::Int => (32, true),
        Primitive::Int64 => (64, true),
        Primitive::UInt8 => (8, false),
        Primitive::UInt16 => (16, false),
        Primitive::UInt32 => (32, false),
        Primitive::UInt64 => (64, false),
        _ => return None,
    })
}

impl Body {
    pub fn convert(
        &mut self,
        g: &mut Generator<'_>,
        value: u32,
        ty: &TypeRef,
        to: Primitive,
        span: Span,
    ) -> Result<()> {
        let TypeRepr::Primitive(from) = g.layout(ty)?.repr else {
            return Err(CodegenError::at(
                span,
                "numeric conversion requires a scalar",
            ));
        };
        self.op(I::LocalGet(value));
        if let Some((bits, signed)) = integer(to) {
            if matches!(from, Primitive::Float | Primitive::Float32) {
                if from == Primitive::Float32 {
                    self.native(ValType::F32);
                    self.ops([I::F64PromoteF32, I::I64ReinterpretF64]);
                }
                self.truncated(bits);
            } else if integer(from).is_none() {
                return Err(CodegenError::at(
                    span,
                    "numeric conversion requires a fixed-width number",
                ));
            }
            self.narrow(bits, signed);
            return Ok(());
        }
        let wide = to == Primitive::Float;
        if let Some((_, signed)) = integer(from) {
            self.op(match (wide, signed) {
                (true, true) => I::F64ConvertI64S,
                (true, false) => I::F64ConvertI64U,
                (false, true) => I::F32ConvertI64S,
                (false, false) => I::F32ConvertI64U,
            });
        } else if matches!(from, Primitive::Float | Primitive::Float32) {
            self.native(if from == Primitive::Float {
                ValType::F64
            } else {
                ValType::F32
            });
            if from == Primitive::Float && !wide {
                self.op(I::F32DemoteF64);
            } else if from == Primitive::Float32 && wide {
                self.op(I::F64PromoteF32);
            }
        } else {
            return Err(CodegenError::at(
                span,
                "Wasm seed float conversion requires a fixed-width number",
            ));
        }
        self.carrier(if wide { ValType::F64 } else { ValType::F32 }, false);
        Ok(())
    }

    /// Truncation then reduction modulo the target word size. Native Wasm
    /// integer conversion traps on out-of-range floats, including finite ones.
    fn truncated(&mut self, bits: u32) {
        let number = self.save(ValType::I64);
        self.ops([
            I::LocalGet(number),
            I::I64Const(52),
            I::I64ShrU,
            I::I64Const(2047),
            I::I64And,
        ]);
        let exponent = self.save(ValType::I64);
        if bits == 64 {
            self.ops([I::LocalGet(exponent), I::I64Const(2047), I::I64Eq]);
            self.trap_if();
        }
        self.ops([I::LocalGet(exponent), I::I64Const(1023), I::I64Sub]);
        let power = self.save(ValType::I64);
        self.ops([
            I::LocalGet(power),
            I::I64Const(i64::from(bits) + 52),
            I::I64GeU,
            I::If(BlockType::Result(ValType::I64)),
            I::I64Const(0),
            I::Else,
            I::LocalGet(number),
            I::I64Const((1_i64 << 52) - 1),
            I::I64And,
            I::I64Const(1_i64 << 52),
            I::I64Or,
        ]);
        let mantissa = self.save(ValType::I64);
        self.ops([
            I::LocalGet(power),
            I::I64Const(52),
            I::I64GeU,
            I::If(BlockType::Result(ValType::I64)),
            I::LocalGet(mantissa),
            I::LocalGet(power),
            I::I64Const(52),
            I::I64Sub,
            I::I64Shl,
            I::Else,
            I::LocalGet(mantissa),
            I::I64Const(52),
            I::LocalGet(power),
            I::I64Sub,
            I::I64ShrU,
            I::End,
        ]);
        let magnitude = self.save(ValType::I64);
        self.ops([
            I::I64Const(0),
            I::LocalGet(magnitude),
            I::I64Sub,
            I::LocalGet(magnitude),
            I::LocalGet(number),
            I::I64Const(0),
            I::I64LtS,
            I::Select,
            I::End,
        ]);
    }
}
