use flick_backend_support::layout::{Primitive, TypeLayout, TypeRepr};
use flick_backend_support::specialize::{SpecExpr, SpecExprKind as E};
use flick_ir::{Arith, BinOp, Num, NumKind, Span};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::aggregate::{as_u32, list_item, typed};
use super::body::{Body, mem};
use super::module::Generator;
use super::{CodegenError, Result};

impl Body {
    pub fn binary(
        &mut self,
        genr: &mut Generator<'_>,
        op: BinOp,
        left: &SpecExpr,
        right: &SpecExpr,
        span: Span,
    ) -> Result<()> {
        if self.compare_tags(genr, op, left, right)? {
            return Ok(());
        }
        self.lower(genr, left)?;
        if matches!(op, BinOp::And | BinOp::Or) {
            self.ops([I::I32WrapI64, I::If(BlockType::Result(ValType::I64))]);
            if op == BinOp::And {
                self.lower(genr, right)?;
            } else {
                self.op(I::I64Const(1));
            }
            self.op(I::Else);
            if op == BinOp::Or {
                self.lower(genr, right)?;
            } else {
                self.op(I::I64Const(0));
            }
            self.op(I::End);
            return Ok(());
        }
        let a = self.save(ValType::I64);
        self.lower(genr, right)?;
        let b = self.save(ValType::I64);
        match op {
            BinOp::Arith(arith, num) => self.arith(arith, num, a, b, span)?,
            BinOp::Concat => self.concat(genr, a, b, None, span)?,
            BinOp::ListConcat => {
                let layout = genr.layout(list_item(typed(left)?, span)?)?;
                self.concat(genr, a, b, Some(&layout), span)?;
            }
            _ => {
                let ty = typed(left).or_else(|_| typed(right))?;
                let layout = genr.layout(ty)?;
                match layout.repr {
                    TypeRepr::Primitive(Primitive::Float | Primitive::Float32) => {
                        let wide = layout.repr == TypeRepr::Primitive(Primitive::Float);
                        self.float_cmp(op, a, b, wide, span)?;
                    }
                    TypeRepr::Primitive(Primitive::String) => {
                        self.compare_units(a, b);
                        let order = self.save(ValType::I64);
                        self.ops([
                            I::LocalGet(order),
                            I::I64Const(0),
                            integer_cmp(op, true, span)?,
                        ]);
                    }
                    TypeRepr::Primitive(p)
                        if matches!(
                            p,
                            Primitive::Int
                                | Primitive::Int8
                                | Primitive::Int16
                                | Primitive::Int64
                                | Primitive::UInt8
                                | Primitive::UInt16
                                | Primitive::UInt32
                                | Primitive::UInt64
                                | Primitive::Bool
                                | Primitive::Unit
                        ) =>
                    {
                        let signed = matches!(
                            p,
                            Primitive::Int | Primitive::Int8 | Primitive::Int16 | Primitive::Int64
                        );
                        self.ops([
                            I::LocalGet(a),
                            I::LocalGet(b),
                            integer_cmp(op, signed, span)?,
                        ]);
                    }
                    _ if matches!(op, BinOp::Eq | BinOp::NotEq | BinOp::Same | BinOp::NotSame) => {
                        let compare = genr.equality_function(ty, span)?;
                        self.ops([I::LocalGet(a), I::LocalGet(b), I::Call(compare)]);
                        if matches!(op, BinOp::NotEq | BinOp::NotSame) {
                            self.op(I::I32Eqz);
                        }
                    }
                    _ => {
                        return Err(CodegenError::at(
                            span,
                            "unsupported structural comparison in Wasm seed",
                        ));
                    }
                }
                self.op(I::I64ExtendI32U);
            }
        }
        Ok(())
    }

    /// The shared IR represents identity equality on nullary variants as
    /// equality of two untyped synthetic tag projections.
    fn compare_tags(
        &mut self,
        generator: &mut Generator<'_>,
        op: BinOp,
        left: &SpecExpr,
        right: &SpecExpr,
    ) -> Result<bool> {
        if !matches!(op, BinOp::Same | BinOp::NotSame) || left.ty.is_some() || right.ty.is_some() {
            return Ok(false);
        }
        let (
            E::FieldByLabel {
                record: first_record,
                label: first_label,
            },
            E::FieldByLabel {
                record: second_record,
                label: second_label,
            },
        ) = (&left.kind, &right.kind)
        else {
            return Ok(false);
        };
        if first_label != "_tag"
            || second_label != first_label
            || typed(first_record)? != typed(second_record)?
        {
            return Ok(false);
        }
        let TypeRepr::Data(layout) = generator.layout(typed(first_record)?)?.repr else {
            return Ok(false);
        };
        self.lower(generator, first_record)?;
        let first = self.save(ValType::I64);
        self.lower(generator, second_record)?;
        let second = self.save(ValType::I64);
        self.op(I::I32Const(0));
        for variant in &layout.variants {
            self.tag_matches(first, &layout, variant.tag);
            self.tag_matches(second, &layout, variant.tag);
            self.ops([I::I32And, I::I32Or]);
        }
        if op == BinOp::NotSame {
            self.op(I::I32Eqz);
        }
        self.op(I::I64ExtendI32U);
        Ok(true)
    }

    fn arith(&mut self, op: Arith, num: Num, a: u32, b: u32, span: Span) -> Result<()> {
        match num.kind() {
            NumKind::Integer { bits, signed } => {
                match op {
                    Arith::Add | Arith::Sub | Arith::Mul => {
                        self.ops([
                            I::LocalGet(a),
                            I::LocalGet(b),
                            match op {
                                Arith::Add => I::I64Add,
                                Arith::Sub => I::I64Sub,
                                _ => I::I64Mul,
                            },
                        ]);
                    }
                    Arith::Div | Arith::Rem => {
                        self.ops([
                            I::LocalGet(b),
                            I::I64Eqz,
                            I::If(BlockType::Result(ValType::I64)),
                            I::I64Const(0),
                            I::Else,
                        ]);
                        if signed && bits == 64 && op == Arith::Div {
                            self.ops([
                                I::LocalGet(a),
                                I::I64Const(i64::MIN),
                                I::I64Eq,
                                I::LocalGet(b),
                                I::I64Const(-1),
                                I::I64Eq,
                                I::I32And,
                                I::If(BlockType::Result(ValType::I64)),
                                I::I64Const(i64::MIN),
                                I::Else,
                            ]);
                        }
                        self.ops([
                            I::LocalGet(a),
                            I::LocalGet(b),
                            match (op, signed) {
                                (Arith::Div, true) => I::I64DivS,
                                (Arith::Div, false) => I::I64DivU,
                                (_, true) => I::I64RemS,
                                (_, false) => I::I64RemU,
                            },
                        ]);
                        if signed && bits == 64 && op == Arith::Div {
                            self.op(I::End);
                        }
                        self.op(I::End);
                    }
                    Arith::Pow => self.pow(a, b, signed),
                }
                self.narrow(bits, signed);
            }
            NumKind::Float { bits } => {
                let native = if bits == 32 {
                    ValType::F32
                } else {
                    ValType::F64
                };
                self.op(I::LocalGet(a));
                self.native(native);
                self.op(I::LocalGet(b));
                self.native(native);
                self.op(match (op, bits) {
                    (Arith::Add, 32) => I::F32Add,
                    (Arith::Sub, 32) => I::F32Sub,
                    (Arith::Mul, 32) => I::F32Mul,
                    (Arith::Div, 32) => I::F32Div,
                    (Arith::Add, _) => I::F64Add,
                    (Arith::Sub, _) => I::F64Sub,
                    (Arith::Mul, _) => I::F64Mul,
                    (Arith::Div, _) => I::F64Div,
                    _ => {
                        return Err(CodegenError::at(
                            span,
                            "unsupported Wasm seed float exponent/remainder",
                        ));
                    }
                });
                self.carrier(native, false);
            }
            NumKind::Arbitrary => {
                return Err(CodegenError::at(
                    span,
                    "BigInt arithmetic is outside the Wasm seed profile",
                ));
            }
        }
        Ok(())
    }

    fn pow(&mut self, a: u32, b: u32, signed: bool) {
        if signed {
            self.ops([
                I::LocalGet(b),
                I::I64Const(0),
                I::I64LtS,
                I::If(BlockType::Result(ValType::I64)),
                I::LocalGet(a),
                I::I64Const(-1),
                I::I64Eq,
                I::If(BlockType::Result(ValType::I64)),
                I::I64Const(1),
                I::I64Const(-1),
                I::LocalGet(b),
                I::I64Const(1),
                I::I64And,
                I::I64Eqz,
                I::Select,
                I::Else,
                I::LocalGet(a),
                I::I64Const(1),
                I::I64Eq,
                I::I64ExtendI32U,
                I::End,
                I::Else,
            ]);
        }
        self.op(I::I64Const(1));
        let result = self.save(ValType::I64);
        self.ops([
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::LocalGet(b),
            I::I64Eqz,
            I::BrIf(1),
            I::LocalGet(b),
            I::I64Const(1),
            I::I64And,
            I::I32WrapI64,
            I::If(BlockType::Empty),
            I::LocalGet(result),
            I::LocalGet(a),
            I::I64Mul,
            I::LocalSet(result),
            I::End,
        ]);
        self.ops([
            I::LocalGet(a),
            I::LocalGet(a),
            I::I64Mul,
            I::LocalSet(a),
            I::LocalGet(b),
            I::I64Const(1),
            I::I64ShrU,
            I::LocalSet(b),
            I::Br(0),
            I::End,
            I::End,
            I::LocalGet(result),
        ]);
        if signed {
            self.op(I::End);
        }
    }

    pub fn narrow(&mut self, bits: u32, signed: bool) {
        match (bits, signed) {
            (8, true) => self.op(I::I64Extend8S),
            (16, true) => self.op(I::I64Extend16S),
            (32, true) => self.op(I::I64Extend32S),
            (8 | 16 | 32, false) => self.ops([I::I64Const((1_i64 << bits) - 1), I::I64And]),
            _ => {}
        }
    }

    pub fn neg(&mut self, genr: &mut Generator<'_>, num: Num, value: &SpecExpr) -> Result<()> {
        match num.kind() {
            NumKind::Integer { bits, signed } => {
                self.op(I::I64Const(0));
                self.lower(genr, value)?;
                self.op(I::I64Sub);
                self.narrow(bits, signed);
            }
            NumKind::Float { bits } => {
                self.lower(genr, value)?;
                self.ops([
                    I::I64Const(if bits == 32 { 1 << 31 } else { i64::MIN }),
                    I::I64Xor,
                ]);
            }
            NumKind::Arbitrary => {
                return Err(CodegenError::at(
                    value.span,
                    "BigInt negation is outside the Wasm seed profile",
                ));
            }
        }
        Ok(())
    }

    pub fn float_cmp(&mut self, op: BinOp, a: u32, b: u32, wide: bool, span: Span) -> Result<()> {
        let native = if wide { ValType::F64 } else { ValType::F32 };
        let eq = matches!(op, BinOp::Eq | BinOp::NotEq | BinOp::Same | BinOp::NotSame);
        self.op(I::LocalGet(a));
        self.native(native);
        self.op(I::LocalGet(b));
        self.native(native);
        self.op(match (op, wide) {
            (_, true) if eq => I::F64Eq,
            (_, false) if eq => I::F32Eq,
            (BinOp::Lt, true) => I::F64Lt,
            (BinOp::Le, true) => I::F64Le,
            (BinOp::Gt, true) => I::F64Gt,
            (BinOp::Ge, true) => I::F64Ge,
            (BinOp::Lt, false) => I::F32Lt,
            (BinOp::Le, false) => I::F32Le,
            (BinOp::Gt, false) => I::F32Gt,
            (BinOp::Ge, false) => I::F32Ge,
            _ => return Err(CodegenError::at(span, "unsupported numeric comparison")),
        });
        if eq {
            for local in [a, b] {
                self.op(I::LocalGet(local));
                self.native(native);
                self.op(I::LocalGet(local));
                self.native(native);
                self.op(if wide { I::F64Ne } else { I::F32Ne });
            }
            self.ops([I::I32And, I::I32Or]);
            if matches!(op, BinOp::NotEq | BinOp::NotSame) {
                self.op(I::I32Eqz);
            }
        }
        Ok(())
    }

    pub fn compare_units(&mut self, a: u32, b: u32) {
        let index = self.temp(ValType::I32);
        self.ops([
            I::I32Const(0),
            I::LocalSet(index),
            I::Block(BlockType::Result(ValType::I64)),
            I::Loop(BlockType::Empty),
        ]);
        for p in [a, b] {
            self.ops([
                I::LocalGet(index),
                I::LocalGet(p),
                I::I32WrapI64,
                I::I32Load(mem(4, 2)),
                I::I32GeU,
                I::If(BlockType::Empty),
            ]);
            self.ops([
                I::LocalGet(a),
                I::I32WrapI64,
                I::I64Load32U(mem(4, 2)),
                I::LocalGet(b),
                I::I32WrapI64,
                I::I64Load32U(mem(4, 2)),
                I::I64Sub,
                I::Br(2),
                I::End,
            ]);
        }
        for p in [a, b] {
            self.ops([
                I::LocalGet(p),
                I::I32WrapI64,
                I::I32Load(mem(0, 2)),
                I::LocalGet(index),
                I::I32Const(1),
                I::I32Shl,
                I::I32Add,
                I::I64Load16U(mem(0, 1)),
            ]);
        }
        self.op(I::I64Sub);
        let diff = self.save(ValType::I64);
        self.ops([
            I::LocalGet(diff),
            I::LocalGet(diff),
            I::I64Eqz,
            I::I32Eqz,
            I::BrIf(1),
            I::Drop,
            I::LocalGet(index),
            I::I32Const(1),
            I::I32Add,
            I::LocalSet(index),
            I::Br(0),
            I::End,
            I::Unreachable,
            I::End,
        ]);
    }

    fn concat(
        &mut self,
        genr: &mut Generator<'_>,
        a: u32,
        b: u32,
        elements: Option<&TypeLayout>,
        span: Span,
    ) -> Result<()> {
        let (stride, alignment) = match elements {
            Some(layout) => (as_u32(layout.size, span)?, as_u32(layout.align, span)?),
            None => (2, 2),
        };
        self.ops([
            I::LocalGet(a),
            I::I32WrapI64,
            I::I64Load32U(mem(4, 2)),
            I::LocalGet(b),
            I::I32WrapI64,
            I::I64Load32U(mem(4, 2)),
            I::I64Add,
        ]);
        let len = self.save(ValType::I64);
        self.ops([
            I::LocalGet(len),
            I::I64Const(i64::from(u32::MAX / stride.max(1))),
            I::I64GtU,
        ]);
        self.trap_if();
        self.ops([
            I::LocalGet(len),
            I::I32WrapI64,
            I::I32Const(stride.cast_signed()),
            I::I32Mul,
            I::I32Const(alignment.cast_signed()),
            I::Call(genr.alloc),
        ]);
        let data = self.save_allocation();
        let dest = self.temp(ValType::I32);
        self.ops([I::LocalGet(data), I::LocalSet(dest)]);
        for src in [a, b] {
            self.ops([
                I::LocalGet(src),
                I::I32WrapI64,
                I::I32Load(mem(4, 2)),
                I::I32Const(stride.cast_signed()),
                I::I32Mul,
            ]);
            let size = self.save(ValType::I32);
            self.ops([
                I::LocalGet(dest),
                I::LocalGet(src),
                I::I32WrapI64,
                I::I32Load(mem(0, 2)),
                I::LocalGet(size),
                I::MemoryCopy {
                    src_mem: 0,
                    dst_mem: 0,
                },
                I::LocalGet(size),
                I::LocalGet(dest),
                I::I32Add,
                I::LocalSet(dest),
            ]);
        }
        if let Some(layout) = elements
            && super::ownership::Kind::of(layout) != super::ownership::Kind::Immediate
        {
            self.for_index(len, |b, index| {
                b.address(data, index, stride);
                b.load_value(layout, false, 0, span)?;
                let item = b.save(ValType::I64);
                b.link_stored(genr, data, layout, false, item, span)
            })?;
        }
        self.descriptor(genr, data, len);
        Ok(())
    }
}

fn integer_cmp(op: BinOp, signed: bool, span: Span) -> Result<I<'static>> {
    Ok(match (op, signed) {
        (BinOp::Eq | BinOp::Same, _) => I::I64Eq,
        (BinOp::NotEq | BinOp::NotSame, _) => I::I64Ne,
        (BinOp::Lt, true) => I::I64LtS,
        (BinOp::Le, true) => I::I64LeS,
        (BinOp::Gt, true) => I::I64GtS,
        (BinOp::Ge, true) => I::I64GeS,
        (BinOp::Lt, false) => I::I64LtU,
        (BinOp::Le, false) => I::I64LeU,
        (BinOp::Gt, false) => I::I64GtU,
        (BinOp::Ge, false) => I::I64GeU,
        _ => return Err(CodegenError::at(span, "unsupported Wasm seed comparison")),
    })
}
