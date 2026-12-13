//! Portable kernel operations that depend on the target's linear-memory layout.

use flick_backend_support::layout::{Primitive, TypeLayout};
use flick_ir::{IrType, Lang, Span, TypeRef};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::aggregate::{as_u32, list_item};
use super::body::{Body, mem};
use super::module::Generator;
use super::{CodegenError, Result};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Intrinsic {
    Length,
    FromResult,
    Equal,
    Show,
    Defect,
    StringSlice,
    IndexOf,
    LastIndexOf,
    EncodeUtf8,
    DecodeUtf8,
    Convert(Primitive),
    CharCode,
    ListGet,
    Initialize,
    ByteGet,
    ByteSlice,
    BytesToList,
    PackBytes,
    BytesEqual,
    BitAnd,
    BitOr,
    BitXor,
    BitNot,
    ShiftLeft,
    ShiftRight,
    ShiftRightUnsigned,
}

impl Intrinsic {
    pub fn lookup(module: &str, name: &str) -> Option<Self> {
        Some(match (module, name) {
            ("flick:String", "length") | ("flick:rt", "listLength" | "bytesLength") => Self::Length,
            ("flick:rt", "defect") => Self::Defect,
            ("flick:rt", "show" | "showInt64" | "showUInt64" | "stringFromNumber") => Self::Show,
            ("flick:rt", "equals") => Self::Equal,
            ("flick:String", "indexOf" | "flickIndexOf") => Self::IndexOf,
            ("flick:String", "lastIndexOf" | "flickLastIndexOf") => Self::LastIndexOf,
            ("flick:rt", "bytesEncodeUtf8") => Self::EncodeUtf8,
            ("flick:rt", "bytesDecodeUtf8") => Self::DecodeUtf8,
            ("flick:rt", "toInt8") => Self::Convert(Primitive::Int8),
            ("flick:rt", "toInt16") => Self::Convert(Primitive::Int16),
            ("flick:rt", "toInt32" | "intTruncate") => Self::Convert(Primitive::Int),
            ("flick:rt", "toInt64") => Self::Convert(Primitive::Int64),
            ("flick:rt", "toUInt8") => Self::Convert(Primitive::UInt8),
            ("flick:rt", "toUInt16") => Self::Convert(Primitive::UInt16),
            ("flick:rt", "toUInt32") => Self::Convert(Primitive::UInt32),
            ("flick:rt", "toUInt64") => Self::Convert(Primitive::UInt64),
            ("flick:rt", "toFloat32") => Self::Convert(Primitive::Float32),
            ("flick:rt", "toFloat64") => Self::Convert(Primitive::Float),
            ("flick:String", "slice" | "flickSlice") => Self::StringSlice,
            ("flick:String", "charCodeAt" | "flickCharCodeAt") => Self::CharCode,
            ("flick:rt", "listGet") => Self::ListGet,
            ("flick:rt", "listInitialize") => Self::Initialize,
            ("flick:rt", "bytesGet") => Self::ByteGet,
            ("flick:rt", "bytesSlice") => Self::ByteSlice,
            ("flick:rt", "bytesToList") => Self::BytesToList,
            ("flick:rt", "bytesFromList") => Self::PackBytes,
            ("flick:rt", "bytesEqualConstantTime") => Self::BytesEqual,
            ("flick:rt", "bitAnd") => Self::BitAnd,
            ("flick:rt", "bitOr") => Self::BitOr,
            ("flick:rt", "bitXor") => Self::BitXor,
            ("flick:rt", "bitNot") => Self::BitNot,
            ("flick:rt", "shiftLeft") => Self::ShiftLeft,
            ("flick:rt", "shiftRight") => Self::ShiftRight,
            ("flick:rt", "shiftRightUnsignedInt") => Self::ShiftRightUnsigned,
            _ => return None,
        })
    }

    pub fn arity(self) -> usize {
        match self {
            Self::FromResult
            | Self::Show
            | Self::Defect
            | Self::EncodeUtf8
            | Self::DecodeUtf8
            | Self::Convert(_)
            | Self::Length
            | Self::BytesToList
            | Self::PackBytes
            | Self::BitNot => 1,
            Self::StringSlice | Self::ByteSlice => 3,
            _ => 2,
        }
    }
}

impl Body {
    pub fn intrinsic(
        &mut self,
        genr: &mut Generator<'_>,
        intrinsic: Intrinsic,
        ty: &TypeRef,
        span: Span,
    ) -> Result<()> {
        let index = genr.kernel_function(intrinsic, ty, span)?;
        let (params, result) = genr.signature_kinds(ty, intrinsic.arity(), span)?;
        self.curry(genr, &params, result, &mut |b, g, args| {
            b.forward(g, index, args, &params);
            Ok(true)
        })
    }

    fn kernel(
        &mut self,
        g: &mut Generator<'_>,
        op: Intrinsic,
        args: &[u32],
        params: &[&TypeRef],
        result: &TypeRef,
        span: Span,
    ) -> Result<()> {
        match (op, args) {
            (Intrinsic::FromResult, [arg]) => self.unwrap_result(g, *arg, params[0], span)?,
            (Intrinsic::Show, [x]) => self.show(g, *x, params[0], span)?,
            (Intrinsic::Defect, [_]) => self.op(I::Unreachable),
            (Intrinsic::Equal, [a, b]) => {
                let compare = g.equality_function(params[0], span)?;
                self.ops([
                    I::LocalGet(*a),
                    I::LocalGet(*b),
                    I::Call(compare),
                    I::I64ExtendI32U,
                ]);
            }
            (Intrinsic::EncodeUtf8, [seq]) => self.encode_utf8(g, *seq)?,
            (Intrinsic::DecodeUtf8, [seq]) => self.decode_utf8(g, *seq, result, span)?,
            (Intrinsic::IndexOf | Intrinsic::LastIndexOf, [needle, text]) => self.find_text(
                g,
                *needle,
                *text,
                matches!(op, Intrinsic::LastIndexOf),
                result,
                span,
            )?,
            (Intrinsic::Convert(target), [x]) => self.convert(g, *x, params[0], target, span)?,
            (Intrinsic::Length, [seq]) => self.length(*seq),
            (Intrinsic::StringSlice, [start, end, seq]) => {
                self.length(*seq);
                let len = self.save(ValType::I64);
                let from = self.slice_bound(*start, len);
                let to = self.slice_bound(*end, len);
                self.new_slice(g, *seq, from, to, 2);
            }
            (Intrinsic::CharCode | Intrinsic::ListGet | Intrinsic::ByteGet, [idx, seq]) => {
                let layout = g.layout(result)?;
                self.op(I::LocalGet(*idx));
                self.length(*seq);
                self.ops([I::I64LtU, I::If(BlockType::Result(ValType::I64))]);
                match op {
                    Intrinsic::ListGet => {
                        let element = g.layout(list_item(params[1], span)?)?;
                        self.index(*seq, *idx, as_u32(element.size, span)?);
                        self.load_value(&element, false, 0, span)?;
                    }
                    Intrinsic::CharCode => {
                        self.index(*seq, *idx, 2);
                        self.op(I::I64Load16U(mem(0, 1)));
                    }
                    _ => {
                        self.index(*seq, *idx, 1);
                        self.op(I::I64Load8U(mem(0, 0)));
                    }
                }
                let val = self.save(ValType::I64);
                self.result_variant(g, &layout, Lang::Some, &[val], span)?;
                self.op(I::Else);
                self.result_variant(g, &layout, Lang::None, &[], span)?;
                self.op(I::End);
            }
            (Intrinsic::ByteSlice, [start, end, seq]) => {
                self.byte_slice(g, *start, *end, *seq, result, span)?;
            }
            (Intrinsic::Initialize, [count, callback]) => {
                self.initialize(g, *count, *callback, result, span)?;
            }
            (Intrinsic::BytesToList, [seq]) => {
                self.length(*seq);
                let len = self.save(ValType::I64);
                let data = self.array(g, len, 4, 4);
                self.for_index(len, |b, i| {
                    b.address(data, i, 4);
                    b.index(*seq, i, 1);
                    b.ops([I::I32Load8U(mem(0, 0)), I::I32Store(mem(0, 2))]);
                    Ok(())
                })?;
                self.descriptor(g, data, len);
            }
            (Intrinsic::PackBytes, [seq]) => self.pack_bytes(g, *seq, result, span)?,
            (Intrinsic::BytesEqual, [a, b]) => self.bytes_equal(*a, *b)?,
            (Intrinsic::BitNot, [x]) => {
                self.ops([I::LocalGet(*x), I::I64Const(-1), I::I64Xor, I::I64Extend32S]);
            }
            (op, [x, y]) => self.bitwise(op, *x, *y, span)?,
            _ => return Err(CodegenError::at(span, "unsupported kernel arity")),
        }
        Ok(())
    }

    fn byte_slice(
        &mut self,
        g: &mut Generator<'_>,
        start: u32,
        end: u32,
        seq: u32,
        result: &TypeRef,
        span: Span,
    ) -> Result<()> {
        let layout = g.layout(result)?;
        self.ops([
            I::LocalGet(start),
            I::LocalGet(end),
            I::I64LeU,
            I::LocalGet(end),
        ]);
        self.length(seq);
        self.ops([I::I64LeU, I::I32And, I::If(BlockType::Result(ValType::I64))]);
        self.new_slice(g, seq, start, end, 1);
        let val = self.save(ValType::I64);
        self.result_variant(g, &layout, Lang::Some, &[val], span)?;
        self.op(I::Else);
        self.result_variant(g, &layout, Lang::None, &[], span)?;
        self.op(I::End);
        Ok(())
    }
    fn bitwise(&mut self, op: Intrinsic, x: u32, y: u32, span: Span) -> Result<()> {
        self.ops([I::LocalGet(x), I::I32WrapI64, I::LocalGet(y), I::I32WrapI64]);
        self.op(match op {
            Intrinsic::BitAnd => I::I32And,
            Intrinsic::BitOr => I::I32Or,
            Intrinsic::BitXor => I::I32Xor,
            Intrinsic::ShiftLeft => I::I32Shl,
            Intrinsic::ShiftRight => I::I32ShrS,
            Intrinsic::ShiftRightUnsigned => I::I32ShrU,
            _ => return Err(CodegenError::at(span, "unsupported kernel signature")),
        });
        self.op(I::I64ExtendI32S);
        Ok(())
    }

    fn bytes_equal(&mut self, a: u32, b: u32) -> Result<()> {
        self.length(a);
        let len = self.save(ValType::I64);
        self.op(I::LocalGet(len));
        self.length(b);
        self.ops([I::I64Eq, I::If(BlockType::Result(ValType::I64))]);
        self.op(I::I32Const(0));
        let diff = self.save(ValType::I32);
        self.for_index(len, |body, i| {
            body.op(I::LocalGet(diff));
            body.index(a, i, 1);
            body.op(I::I32Load8U(mem(0, 0)));
            body.index(b, i, 1);
            body.ops([
                I::I32Load8U(mem(0, 0)),
                I::I32Xor,
                I::I32Or,
                I::LocalSet(diff),
            ]);
            Ok(())
        })?;
        self.ops([
            I::LocalGet(diff),
            I::I32Eqz,
            I::I64ExtendI32U,
            I::Else,
            I::I64Const(0),
            I::End,
        ]);
        Ok(())
    }

    fn initialize(
        &mut self,
        g: &mut Generator<'_>,
        count: u32,
        callback: u32,
        result: &TypeRef,
        span: Span,
    ) -> Result<()> {
        let element = g.layout(list_item(result, span)?)?;
        self.ops([
            I::I64Const(0),
            I::LocalGet(count),
            I::LocalGet(count),
            I::I64Const(0),
            I::I64LtS,
            I::Select,
        ]);
        let len = self.save(ValType::I64);
        let data = self.array(
            g,
            len,
            as_u32(element.size, span)?,
            as_u32(element.align, span)?,
        );
        self.for_index(len, |b, i| {
            b.retain_value(g, callback, super::ownership::Kind::Closure);
            b.apply(callback, i, false);
            let value = b.save(ValType::I64);
            b.address(data, i, as_u32(element.size, span)?);
            let address = b.save(ValType::I32);
            b.link_stored(g, data, &element, false, value, span)?;
            b.store_value(&element, false, 0, address, value, span)?;
            b.release_value(g, value, super::ownership::Kind::of(&element));
            Ok(())
        })?;
        self.descriptor(g, data, len);
        Ok(())
    }

    fn pack_bytes(
        &mut self,
        g: &mut Generator<'_>,
        seq: u32,
        result: &TypeRef,
        span: Span,
    ) -> Result<()> {
        use flick_backend_support::layout::TypeRepr;
        let layout = g.layout(result)?;
        let IrType::Named { args, .. } = &**result else {
            return Err(CodegenError::at(span, "expected Result type"));
        };
        let tuple = args
            .first()
            .ok_or_else(|| CodegenError::at(span, "missing ByteError type"))?;
        let tuple = g.layout(tuple)?;
        let TypeRepr::Tuple(ref shapes) = tuple.repr else {
            return Err(CodegenError::at(span, "expected (index, value) byte error"));
        };
        let [index_field, value_field] = shapes.fields.as_slice() else {
            return Err(CodegenError::at(span, "invalid byte error tuple"));
        };
        self.op(I::Block(BlockType::Result(ValType::I64)));
        self.length(seq);
        let len = self.save(ValType::I64);
        let data = self.array(g, len, 1, 1);
        self.for_index(len, |b, i| {
            b.index(seq, i, 4);
            b.op(I::I64Load32S(mem(0, 2)));
            let val = b.save(ValType::I64);
            b.ops([
                I::LocalGet(val),
                I::I64Const(255),
                I::I64GtU,
                I::If(BlockType::Empty),
            ]);
            let ptr = b.new_value(g, &tuple, span)?;
            b.write_field(g, ptr, index_field, i, span)?;
            b.write_field(g, ptr, value_field, val, span)?;
            b.ops([I::LocalGet(ptr), I::I64ExtendI32U]);
            let error = b.save(ValType::I64);
            b.result_variant(g, &layout, Lang::Err, &[error], span)?;
            b.ops([I::Br(3), I::End]);
            b.address(data, i, 1);
            b.ops([I::LocalGet(val), I::I64Store8(mem(0, 0))]);
            Ok(())
        })?;
        self.descriptor(g, data, len);
        let bytes = self.save(ValType::I64);
        self.result_variant(g, &layout, Lang::Ok, &[bytes], span)?;
        self.op(I::End);
        Ok(())
    }

    pub fn result_variant(
        &mut self,
        g: &mut Generator<'_>,
        layout: &TypeLayout,
        role: Lang,
        args: &[u32],
        span: Span,
    ) -> Result<()> {
        let name = g.role(role, span)?;
        self.variant(g, layout, &name, args, span)
    }

    fn slice_bound(&mut self, x: u32, len: u32) -> u32 {
        self.ops([
            I::LocalGet(x),
            I::LocalGet(len),
            I::I64Add,
            I::LocalGet(x),
            I::LocalGet(x),
            I::I64Const(0),
            I::I64LtS,
            I::Select,
        ]);
        let relative = self.save(ValType::I64);
        self.ops([
            I::I64Const(0),
            I::LocalGet(relative),
            I::LocalGet(relative),
            I::I64Const(0),
            I::I64LtS,
            I::Select,
        ]);
        let positive = self.save(ValType::I64);
        self.ops([
            I::LocalGet(len),
            I::LocalGet(positive),
            I::LocalGet(positive),
            I::LocalGet(len),
            I::I64GtU,
            I::Select,
        ]);
        self.save(ValType::I64)
    }

    fn new_slice(&mut self, g: &Generator<'_>, seq: u32, start: u32, end: u32, stride: u32) {
        self.index(seq, start, stride);
        let data = self.save(ValType::I32);
        self.ops([
            I::I64Const(0),
            I::LocalGet(end),
            I::LocalGet(start),
            I::I64Sub,
            I::LocalGet(end),
            I::LocalGet(start),
            I::I64LtU,
            I::Select,
        ]);
        let len = self.save(ValType::I64);
        self.descriptor(g, data, len);
    }

    pub fn array(&mut self, g: &Generator<'_>, len: u32, stride: u32, align: u32) -> u32 {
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
            I::I32Const(align.cast_signed()),
            I::Call(g.alloc),
        ]);
        self.save_allocation()
    }

    pub fn descriptor(&mut self, g: &Generator<'_>, data: u32, len: u32) {
        let s = self.allocate(g, 8, 4);
        self.ops([
            I::LocalGet(len),
            I::I64Eqz,
            I::If(BlockType::Empty),
            I::Else,
            I::LocalGet(s),
            I::LocalGet(data),
            I::Call(g.link),
            I::End,
        ]);
        self.ops([
            I::LocalGet(s),
            I::LocalGet(data),
            I::I32Store(mem(0, 2)),
            I::LocalGet(s),
            I::LocalGet(len),
            I::I64Store32(mem(4, 2)),
            I::LocalGet(s),
            I::I64ExtendI32U,
        ]);
    }

    pub fn length(&mut self, seq: u32) {
        self.ops([I::LocalGet(seq), I::I32WrapI64, I::I64Load32U(mem(4, 2))]);
    }

    pub fn index(&mut self, seq: u32, i: u32, stride: u32) {
        self.ops([
            I::LocalGet(seq),
            I::I32WrapI64,
            I::I32Load(mem(0, 2)),
            I::LocalGet(i),
            I::I32WrapI64,
            I::I32Const(stride.cast_signed()),
            I::I32Mul,
            I::I32Add,
        ]);
    }

    pub fn address(&mut self, data: u32, i: u32, stride: u32) {
        self.ops([
            I::LocalGet(data),
            I::LocalGet(i),
            I::I32WrapI64,
            I::I32Const(stride.cast_signed()),
            I::I32Mul,
            I::I32Add,
        ]);
    }

    pub fn for_index(
        &mut self,
        len: u32,
        body: impl FnOnce(&mut Body, u32) -> Result<()>,
    ) -> Result<()> {
        self.op(I::I64Const(0));
        let i = self.save(ValType::I64);
        self.ops([
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::LocalGet(i),
            I::LocalGet(len),
            I::I64GeU,
            I::BrIf(1),
        ]);
        body(self, i)?;
        self.ops([
            I::LocalGet(i),
            I::I64Const(1),
            I::I64Add,
            I::LocalSet(i),
            I::Br(0),
            I::End,
            I::End,
        ]);
        Ok(())
    }
}

impl Generator<'_> {
    pub fn kernel_function(
        &mut self,
        intrinsic: Intrinsic,
        ty: &TypeRef,
        span: Span,
    ) -> Result<u32> {
        if let Some(&known) = self.kernels.get(&(intrinsic, ty.clone())) {
            return Ok(known);
        }
        let mut result = ty;
        let mut params = vec![];
        for _ in 0..intrinsic.arity() {
            let IrType::Fun {
                param,
                result: next,
                ..
            } = &**result
            else {
                return Err(CodegenError::at(
                    span,
                    "kernel binding has the wrong function type",
                ));
            };
            params.push(param);
            result = next;
        }
        let n = u32::try_from(params.len()).expect("fixed kernel arity");
        let index = self.reserve(vec![ValType::I64; params.len()], Some(ValType::I64));
        let mut b = Body::new(n);
        for (i, ty) in params.iter().enumerate() {
            b.own(
                u32::try_from(i).expect("fixed kernel arity"),
                self.kind(ty)?,
            );
        }
        b.kernel(
            self,
            intrinsic,
            &(0..n).collect::<Vec<_>>(),
            &params,
            result,
            span,
        )?;
        let kind = self.kind(result)?;
        b.retain_top(self, kind);
        b.clean(self, 0);
        self.set(index, b);
        self.kernels.insert((intrinsic, ty.clone()), index);
        Ok(index)
    }
}
