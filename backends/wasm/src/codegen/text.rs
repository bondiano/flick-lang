//! Operations on UTF-16 code units and the strict UTF-8 byte codec.
use flick_ir::{Lang, Span, TypeRef};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::Result;
use super::body::{Body, mem};
use super::module::Generator;

impl Body {
    pub fn find_text(
        &mut self,
        g: &mut Generator<'_>,
        needle: u32,
        text: u32,
        last: bool,
        result: &TypeRef,
        span: Span,
    ) -> Result<()> {
        self.length(needle);
        let width = self.save(ValType::I64);
        self.length(text);
        let len = self.save(ValType::I64);
        let layout = g.layout(result)?;
        self.op(I::Block(BlockType::Result(ValType::I64)));
        self.ops([
            I::LocalGet(len),
            I::LocalGet(width),
            I::I64GeU,
            I::If(BlockType::Empty),
            I::LocalGet(len),
            I::LocalGet(width),
            I::I64Sub,
        ]);
        let limit = self.save(ValType::I64);
        self.ops([I::LocalGet(limit), I::I64Const(1), I::I64Add]);
        let candidates = self.save(ValType::I64);
        self.for_index(candidates, |b, i| {
            if last {
                b.ops([I::LocalGet(limit), I::LocalGet(i), I::I64Sub]);
            } else {
                b.op(I::LocalGet(i));
            }
            let start = b.save(ValType::I64);
            b.op(I::Block(BlockType::Empty));
            b.for_index(width, |b, j| {
                b.index(needle, j, 2);
                b.op(I::I32Load16U(mem(0, 1)));
                b.ops([I::LocalGet(start), I::LocalGet(j), I::I64Add]);
                let offset = b.save(ValType::I64);
                b.index(text, offset, 2);
                b.ops([I::I32Load16U(mem(0, 1)), I::I32Ne, I::BrIf(2)]);
                Ok(())
            })?;
            b.result_variant(g, &layout, Lang::Some, &[start], span)?;
            b.ops([I::Br(4), I::End]);
            Ok(())
        })?;
        self.op(I::End);
        self.result_variant(g, &layout, Lang::None, &[], span)?;
        self.op(I::End);
        Ok(())
    }

    fn append_code(
        &mut self,
        data: u32,
        len: u32,
        unit: u32,
        (shift, mask, prefix): (i32, i32, i32),
        wide: bool,
    ) {
        self.address(data, len, if wide { 2 } else { 1 });
        self.ops([
            I::LocalGet(unit),
            I::I32Const(shift),
            I::I32ShrU,
            I::I32Const(mask),
            I::I32And,
            I::I32Const(prefix),
            I::I32Or,
        ]);
        self.op(if wide {
            I::I32Store16(mem(0, 1))
        } else {
            I::I32Store8(mem(0, 0))
        });
        self.ops([
            I::LocalGet(len),
            I::I64Const(1),
            I::I64Add,
            I::LocalSet(len),
        ]);
    }

    fn encode_code(&mut self, data: u32, n: u32, code: u32) {
        for (limit, size, prefix, mask) in [
            (0x80, 1, 0, 127),
            (0x800, 2, 192, 31),
            (0x10000, 3, 224, 15),
            (0x0011_0000, 4, 240, 7),
        ] {
            if size < 4 {
                self.ops([
                    I::LocalGet(code),
                    I::I32Const(limit),
                    I::I32LtU,
                    I::If(BlockType::Empty),
                ]);
            }
            self.append_code(data, n, code, (6 * (size - 1), mask, prefix), false);
            for shift in (0..size - 1).rev() {
                self.append_code(data, n, code, (6 * shift, 63, 128), false);
            }
            if size < 4 {
                self.op(I::Else);
            }
        }
        self.ops([I::End, I::End, I::End]);
    }

    pub fn encode_utf8(&mut self, g: &Generator<'_>, seq: u32) -> Result<()> {
        self.length(seq);
        let len = self.save(ValType::I64);
        let data = self.array(g, len, 3, 1);
        let n = self.temp(ValType::I64);
        self.for_index(len, |b, i| {
            b.index(seq, i, 2);
            b.op(I::I32Load16U(mem(0, 1)));
            let code = b.save(ValType::I32);
            b.ops([
                I::LocalGet(code),
                I::I32Const(0xd800),
                I::I32Sub,
                I::I32Const(0x800),
                I::I32LtU,
                I::If(BlockType::Empty),
            ]);
            b.ops([I::LocalGet(i), I::I64Const(1), I::I64Add]);
            let next = b.save(ValType::I64);
            b.ops([
                I::LocalGet(code),
                I::I32Const(0xdc00),
                I::I32LtU,
                I::LocalGet(next),
                I::LocalGet(len),
                I::I64LtU,
                I::I32And,
                I::If(BlockType::Result(ValType::I32)),
            ]);
            b.index(seq, next, 2);
            b.ops([I::I32Load16U(mem(0, 1)), I::I32Const(0xdc00), I::I32Sub]);
            let low = b.save(ValType::I32);
            b.ops([
                I::LocalGet(low),
                I::I32Const(0x400),
                I::I32LtU,
                I::If(BlockType::Result(ValType::I32)),
                I::LocalGet(next),
                I::LocalSet(i),
                I::LocalGet(code),
                I::I32Const(0xd800),
                I::I32Sub,
                I::I32Const(10),
                I::I32Shl,
                I::LocalGet(low),
                I::I32Or,
                I::I32Const(0x10000),
                I::I32Add,
                I::Else,
                I::I32Const(0xfffd),
                I::End,
                I::Else,
                I::I32Const(0xfffd),
                I::End,
                I::LocalSet(code),
                I::End,
            ]);
            b.encode_code(data, n, code);
            Ok(())
        })?;
        self.descriptor(g, data, n);
        Ok(())
    }

    fn utf8_prefix(&mut self, code: u32) -> (u32, u32) {
        let count = self.temp(ValType::I64);
        let min = self.temp(ValType::I32);
        for (bound, extra, minimum, mask) in [
            (0xe0, 1, 0x80, 31),
            (0xf0, 2, 0x800, 15),
            (0xff, 3, 0x10000, 7),
        ] {
            if extra != 3 {
                self.ops([
                    I::LocalGet(code),
                    I::I32Const(bound),
                    I::I32LtU,
                    I::If(BlockType::Empty),
                ]);
            }
            self.ops([
                I::I64Const(extra),
                I::LocalSet(count),
                I::I32Const(minimum),
                I::LocalSet(min),
                I::LocalGet(code),
                I::I32Const(mask),
                I::I32And,
                I::LocalSet(code),
            ]);
            if extra != 3 {
                self.op(I::Else);
            }
        }
        (count, min)
    }

    fn append_scalar(&mut self, data: u32, n: u32, code: u32) {
        self.ops([
            I::LocalGet(code),
            I::I32Const(0x10000),
            I::I32GeU,
            I::If(BlockType::Empty),
            I::LocalGet(code),
            I::I32Const(0x10000),
            I::I32Sub,
            I::LocalSet(code),
        ]);
        self.append_code(data, n, code, (10, 1023, 0xd800), true);
        self.append_code(data, n, code, (0, 1023, 0xdc00), true);
        self.op(I::Else);
        self.append_code(data, n, code, (0, 0xffff, 0), true);
        self.op(I::End);
    }

    pub fn decode_utf8(
        &mut self,
        g: &mut Generator<'_>,
        seq: u32,
        result: &TypeRef,
        span: Span,
    ) -> Result<()> {
        let layout = g.layout(result)?;
        self.length(seq);
        let len = self.save(ValType::I64);
        let data = self.array(g, len, 2, 2);
        let n = self.temp(ValType::I64);
        self.ops([
            I::Block(BlockType::Result(ValType::I64)),
            I::Block(BlockType::Empty),
        ]);
        self.for_index(len, |b, i| {
            b.index(seq, i, 1);
            b.op(I::I32Load8U(mem(0, 0)));
            let code = b.save(ValType::I32);
            b.ops([
                I::LocalGet(code),
                I::I32Const(0x80),
                I::I32GeU,
                I::If(BlockType::Empty),
            ]);
            b.ops([
                I::LocalGet(code),
                I::I32Const(0xc2),
                I::I32Sub,
                I::I32Const(0xf4 - 0xc2),
                I::I32GtU,
                I::BrIf(3),
            ]);
            let (count, min) = b.utf8_prefix(code);
            b.ops([
                I::End,
                I::End,
                I::LocalGet(i),
                I::LocalGet(count),
                I::I64Add,
                I::LocalGet(len),
                I::I64GeU,
                I::BrIf(3),
            ]);
            b.for_index(count, |b, _| {
                b.ops([I::LocalGet(i), I::I64Const(1), I::I64Add, I::LocalSet(i)]);
                b.index(seq, i, 1);
                b.op(I::I32Load8U(mem(0, 0)));
                let byte = b.save(ValType::I32);
                b.ops([
                    I::LocalGet(byte),
                    I::I32Const(192),
                    I::I32And,
                    I::I32Const(128),
                    I::I32Ne,
                    I::BrIf(5),
                    I::LocalGet(code),
                    I::I32Const(6),
                    I::I32Shl,
                    I::LocalGet(byte),
                    I::I32Const(63),
                    I::I32And,
                    I::I32Or,
                    I::LocalSet(code),
                ]);
                Ok(())
            })?;
            b.ops([
                I::LocalGet(code),
                I::LocalGet(min),
                I::I32LtU,
                I::LocalGet(code),
                I::I32Const(0x0010_ffff),
                I::I32GtU,
                I::I32Or,
                I::LocalGet(code),
                I::I32Const(0xd800),
                I::I32Sub,
                I::I32Const(0x800),
                I::I32LtU,
                I::I32Or,
                I::BrIf(3),
                I::End,
            ]);
            b.append_scalar(data, n, code);
            Ok(())
        })?;
        self.descriptor(g, data, n);
        let text = self.save(ValType::I64);
        self.result_variant(g, &layout, Lang::Some, &[text], span)?;
        self.ops([I::Br(1), I::End]);
        self.result_variant(g, &layout, Lang::None, &[], span)?;
        self.op(I::End);
        Ok(())
    }
}
