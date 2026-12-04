//! Boundary frames own allocations until their post-return. The canonical
//! realloc entry point preserves the shorter old/new prefix on resize.

use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::{body::Body, module::Generator};

impl Generator<'_> {
    pub fn runtime(&mut self) {
        self.allocator();
        self.frames();
        self.reallocator();
    }

    fn allocator(&mut self) {
        let mut b = Body::new(2);
        // allocate(bytes, alignment); perform address arithmetic in i64.
        let ptr = b.temp(ValType::I64);
        let end = b.temp(ValType::I64);
        let pages = b.temp(ValType::I32);
        b.ops([
            I::LocalGet(1),
            I::I32Eqz,
            I::LocalGet(1),
            I::LocalGet(1),
            I::I32Const(1),
            I::I32Sub,
            I::I32And,
            I::I32Or,
        ]);
        b.trap_if();
        b.ops([
            I::GlobalGet(0),
            I::I64ExtendI32U,
            I::LocalGet(1),
            I::I64ExtendI32U,
            I::I64Add,
            I::I64Const(1),
            I::I64Sub,
            I::I64Const(0),
            I::LocalGet(1),
            I::I64ExtendI32U,
            I::I64Sub,
            I::I64And,
            I::LocalTee(ptr),
        ]);
        b.ops([
            I::LocalGet(0),
            I::I64ExtendI32U,
            I::I64Add,
            I::LocalTee(end),
            I::I64Const(i64::from(u32::MAX)),
            I::I64GtU,
        ]);
        b.trap_if();
        b.ops([
            I::LocalGet(end),
            I::I64Const(65535),
            I::I64Add,
            I::I64Const(16),
            I::I64ShrU,
            I::I32WrapI64,
            I::LocalTee(pages),
            I::MemorySize(0),
            I::I32GtU,
            I::If(BlockType::Empty),
        ]);
        b.ops([
            I::LocalGet(pages),
            I::MemorySize(0),
            I::I32Sub,
            I::MemoryGrow(0),
            I::I32Const(-1),
            I::I32Eq,
        ]);
        b.trap_if();
        b.ops([
            I::End,
            I::LocalGet(end),
            I::I32WrapI64,
            I::GlobalSet(0),
            I::LocalGet(ptr),
            I::I32WrapI64,
        ]);
        self.alloc = self.reserve(vec![ValType::I32; 2], Some(ValType::I32));
        self.set(self.alloc, b);
    }

    fn frames(&mut self) {
        let mut mark = Body::new(0);
        mark.op(I::GlobalGet(0));
        self.helper("flick_arena_mark", vec![], Some(ValType::I32), mark);

        let mut reset = Body::new(1);
        reset.ops([
            I::LocalGet(0),
            I::GlobalGet(1),
            I::I32LtU,
            I::LocalGet(0),
            I::GlobalGet(0),
            I::I32GtU,
            I::I32Or,
        ]);
        reset.trap_if();
        reset.ops([I::LocalGet(0), I::GlobalSet(0)]);
        self.helper("flick_arena_reset", vec![ValType::I32], None, reset);
    }

    fn reallocator(&mut self) {
        let mut realloc = Body::new(4);
        let result = realloc.temp(ValType::I32);
        realloc.ops([I::LocalGet(3), I::I32Eqz, I::If(BlockType::Empty)]);
        realloc.ops([
            I::LocalGet(0),
            I::GlobalGet(1),
            I::I32GeU,
            I::LocalGet(0),
            I::I64ExtendI32U,
            I::LocalGet(1),
            I::I64ExtendI32U,
            I::I64Add,
            I::GlobalGet(0),
            I::I64ExtendI32U,
            I::I64Eq,
            I::I32And,
            I::If(BlockType::Empty),
            I::LocalGet(0),
            I::GlobalSet(0),
            I::End,
            I::I32Const(0),
            I::Return,
            I::End,
        ]);
        realloc.ops([
            I::LocalGet(3),
            I::LocalGet(2),
            I::Call(self.alloc),
            I::LocalSet(result),
        ]);
        realloc.ops([
            I::LocalGet(1),
            I::If(BlockType::Empty),
            I::LocalGet(result),
            I::LocalGet(0),
            I::LocalGet(1),
            I::LocalGet(3),
            I::LocalGet(1),
            I::LocalGet(3),
            I::I32LtU,
            I::Select,
            I::MemoryCopy {
                src_mem: 0,
                dst_mem: 0,
            },
            I::End,
            I::LocalGet(result),
        ]);
        self.helper(
            "cabi_realloc",
            vec![ValType::I32; 4],
            Some(ValType::I32),
            realloc,
        );
    }
}

impl Body {
    pub fn trap_if(&mut self) {
        self.ops([I::If(BlockType::Empty), I::Unreachable, I::End]);
    }

    pub fn allocate(&mut self, genr: &Generator<'_>, bytes: u32, align: u32) -> u32 {
        self.ops([
            I::I32Const(bytes.max(1).cast_signed()),
            I::I32Const(align.cast_signed()),
            I::Call(genr.alloc),
        ]);
        self.save(ValType::I32)
    }
}
