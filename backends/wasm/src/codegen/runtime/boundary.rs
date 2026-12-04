use super::{
    ARENA_HEAD, Body, EDGES, EMPTY_MARK, Generator, I, NEXT_DEAD, PAYLOAD, SIZE, ValType, mem,
    pool::Pool,
};
use wasm_encoder::BlockType;

// Distinct from a live RC worklist address and from a free slot's zero word.
const BOUNDARY: i32 = -1;

impl Generator<'_> {
    pub(super) fn boundary_frames(&mut self, pool: &Pool) {
        let mut mark = Body::default();
        mark.op(I::GlobalGet(ARENA_HEAD));
        self.helper("flick_arena_mark", vec![], Some(ValType::I32), mark);

        let mut reset = Body::new(1);
        let cursor = reset.temp(ValType::I32);
        // Validate the entire checkpoint before mutating a possibly nested frame.
        reset.ops([
            I::GlobalGet(ARENA_HEAD),
            I::LocalSet(cursor),
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::LocalGet(cursor),
            I::LocalGet(0),
            I::I32Eq,
            I::BrIf(1),
            I::LocalGet(cursor),
            I::I32Const(EMPTY_MARK),
            I::I32Eq,
        ]);
        reset.trap_if();
        reset.ops([
            I::LocalGet(cursor),
            I::I32Load(mem(EDGES, 2)),
            I::LocalSet(cursor),
            I::Br(0),
            I::End,
            I::End,
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::GlobalGet(ARENA_HEAD),
            I::LocalTee(cursor),
            I::LocalGet(0),
            I::I32Eq,
            I::BrIf(1),
            I::LocalGet(cursor),
            I::I32Load(mem(EDGES, 2)),
            I::GlobalSet(ARENA_HEAD),
            I::LocalGet(cursor),
            I::Call(pool.free),
            I::Br(0),
            I::End,
            I::End,
        ]);
        self.helper("flick_arena_reset", vec![ValType::I32], None, reset);
        self.boundary_realloc(pool);
    }

    fn boundary_realloc(&mut self, pool: &Pool) {
        let mut b = Body::new(4);
        let old = b.temp(ValType::I32);
        let slot = b.temp(ValType::I32);
        let ptr = b.temp(ValType::I32);
        b.ops([
            I::LocalGet(1),
            I::If(BlockType::Empty),
            I::LocalGet(0),
            I::Call(pool.slot),
            I::LocalTee(old),
            I::I32Eqz,
        ]);
        b.trap_if();
        b.ops([
            I::LocalGet(old),
            I::I32Load(mem(NEXT_DEAD, 2)),
            I::I32Const(BOUNDARY),
            I::I32Ne,
            I::LocalGet(old),
            I::I32Load(mem(PAYLOAD, 2)),
            I::LocalGet(0),
            I::I32Ne,
            I::I32Or,
            I::LocalGet(old),
            I::I32Load(mem(SIZE, 2)),
            I::LocalGet(1),
            I::I32LtU,
            I::I32Or,
        ]);
        b.trap_if();
        b.ops([
            I::End,
            I::LocalGet(3),
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::LocalGet(old),
            I::GlobalGet(ARENA_HEAD),
            I::I32Eq,
            I::If(BlockType::Empty),
            I::LocalGet(old),
            I::I32Load(mem(EDGES, 2)),
            I::GlobalSet(ARENA_HEAD),
            I::LocalGet(old),
            I::Call(pool.free),
            I::End,
            I::I32Const(0),
            I::Return,
            I::End,
            I::LocalGet(3),
            I::LocalGet(2),
            I::Call(pool.new),
            I::LocalSet(slot),
        ]);
        b.set_word(slot, NEXT_DEAD, I::I32Const(BOUNDARY));
        b.set_word(slot, EDGES, I::GlobalGet(ARENA_HEAD));
        b.ops([
            I::LocalGet(slot),
            I::GlobalSet(ARENA_HEAD),
            I::LocalGet(slot),
            I::I32Load(mem(PAYLOAD, 2)),
            I::LocalSet(ptr),
            I::LocalGet(1),
            I::If(BlockType::Empty),
            I::LocalGet(ptr),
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
            I::LocalGet(ptr),
        ]);
        self.helper("cabi_realloc", vec![ValType::I32; 4], Some(ValType::I32), b);
    }
}
