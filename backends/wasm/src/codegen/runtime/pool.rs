//! Size-segregated page pool. Small pages contain equal-size slots, so a
//! mask recovers the slot base. Every page of a large allocation maps to the
//! same header. Literals, directory pages and addresses outside live managed
//! payloads have no owner. The map costs 1 KiB per populated 16 MiB.
use super::{
    Body, CLASS, DIRECTORY_BYTES, EDGES, FIRST_LEAF, FREE_LISTS, Generator, HEADER_BYTES, I,
    LARGE_PAGES, META_CURSOR, PAYLOAD, REFS, SIZE, STATIC_END, ValType, mem,
};
use wasm_encoder::BlockType;

pub(super) struct Pool {
    pub new: u32,   // (size, alignment) -> header
    pub free: u32,  // (header) -> ()
    pub slot: u32,  // (possibly interior address) -> raw slot or zero
    pub owner: u32, // (possibly interior address) -> header or zero
}

impl Generator<'_> {
    pub(super) fn block_pool(&mut self) -> Pool {
        let map_pages = self.map_pages();
        let refill = self.refill_slots(map_pages);
        let new = self.new_slot(refill);
        let free = self.free_slot();
        let slot = self.pointer_slot();
        let owner = self.pointer_owner(slot);
        Pool {
            new,
            free,
            slot,
            owner,
        }
    }

    // Install `tag` for `count` consecutive pages starting at `page`.
    fn map_pages(&mut self) -> u32 {
        let mut b = Body::new(3);
        let directory_entry = b.temp(ValType::I32);
        let leaf = b.temp(ValType::I32);
        b.op(I::Loop(BlockType::Empty));
        b.ops([
            I::GlobalGet(STATIC_END),
            I::LocalGet(0),
            I::I32Const(8),
            I::I32ShrU,
            I::I32Const(2),
            I::I32Shl,
            I::I32Add,
            I::LocalTee(directory_entry),
            I::I32Load(mem(0, 2)),
            I::LocalTee(leaf),
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::LocalGet(0),
            I::I32Const(256),
            I::I32LtU,
            I::If(BlockType::Result(ValType::I32)),
            I::GlobalGet(STATIC_END),
            I::I32Const(FIRST_LEAF.cast_signed()),
            I::I32Add,
            I::Else,
            I::GlobalGet(META_CURSOR),
            I::I32Const(65535),
            I::I32And,
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::I32Const(1),
            I::MemoryGrow(0),
            I::LocalTee(leaf),
            I::I32Const(-1),
            I::I32Eq,
        ]);
        b.trap_if();
        b.ops([
            I::LocalGet(leaf),
            I::I32Const(16),
            I::I32Shl,
            I::GlobalSet(META_CURSOR),
            I::End,
            I::GlobalGet(META_CURSOR),
        ]);
        b.add_global(META_CURSOR, I::I32Const(DIRECTORY_BYTES.cast_signed()));
        b.ops([I::End, I::LocalSet(leaf)]);
        b.set_word(directory_entry, 0, I::LocalGet(leaf));
        b.ops([
            I::End,
            I::LocalGet(leaf),
            I::LocalGet(0),
            I::I32Const(255),
            I::I32And,
            I::I32Const(2),
            I::I32Shl,
            I::I32Add,
            I::LocalGet(2),
            I::I32Store(mem(0, 2)),
            I::LocalGet(0),
            I::I32Const(1),
            I::I32Add,
            I::LocalSet(0),
            I::LocalGet(1),
            I::I32Const(1),
            I::I32Sub,
            I::LocalTee(1),
            I::BrIf(0),
            I::End,
        ]);
        self.internal(3, false, b)
    }

    // (class, number of pages, address of free-list head) -> first slot.
    fn refill_slots(&mut self, map_pages: u32) -> u32 {
        let mut b = Body::new(3);
        let first = b.temp(ValType::I32);
        let cursor = b.temp(ValType::I32);
        let stride = b.temp(ValType::I32);
        b.ops([
            I::LocalGet(1),
            I::MemoryGrow(0),
            I::LocalTee(first),
            I::I32Const(-1),
            I::I32Eq,
        ]);
        b.trap_if();
        b.ops([
            I::LocalGet(first),
            I::LocalGet(1),
            I::LocalGet(0),
            I::I32Const(16),
            I::I32LeU,
            I::If(BlockType::Result(ValType::I32)),
            I::LocalGet(0),
            I::Else,
            I::LocalGet(first),
            I::I32Const(16),
            I::I32Shl,
            I::End,
            I::Call(map_pages),
            I::LocalGet(first),
            I::I32Const(16),
            I::I32Shl,
            I::LocalSet(first),
            I::LocalGet(0),
            I::I32Const(16),
            I::I32LtU,
            I::If(BlockType::Empty),
            I::I32Const(1),
            I::LocalGet(0),
            I::I32Shl,
            I::LocalSet(stride),
            I::LocalGet(first),
            I::I32Const(65536),
            I::I32Add,
            I::LocalSet(cursor),
        ]);
        let next = b.temp(ValType::I32); // zero terminates a free list
        b.ops([
            I::Loop(BlockType::Empty),
            I::LocalGet(cursor),
            I::LocalGet(stride),
            I::I32Sub,
            I::LocalSet(cursor),
        ]);
        b.set_word(cursor, PAYLOAD, I::LocalGet(next));
        b.ops([
            I::LocalGet(cursor),
            I::LocalSet(next),
            I::LocalGet(cursor),
            I::LocalGet(first),
            I::I32Ne,
            I::BrIf(0),
            I::End,
            I::LocalGet(2),
            I::LocalGet(first),
            I::I32Load(mem(PAYLOAD, 2)),
            I::I32Store(mem(0, 2)),
            I::End,
        ]);
        b.set_word(first, LARGE_PAGES, I::LocalGet(1));
        b.op(I::LocalGet(first));
        self.internal(3, true, b)
    }

    fn new_slot(&mut self, refill: u32) -> u32 {
        let mut b = Body::new(2);
        let (class, pages) = b.slot_requirements();
        let head = b.temp(ValType::I32);
        let link = b.temp(ValType::I32);
        let slot = b.temp(ValType::I32);
        b.class_head(class);
        b.ops([
            I::LocalTee(head),
            I::LocalTee(link),
            I::I32Load(mem(0, 2)),
            I::LocalSet(slot),
            // Only 2–4 GiB runs share a class with different capacities.
            I::LocalGet(class),
            I::I32Const(32),
            I::I32Eq,
            I::If(BlockType::Empty),
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::LocalGet(slot),
            I::I32Eqz,
            I::BrIf(1),
            I::LocalGet(slot),
            I::I32Load(mem(LARGE_PAGES, 2)),
            I::LocalGet(pages),
            I::I32GeU,
            I::BrIf(1),
            I::LocalGet(slot),
            I::I32Const(4),
            I::I32Add,
            I::LocalTee(link),
            I::I32Load(mem(0, 2)),
            I::LocalSet(slot),
            I::Br(0),
            I::End,
            I::End,
            I::End,
            I::LocalGet(slot),
            I::If(BlockType::Empty),
            I::LocalGet(link),
            I::LocalGet(slot),
            I::I32Load(mem(PAYLOAD, 2)),
            I::I32Store(mem(0, 2)),
            I::Else,
            I::LocalGet(class),
            I::LocalGet(pages),
            I::LocalGet(head),
            I::Call(refill),
            I::LocalSet(slot),
            I::End,
            I::LocalGet(slot),
            I::LocalGet(slot),
            I::I32Load(mem(SIZE, 2)),
            I::I32Const(0),
            I::I32Ne,
            I::I32Store(mem(super::NEXT_DEAD, 2)),
            I::LocalGet(slot),
            I::LocalGet(slot),
            I::I32Const(HEADER_BYTES - 1),
            I::I32Add,
            I::LocalGet(1),
            I::I32Add,
            I::I32Const(0),
            I::LocalGet(1),
            I::I32Sub,
            I::I32And,
            I::I32Store(mem(PAYLOAD, 2)),
        ]);
        b.set_word(slot, SIZE, I::LocalGet(0));
        b.set_word(slot, CLASS, I::LocalGet(class));
        b.set_word(slot, EDGES, I::I32Const(0));
        b.op(I::LocalGet(slot));
        self.internal(2, true, b)
    }

    fn free_slot(&mut self) -> u32 {
        let mut b = Body::new(1);
        b.word(0, CLASS);
        let class = b.save(ValType::I32);
        b.class_head(class);
        let head = b.save(ValType::I32);
        b.ops([
            I::LocalGet(0),
            I::LocalGet(head),
            I::I32Load(mem(0, 2)),
            I::I32Store(mem(PAYLOAD, 2)),
        ]);
        b.set_word(head, 0, I::LocalGet(0));
        b.set_word(0, REFS, I::I32Const(0));
        b.set_word(0, super::NEXT_DEAD, I::I32Const(0));
        self.internal(1, false, b)
    }

    fn pointer_slot(&mut self) -> u32 {
        let mut b = Body::new(1);
        let page = b.temp(ValType::I32);
        let leaf = b.temp(ValType::I32);
        let tag = b.temp(ValType::I32);
        b.ops([
            I::GlobalGet(STATIC_END),
            I::LocalGet(0),
            I::I32Const(16),
            I::I32ShrU,
            I::LocalTee(page),
            I::I32Const(8),
            I::I32ShrU,
            I::I32Const(2),
            I::I32Shl,
            I::I32Add,
            I::I32Load(mem(0, 2)),
            I::LocalTee(leaf),
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::I32Const(0),
            I::Return,
            I::End,
            I::LocalGet(leaf),
            I::LocalGet(page),
            I::I32Const(255),
            I::I32And,
            I::I32Const(2),
            I::I32Shl,
            I::I32Add,
            I::I32Load(mem(0, 2)),
            I::LocalTee(tag),
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::I32Const(0),
            I::Return,
            I::End,
            I::LocalGet(tag),
            I::I32Const(16),
            I::I32LeU,
            I::If(BlockType::Result(ValType::I32)),
            I::LocalGet(0),
            I::I32Const(-1),
            I::LocalGet(tag),
            I::I32Shl,
            I::I32And,
            I::Else,
            I::LocalGet(tag),
            I::End,
        ]);
        self.internal(1, true, b)
    }

    fn pointer_owner(&mut self, lookup: u32) -> u32 {
        let mut b = Body::new(1);
        let slot = b.temp(ValType::I32);
        b.ops([
            I::LocalGet(0),
            I::Call(lookup),
            I::LocalTee(slot),
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::I32Const(0),
            I::Return,
            I::End,
            I::LocalGet(slot),
            I::I32Const(0),
            I::LocalGet(slot),
            I::I32Load(mem(REFS, 2)),
            I::I32Const(0),
            I::I32Ne,
            I::LocalGet(0),
            I::LocalGet(slot),
            I::I32Load(mem(PAYLOAD, 2)),
            I::I32Sub,
            I::LocalGet(slot),
            I::I32Load(mem(SIZE, 2)),
            I::I32LtU,
            I::I32And,
            I::Select,
        ]);
        self.internal(1, true, b)
    }
}

impl Body {
    // Params 0 and 1 are payload size and alignment. All small-slot bases
    // are aligned to the slot size; multi-page runs align to 64 KiB.
    fn slot_requirements(&mut self) -> (u32, u32) {
        let needed = self.temp(ValType::I64);
        let class = self.temp(ValType::I32);
        let pages = self.temp(ValType::I32);
        self.ops([
            I::LocalGet(1),
            I::I32Eqz,
            I::LocalGet(1),
            I::LocalGet(1),
            I::I32Const(1),
            I::I32Sub,
            I::I32And,
            I::I32Or,
        ]);
        self.trap_if();
        self.ops([
            I::LocalGet(0),
            I::I32Const(1),
            I::LocalGet(0),
            I::Select,
            I::LocalSet(0),
            I::LocalGet(0),
            I::I64ExtendI32U,
            I::LocalGet(1),
            I::I32Const(65536),
            I::I32LeU,
            I::If(BlockType::Result(ValType::I64)),
            I::LocalGet(1),
            I::I32Const(HEADER_BYTES),
            I::LocalGet(1),
            I::I32Const(HEADER_BYTES),
            I::I32GtU,
            I::Select,
            I::I64ExtendI32U,
            I::Else,
            I::LocalGet(1),
            I::I64ExtendI32U,
            I::I64Const(i64::from(HEADER_BYTES - 1)),
            I::I64Add,
            I::End,
            I::I64Add,
            I::LocalTee(needed),
            I::I64Const(i64::from(u32::MAX)),
            I::I64GtU,
        ]);
        self.trap_if();
        self.ops([
            I::I32Const(32),
            I::LocalGet(needed),
            I::I32WrapI64,
            I::I32Const(1),
            I::I32Sub,
            I::I32Clz,
            I::I32Sub,
            I::LocalTee(class),
            I::I32Const(16),
            I::I32LeU,
            I::If(BlockType::Result(ValType::I32)),
            I::I32Const(1),
            I::Else,
            I::LocalGet(class),
            I::I32Const(32),
            I::I32Eq,
            I::If(BlockType::Result(ValType::I32)),
            I::LocalGet(needed),
            I::I64Const(65535),
            I::I64Add,
            I::I64Const(16),
            I::I64ShrU,
            I::I32WrapI64,
            I::Else,
            I::I32Const(1),
            I::LocalGet(class),
            I::I32Const(16),
            I::I32Sub,
            I::I32Shl,
            I::End,
            I::End,
            I::LocalSet(pages),
        ]);
        (class, pages)
    }

    fn class_head(&mut self, class: u32) {
        self.ops([
            I::GlobalGet(STATIC_END),
            I::I32Const(FREE_LISTS.cast_signed()),
            I::I32Add,
            I::LocalGet(class),
            I::I32Const(2),
            I::I32Shl,
            I::I32Add,
        ]);
    }
}
