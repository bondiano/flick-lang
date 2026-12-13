//! Each managed field contributes one outgoing edge. Detached lists retain
//! their children during a reuse rewrite. Zero-count blocks themselves form
//! the destruction worklist, so release never needs to allocate or recurse.

use super::super::storage::{SLOT_EDGE, SLOT_NEXT};
use super::{
    ALLOCATIONS, Body, EDGES, Generator, I, LIVE, LIVE_BYTES, NEXT_DEAD, PAYLOAD, PEAK_BYTES, REFS,
    REGION, REUSES, SIZE, ValType, mem, pool::Pool,
};
use wasm_encoder::BlockType;

impl Generator<'_> {
    pub(super) fn managed_blocks(&mut self, pool: &Pool) {
        self.alloc = self.managed_alloc(pool);
        let inc = self.increment();
        self.retain = self.retain_owner(pool, inc);
        let attach = self.attach_edge(pool, inc);
        self.link = self.link_owners(pool, attach);
        self.copy_owner_edges(pool, attach);
        self.unique_owner(pool);
        self.set_layout = self.stamp_layout();
        self.try_reuse = self.try_reuse_cell(pool);
        let decrement = self.decrement();
        let discard = self.discard_edges(pool, decrement);
        let retire = self.retire_object(pool);
        let drain = self.drain_dead(retire, discard);
        let mut b = Body::new(1);
        b.ops([
            I::LocalGet(0),
            I::If(BlockType::Empty),
            I::LocalGet(0),
            I::I32Const(0),
            I::Call(discard),
            I::Call(drain),
            I::End,
        ]);
        self.drop_edges = self.internal(1, false, b);
        self.release = self.release_root(pool, retire, drain);
        self.replace_edge = self.replace_slot_edge(pool, attach, inc, decrement, drain);
        self.close_region = self.close_local_region();
    }

    // Only a write after construction can create a cycle. Each such managed
    // slot keeps its backing alive once. Detach it before retiring that token.
    fn close_local_region(&mut self) -> u32 {
        let mut b = Body::new(0);
        let slot = b.temp(ValType::I32);
        b.ops([
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::GlobalGet(REGION),
            I::LocalTee(slot),
            I::I32Const(1),
            I::I32LeU,
            I::BrIf(1),
        ]);
        b.word(slot, SLOT_NEXT);
        b.ops([
            I::GlobalSet(REGION),
            I::I32Const(0),
            I::LocalGet(slot),
            I::I32Const(0),
            I::Call(self.replace_edge),
            I::LocalGet(slot),
            I::Call(self.release),
            I::Br(0),
            I::End,
            I::End,
            I::I32Const(0),
            I::GlobalSet(REGION),
        ]);
        self.internal(0, false, b)
    }

    // (parent payload, slot address, child payload). The first managed
    // assignment links an edge to the parent. Thereafter the slot owns that
    // edge until its parent dies, including when it holds a static value.
    fn replace_slot_edge(
        &mut self,
        pool: &Pool,
        attach: u32,
        inc: u32,
        dec: u32,
        drain: u32,
    ) -> u32 {
        let mut b = Body::new(3);
        b.ops([I::LocalGet(2), I::Call(pool.owner), I::LocalSet(2)]);
        b.word(1, SLOT_EDGE);
        let edge = b.save(ValType::I32);
        b.ops([I::LocalGet(edge), I::If(BlockType::Empty)]);
        // Retain first. The same object may be stored back into its slot.
        b.ops([
            I::LocalGet(2),
            I::If(BlockType::Empty),
            I::LocalGet(2),
            I::Call(inc),
            I::End,
        ]);
        b.word(edge, NEXT_DEAD);
        b.set_word(edge, NEXT_DEAD, I::LocalGet(2));
        b.ops([I::I32Const(0), I::Call(dec), I::Call(drain), I::Else]);
        b.ops([I::LocalGet(2), I::If(BlockType::Empty)]);
        b.ops([
            I::LocalGet(0),
            I::Call(pool.owner),
            I::LocalTee(0),
            I::LocalGet(2),
            I::Call(attach),
        ]);
        b.op(I::LocalGet(1));
        b.word(0, EDGES);
        b.ops([I::I32Store(mem(SLOT_EDGE, 2)), I::End, I::End]);
        self.internal(3, false, b)
    }

    fn managed_alloc(&mut self, pool: &Pool) -> u32 {
        let mut b = Body::new(2);
        b.ops([I::LocalGet(0), I::LocalGet(1), I::Call(pool.new)]);
        let slot = b.save(ValType::I32);
        b.set_word(slot, REFS, I::I32Const(1));
        b.ops([
            I::LocalGet(slot),
            I::I32Load(mem(PAYLOAD, 2)),
            I::I32Const(4),
            I::I32Sub,
            I::I32Const(0),
            I::I32Store(mem(0, 2)),
        ]);
        b.add_global(ALLOCATIONS, I::I32Const(1));
        b.add_global(LIVE, I::I32Const(1));
        b.ops([
            I::GlobalGet(REUSES),
            I::LocalGet(slot),
            I::I32Load(mem(NEXT_DEAD, 2)),
            I::I32Add,
            I::GlobalSet(REUSES),
        ]);
        b.ops([
            I::GlobalGet(LIVE_BYTES),
            I::LocalGet(slot),
            I::I32Load(mem(SIZE, 2)),
            I::I32Add,
            I::GlobalSet(LIVE_BYTES),
        ]);
        b.ops([
            I::GlobalGet(LIVE_BYTES),
            I::GlobalGet(PEAK_BYTES),
            I::I32GtU,
            I::If(BlockType::Empty),
            I::GlobalGet(LIVE_BYTES),
            I::GlobalSet(PEAK_BYTES),
            I::End,
        ]);
        b.word(slot, PAYLOAD);
        self.helper(
            "flick_rc_alloc",
            vec![ValType::I32; 2],
            Some(ValType::I32),
            b,
        )
    }

    // Header-based primitives have already resolved an interior pointer.
    fn increment(&mut self) -> u32 {
        let mut b = Body::new(1);
        b.ops([
            I::LocalGet(0),
            I::LocalGet(0),
            I::I32Load(mem(REFS, 2)),
            I::I32Const(1),
            I::I32Add,
        ]);
        let refs = b.save(ValType::I32);
        b.ops([I::LocalGet(refs), I::I32Eqz]);
        b.trap_if();
        b.ops([I::LocalGet(refs), I::I32Store(mem(REFS, 2))]);
        self.internal(1, false, b)
    }

    fn retain_owner(&mut self, pool: &Pool, inc: u32) -> u32 {
        let mut b = Body::new(1);
        b.ops([
            I::LocalGet(0),
            I::Call(pool.owner),
            I::LocalTee(0),
            I::If(BlockType::Empty),
            I::LocalGet(0),
            I::Call(inc),
            I::End,
        ]);
        self.helper("flick_retain", vec![ValType::I32], None, b)
    }

    fn attach_edge(&mut self, pool: &Pool, inc: u32) -> u32 {
        let mut b = Body::new(2);
        b.ops([I::I32Const(1), I::I32Const(1), I::Call(pool.new)]);
        let edge = b.save(ValType::I32);
        b.ops([I::LocalGet(1), I::Call(inc)]);
        b.set_word(edge, NEXT_DEAD, I::LocalGet(1));
        b.ops([
            I::LocalGet(edge),
            I::LocalGet(0),
            I::I32Load(mem(EDGES, 2)),
            I::I32Store(mem(EDGES, 2)),
        ]);
        b.set_word(0, EDGES, I::LocalGet(edge));
        self.internal(2, false, b)
    }

    fn link_owners(&mut self, pool: &Pool, attach: u32) -> u32 {
        let mut b = Body::new(2);
        for p in [0, 1] {
            b.ops([
                I::LocalGet(p),
                I::Call(pool.owner),
                I::LocalTee(p),
                I::I32Eqz,
                I::If(BlockType::Empty),
                I::Return,
                I::End,
            ]);
        }
        b.ops([I::LocalGet(0), I::LocalGet(1), I::Call(attach)]);
        self.helper("flick_rc_link", vec![ValType::I32; 2], None, b)
    }

    fn copy_owner_edges(&mut self, pool: &Pool, attach: u32) -> u32 {
        let mut b = Body::new(2);
        for p in [0, 1] {
            b.ops([
                I::LocalGet(p),
                I::Call(pool.owner),
                I::LocalTee(p),
                I::I32Eqz,
                I::If(BlockType::Empty),
                I::Return,
                I::End,
            ]);
        }
        b.ops([
            I::LocalGet(0),
            I::LocalGet(1),
            I::I32Eq,
            I::If(BlockType::Empty),
            I::Return,
            I::End,
        ]);
        b.word(1, EDGES);
        let edge = b.save(ValType::I32);
        b.ops([
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::LocalGet(edge),
            I::I32Eqz,
            I::BrIf(1),
            // A mutable slot holding a static value has no managed child.
            I::LocalGet(edge),
            I::I32Load(mem(NEXT_DEAD, 2)),
            I::LocalTee(1),
            I::If(BlockType::Empty),
            I::LocalGet(0),
            I::LocalGet(1),
            I::Call(attach),
            I::End,
            I::LocalGet(edge),
            I::I32Load(mem(EDGES, 2)),
            I::LocalSet(edge),
            I::Br(0),
            I::End,
            I::End,
        ]);
        self.helper("flick_rc_copy_edges", vec![ValType::I32; 2], None, b)
    }

    fn unique_owner(&mut self, pool: &Pool) -> u32 {
        let mut b = Body::new(1);
        b.ops([I::LocalGet(0), I::Call(pool.owner)]);
        let h = b.save(ValType::I32);
        b.ops([
            I::LocalGet(h),
            I::If(BlockType::Result(ValType::I32)),
            I::LocalGet(h),
            I::I32Load(mem(REFS, 2)),
            I::I32Const(1),
            I::I32Eq,
            I::LocalGet(h),
            I::I32Load(mem(PAYLOAD, 2)),
            I::LocalGet(0),
            I::I32Eq,
            I::I32And,
            I::Else,
            I::I32Const(0),
            I::End,
        ]);
        self.helper("flick_rc_unique", vec![ValType::I32], Some(ValType::I32), b)
    }

    // Called only on a fresh managed allocation. The tag is adjacent to
    // the payload even if a large alignment inserted padding in the slot.
    fn stamp_layout(&mut self) -> u32 {
        let mut b = Body::new(2);
        b.ops([
            I::LocalGet(0),
            I::I32Const(4),
            I::I32Sub,
            I::LocalGet(1),
            I::I32Store(mem(0, 2)),
        ]);
        self.internal(2, false, b)
    }

    // Return the detached edge chain (possibly empty) for a unique cell, or
    // -1 when the caller must allocate. Edge nodes have aligned addresses.
    fn try_reuse_cell(&mut self, pool: &Pool) -> u32 {
        let mut b = Body::new(2);
        b.ops([I::LocalGet(0), I::Call(pool.owner)]);
        let slot = b.save(ValType::I32);
        b.ops([
            I::Block(BlockType::Empty),
            I::LocalGet(slot),
            I::I32Eqz,
            I::BrIf(0),
        ]);
        b.word(slot, REFS);
        b.ops([I::I32Const(1), I::I32Ne, I::BrIf(0)]);
        b.word(slot, PAYLOAD);
        b.ops([I::LocalGet(0), I::I32Ne, I::BrIf(0)]);
        b.ops([
            I::LocalGet(0),
            I::I32Const(4),
            I::I32Sub,
            I::I32Load(mem(0, 2)),
            I::LocalGet(1),
            I::I32Ne,
            I::BrIf(0),
        ]);
        b.add_global(super::IN_PLACE_REUSES, I::I32Const(1));
        b.word(slot, EDGES);
        b.set_word(slot, EDGES, I::I32Const(0));
        b.ops([I::Return, I::End, I::I32Const(-1)]);
        self.internal(2, true, b)
    }

    // (header, pending) -> pending: queue the header if its last owner left.
    fn decrement(&mut self) -> u32 {
        let mut b = Body::new(2);
        b.ops([
            I::LocalGet(0),
            I::If(BlockType::Empty),
            I::LocalGet(0),
            I::I32Load(mem(REFS, 2)),
            I::I32Const(1),
            I::I32Sub,
        ]);
        let refs = b.save(ValType::I32);
        b.set_word(0, REFS, I::LocalGet(refs));
        b.ops([I::LocalGet(refs), I::I32Eqz, I::If(BlockType::Empty)]);
        b.set_word(0, NEXT_DEAD, I::LocalGet(1));
        b.ops([I::LocalGet(0), I::Return, I::End, I::End, I::LocalGet(1)]);
        self.internal(2, true, b)
    }

    // (edge-list, pending) -> pending: consume each edge and recycle its node.
    fn discard_edges(&mut self, pool: &Pool, decrement: u32) -> u32 {
        let mut b = Body::new(2);
        let next = b.temp(ValType::I32);
        b.ops([
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::LocalGet(0),
            I::I32Eqz,
            I::BrIf(1),
            I::LocalGet(0),
            I::I32Load(mem(NEXT_DEAD, 2)),
            I::LocalGet(1),
            I::Call(decrement),
            I::LocalSet(1),
            I::LocalGet(0),
            I::I32Load(mem(EDGES, 2)),
            I::LocalSet(next),
            I::LocalGet(0),
            I::Call(pool.free),
            I::LocalGet(next),
            I::LocalSet(0),
            I::Br(0),
            I::End,
            I::End,
            I::LocalGet(1),
        ]);
        self.internal(2, true, b)
    }

    fn retire_object(&mut self, pool: &Pool) -> u32 {
        let mut b = Body::new(1);
        b.ops([
            I::GlobalGet(LIVE_BYTES),
            I::LocalGet(0),
            I::I32Load(mem(SIZE, 2)),
            I::I32Sub,
            I::GlobalSet(LIVE_BYTES),
        ]);
        b.add_global(LIVE, I::I32Const(-1));
        b.ops([I::LocalGet(0), I::Call(pool.free)]);
        self.internal(1, false, b)
    }

    fn release_root(&mut self, pool: &Pool, retire: u32, drain: u32) -> u32 {
        let mut b = Body::new(1);
        b.ops([
            I::LocalGet(0),
            I::Call(pool.owner),
            I::LocalTee(0),
            I::I32Eqz,
            I::If(BlockType::Empty),
            I::Return,
            I::End,
        ]);
        b.ops([
            I::LocalGet(0),
            I::I32Load(mem(REFS, 2)),
            I::I32Const(1),
            I::I32Sub,
        ]);
        let refs = b.save(ValType::I32);
        b.set_word(0, REFS, I::LocalGet(refs));
        b.ops([
            I::LocalGet(refs),
            I::If(BlockType::Empty),
            I::Return,
            I::End,
        ]);
        b.ops([
            I::LocalGet(0),
            I::I32Load(mem(EDGES, 2)),
            I::If(BlockType::Empty),
        ]);
        b.set_word(0, NEXT_DEAD, I::I32Const(0));
        b.ops([
            I::LocalGet(0),
            I::Call(drain),
            I::Else,
            I::LocalGet(0),
            I::Call(retire),
            I::End,
        ]);
        self.helper("flick_release", vec![ValType::I32], None, b)
    }

    fn drain_dead(&mut self, retire: u32, discard: u32) -> u32 {
        let mut b = Body::new(1);
        let next = b.temp(ValType::I32);
        b.ops([
            I::Block(BlockType::Empty),
            I::Loop(BlockType::Empty),
            I::LocalGet(0),
            I::I32Eqz,
            I::BrIf(1),
            I::LocalGet(0),
            I::I32Load(mem(EDGES, 2)),
            I::LocalGet(0),
            I::I32Load(mem(NEXT_DEAD, 2)),
            I::Call(discard),
            I::LocalSet(next),
            I::LocalGet(0),
            I::Call(retire),
            I::LocalGet(next),
            I::LocalSet(0),
            I::Br(0),
            I::End,
            I::End,
        ]);
        self.internal(1, false, b)
    }
}
