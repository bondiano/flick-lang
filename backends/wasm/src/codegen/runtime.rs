//! Managed blocks and WIT frames share physical pages. A frame's allocation
//! stack contains only canonical buffers. Managed values live until their
//! final owning edge disappears, even through nested component calls.
//!
//! Live and peak bytes count managed payloads (one byte for an addressable
//! empty value). Linear-memory size also includes slot headers, edge nodes,
//! directory tables and reusable pages. Pool hits and Perceus rewrites are
//! distinct events: a rewrite preserves the allocation and its reference count.

mod boundary;
mod edges;
mod pool;

use wasm_encoder::{BlockType, ConstExpr, GlobalSection, GlobalType, Instruction as I, ValType};

use super::{
    body::{Body, mem},
    module::Generator,
};

// The sparse page map locates the base for an interior pointer. The first
// 16 MiB uses the initial table. Further leaves are allocated on demand.
const DIRECTORY_BYTES: u32 = 256 * 4;
const FREE_LISTS: u32 = DIRECTORY_BYTES;
const FIRST_LEAF: u32 = FREE_LISTS + 33 * 4;
pub(super) const TABLE_BYTES: u32 = FIRST_LEAF + DIRECTORY_BYTES;

const ARENA_HEAD: u32 = 0;
const STATIC_END: u32 = 1;
const META_CURSOR: u32 = 2;
const LIVE: u32 = 3;
const LIVE_BYTES: u32 = 4;
const ALLOCATIONS: u32 = 5;
const REUSES: u32 = 6;
const PEAK_BYTES: u32 = 7;
const IN_PLACE_REUSES: u32 = 8;
pub(super) const FAILURE: u32 = 9;
// Zero denotes no active region. One terminates the intrusive slot list.
pub(super) const REGION: u32 = 10;

const EMPTY_MARK: i32 = 1;
// A zero count distinguishes unowned pool slots (free, canonical or edge)
// from live language objects. EDGES is also the next link in an edge node;
// NEXT_DEAD holds that node's child or a queued object's successor.
const REFS: u64 = 0;
const PAYLOAD: u64 = 4; // next free header while this slot is on a free list
const SIZE: u64 = 8;
const EDGES: u64 = 12; // alternatively, previous header on a WIT frame
const CLASS: u64 = 16;
const NEXT_DEAD: u64 = 20;
const LARGE_PAGES: u64 = 24;
// The last four bytes before each payload hold its private layout tag.
const HEADER_BYTES: i32 = 32;

pub(super) fn globals(globals: &mut GlobalSection, end: u32) {
    for index in 0..=REGION {
        let initial = match index {
            ARENA_HEAD => EMPTY_MARK,
            STATIC_END => end.cast_signed(),
            _ => 0,
        };
        globals.global(
            GlobalType {
                val_type: ValType::I32,
                mutable: index != STATIC_END,
                shared: false,
            },
            &ConstExpr::i32_const(initial),
        );
    }
}

impl Generator<'_> {
    pub fn runtime(&mut self) {
        let pool = self.block_pool();
        self.managed_blocks(&pool);
        self.boundary_frames(&pool);
        for (name, global) in [
            ("flick_heap_live_objects", LIVE),
            ("flick_heap_live_bytes", LIVE_BYTES),
            ("flick_heap_peak_live_bytes", PEAK_BYTES),
            ("flick_heap_allocations", ALLOCATIONS),
            ("flick_heap_reuses", REUSES),
            ("flick_heap_in_place_reuses", IN_PLACE_REUSES),
        ] {
            let mut b = Body::default();
            b.op(I::GlobalGet(global));
            self.helper(name, vec![], Some(ValType::I32), b);
        }
    }

    fn internal(&mut self, arity: usize, result: bool, b: Body) -> u32 {
        let index = self.reserve(vec![ValType::I32; arity], result.then_some(ValType::I32));
        self.set(index, b);
        index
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
        self.save_allocation()
    }

    fn word(&mut self, base: u32, offset: u64) {
        self.ops([I::LocalGet(base), I::I32Load(mem(offset, 2))]);
    }

    fn set_word(&mut self, base: u32, offset: u64, value: I<'static>) {
        self.ops([I::LocalGet(base), value, I::I32Store(mem(offset, 2))]);
    }

    fn add_global(&mut self, index: u32, delta: I<'static>) {
        self.ops([I::GlobalGet(index), delta, I::I32Add, I::GlobalSet(index)]);
    }
}
