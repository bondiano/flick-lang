//! Allocation evidence for budgeted arenas: a counting allocator shows that
//! creation reserves the payload and the slot table once, that requests,
//! writes and reads allocate nothing from the system, and that a refused
//! creation allocates nothing. Run in debug and release.

// The counting allocator forwards every call to `System` unchanged.
#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::thread::LocalKey;

use flick_core::ir::memory::ArenaIntrinsic as Op;
use flick_vm_core::flat::{FlatCause, FlatHeap, FlatId, FlatVal};
use flick_vm_core::{ArenaBlock, Heap};
use flick_vm_kernel::arena_blocks::{Outcome, arena_op};
use flick_vm_kernel::kernel_heap::KernelHeap;
use flick_vm_kernel::scopes::OwnerState;

struct Counting;

thread_local! {
    static ALLOCATED: Cell<usize> = const { Cell::new(0) };
    static FREED: Cell<usize> = const { Cell::new(0) };
}

fn add(counter: &'static LocalKey<Cell<usize>>, bytes: usize) {
    let _ = counter.try_with(|c| c.set(c.get() + bytes));
}

// SAFETY: every call is forwarded to `System` with the same arguments.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        add(&ALLOCATED, layout.size());
        // SAFETY: the caller's contract for `alloc` is passed on unchanged.
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        add(&FREED, layout.size());
        // SAFETY: `ptr` came from `System.alloc` with this layout.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

/// The bytes `f` allocated and freed on this thread.
fn measure<T>(f: impl FnOnce() -> T) -> (T, usize, usize) {
    let (a, d) = (ALLOCATED.with(Cell::get), FREED.with(Cell::get));
    let out = f();
    (
        out,
        ALLOCATED.with(Cell::get) - a,
        FREED.with(Cell::get) - d,
    )
}

#[test]
fn creation_reserves_payload_and_slot_table_once() {
    for budget in [16, 39, 40, 4096] {
        let (block, allocated, _) = measure(|| ArenaBlock::reserve(budget));
        let mut block = block.expect("reserved");
        assert_eq!(allocated, ArenaBlock::reserved_bytes_for(budget));
        assert_eq!(allocated, block.reserved_bytes());
        let ((), allocated, freed) = measure(|| {
            while let Some(index) = block.reserve_buffer(8, 4, 1) {
                let buffer = block.buffer(index).expect("buffer");
                block.store(buffer, 0, u64::MAX).expect("store");
                assert_eq!(block.load(buffer, 0), Some(u64::MAX));
            }
            while block.reserve_slot() {}
            assert!(block.remaining() < 16);
        });
        assert_eq!((allocated, freed), (0, 0), "requests of budget {budget}");
        let ((), _, freed) = measure(|| drop(block));
        assert_eq!(freed, ArenaBlock::reserved_bytes_for(budget));
    }
}

#[test]
fn refused_creation_allocates_nothing() {
    let (block, allocated, freed) = measure(|| ArenaBlock::reserve(usize::MAX));
    assert!(block.is_none());
    assert_eq!((allocated, freed), (0, 0));

    let mut heap = Heap::new();
    heap.set_byte_limit(Some(heap.live_bytes() + Heap::placed_arena_bytes(4096) - 1));
    let live = heap.live_bytes();
    let (arena, allocated, _) = measure(|| heap.alloc_placed_arena(0, 4096));
    assert!(arena.is_none());
    assert_eq!(allocated, 0);
    assert_eq!(heap.live_bytes(), live);

    let mut flat = FlatHeap::new();
    flat.set_byte_limit(Some(flat.live_bytes() + Heap::placed_arena_bytes(4096) - 1));
    let live = flat.live_bytes();
    let (arena, allocated, _) = measure(|| flat.place_arena(0, 4096));
    assert!(arena.is_none());
    assert_eq!(allocated, 0);
    assert_eq!(flat.live_bytes(), live);
}

fn run(
    heap: &mut FlatHeap,
    owners: &mut [OwnerState<FlatVal, FlatCause, FlatId>],
    op: Op,
    args: &mut Vec<FlatVal>,
) -> Outcome<FlatVal> {
    // only a static area adds to the roots
    arena_op(heap, 0, owners, 0, &mut Vec::new(), op, args)
}

#[test]
fn engine_writes_and_reads_allocate_nothing_and_a_refused_make_registers_nothing() {
    let mut heap = FlatHeap::new();
    let mut owners = vec![OwnerState::default()];
    heap.set_byte_limit(Some(heap.live_bytes() + Heap::placed_arena_bytes(64) - 1));
    let mut args = vec![FlatVal::from_int(0), FlatVal::from_int(64)];
    let refused = run(&mut heap, &mut owners, Op::MakeIn, &mut args).expect("make");
    assert_eq!(heap.k_peek_option(&refused).expect("option"), None);
    assert!(owners[0].arenas.is_empty());

    heap.set_byte_limit(None);
    let mut args = vec![FlatVal::from_int(0), FlatVal::from_int(64)];
    let made = run(&mut heap, &mut owners, Op::MakeIn, &mut args).expect("make");
    let arena = heap
        .k_peek_option(&made)
        .expect("option")
        .expect("some arena");
    assert_eq!(owners[0].arenas.len(), 1);
    let mut args = vec![
        arena,
        FlatVal::from_int(4 * 8 + 3),
        FlatVal::from_int(4),
        FlatVal::from_int(7),
    ];
    let buffer = run(&mut heap, &mut owners, Op::BufferIn, &mut args).expect("buffer");
    let buffer = heap
        .k_peek_option(&buffer)
        .expect("option")
        .expect("some buffer");
    // The argument list is reused so the loop itself allocates nothing.
    let mut args = Vec::with_capacity(3);
    let ((), allocated, freed) = measure(|| {
        for i in 0..4 {
            args.clear();
            args.extend([buffer, FlatVal::from_int(i), FlatVal::from_int(i * 100)]);
            run(&mut heap, &mut owners, Op::Write, &mut args).expect("write");
            args.clear();
            args.extend([buffer, FlatVal::from_int(i)]);
            let read = run(&mut heap, &mut owners, Op::Read, &mut args).expect("read");
            assert_eq!(read.as_int(), Some(i * 100));
            args.clear();
            args.push(arena);
            run(&mut heap, &mut owners, Op::Remaining, &mut args).expect("remaining");
        }
    });
    assert_eq!((allocated, freed), (0, 0));
    let mut args = vec![arena];
    let remaining = run(&mut heap, &mut owners, Op::Remaining, &mut args).expect("left");
    // 16 bytes of payload and a 16-byte slot record out of 64.
    assert_eq!(remaining.as_int(), Some(32));
}
