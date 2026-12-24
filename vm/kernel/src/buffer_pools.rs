//! Buffer pools in budgeted arenas, shared by the Reference and Engine VMs.
//! A pool is the tuple of its slots' buffers, made once; a lease is one of
//! them, so acquiring and releasing a slot allocates nothing. Each owner
//! records a pool once, the first time it acquires from it, and returns the
//! slots it still holds when it closes.

use flick_vm_core::arena_block::{SLOT_BYTES, WIDTHS};
use flick_vm_core::{DefectSpec, Error};

use crate::arena_blocks::{ArenaBlockHeap, Outcome, count, size};
use crate::scopes::OwnerState;
use crate::value::KernelValue;

/// Reserves a pool of slots filled with one element, or `None` with nothing
/// changed. `args` are the arena, alignment times eight plus element code,
/// the pair of elements per slot and slots, and the element.
pub fn make<H: ArenaBlockHeap>(heap: &mut H, execution: usize, args: &[H::Val]) -> Outcome<H::Val> {
    let spec = size(&args[1]).map_err(Err)?;
    let elements = size(&heap.k_project(&args[2], 0).map_err(Err)?).map_err(Err)?;
    let slots = size(&heap.k_project(&args[2], 1).map_err(Err)?).map_err(Err)?;
    let pool = reserve(heap, execution, &args[0], (spec, elements, slots), &args[3])?;
    heap.k_construct_option(pool).map_err(Err)
}

/// The storage of a `Static.area`: a pool of one slot in a block the root
/// owner holds until the execution ends, so every execution has its own.
/// `args` are alignment times eight plus element code, elements, and the
/// element.
pub fn make_static<H: ArenaBlockHeap>(
    heap: &mut H,
    execution: usize,
    owners: &mut [OwnerState<H::Val, H::Cause, H::Id>],
    args: &[H::Val],
) -> Outcome<H::Val> {
    let spec = size(&args[0]).map_err(Err)?;
    let elements = size(&args[1]).map_err(Err)?;
    // the pool's record, then its slot's record and elements
    let budget = WIDTHS
        .get(spec % 8)
        .and_then(|&width| elements.checked_mul(width))
        .and_then(|payload| payload.checked_add(2 * SLOT_BYTES));
    let Some((_, arena, root)) = budget.and_then(|budget| heap.k_place_arena(execution, budget))
    else {
        return Err(Ok(DefectSpec::custom("the host refused a static area")));
    };
    owners[0].arenas.push(root);
    let pool = reserve(heap, execution, &arena, (spec, elements, 1), &args[2]);
    heap.k_drop(arena).map_err(Err)?;
    pool?.ok_or_else(|| Ok(DefectSpec::custom("a checked static area did not fit")))
}

/// Reserves `slots` slots of `elements` each in `arena`, all set to `fill`:
/// the tuple of their buffers, or `None` with nothing changed.
fn reserve<H: ArenaBlockHeap>(
    heap: &mut H,
    execution: usize,
    arena: &H::Val,
    (spec, elements, slots): (usize, usize, usize),
    fill: &H::Val,
) -> Outcome<Option<H::Val>> {
    let (align, code) = (spec / 8, u8::try_from(spec % 8).expect("below eight"));
    let bits = heap.k_element_bits(code, fill).map_err(Err)?;
    let block = heap.k_arena_block(execution, arena)?;
    let Some(first) = block.reserve_pool(align, code, elements, slots) else {
        return Ok(None);
    };
    for index in first..first + slots {
        let buffer = block.buffer(index).expect("reserved slot");
        for i in 0..elements {
            block.store(buffer, i, bits).expect("in bounds");
        }
    }
    let handles = (first..first + slots)
        .map(|index| heap.k_buffer_handle(execution, arena, index))
        .collect::<Result<Vec<_>, _>>()
        .map_err(Err)?;
    heap.k_construct_tuple(handles).map(Some).map_err(Err)
}

/// The first slot of `pool`: its arena's id and its index.
fn first<H: ArenaBlockHeap>(heap: &mut H, pool: &H::Val) -> Result<(H::Val, H::Id, usize), Error> {
    let slot = heap.k_project(pool, 0)?;
    let (arena, _, index) = heap.k_view_place(&slot)?;
    Ok((slot, arena, index))
}

fn not_a_pool() -> Result<DefectSpec, Error> {
    Err(Error::ExpectedArenaView)
}

/// The number of free slots.
pub fn free<H: ArenaBlockHeap>(heap: &mut H, execution: usize, pool: &H::Val) -> Outcome<H::Val> {
    let (slot, _, index) = first(heap, pool).map_err(Err)?;
    let free = heap.k_buffer_block(execution, &slot)?.0.pool_free(index);
    heap.k_drop(slot).map_err(Err)?;
    Ok(H::Val::from_int(count(free.ok_or_else(not_a_pool)?)))
}

/// A free slot leased to `owner`, or `None` when every slot is leased.
pub fn acquire<H: ArenaBlockHeap>(
    heap: &mut H,
    execution: usize,
    owners: &mut [OwnerState<H::Val, H::Cause, H::Id>],
    owner: usize,
    pool: &H::Val,
    zeroed: bool,
) -> Outcome<H::Val> {
    if owners[owner].is_closed() {
        return Err(Ok(DefectSpec::arena_owner_closed()));
    }
    let (slot, arena, index) = first(heap, pool).map_err(Err)?;
    let (block, _) = heap.k_buffer_block(execution, &slot)?;
    let taken = if zeroed {
        block.pool_acquire_zeroed(index, owner)
    } else {
        block.pool_acquire(index, owner)
    };
    let lease = match taken.ok_or_else(not_a_pool)? {
        Some(at) => Some(heap.k_project(pool, at - index).map_err(Err)?),
        None => None,
    };
    let pools = &mut owners[owner].pools;
    if lease.is_some() && !pools.iter().any(|&(a, i, _)| a == arena && i == index) {
        pools.push((arena, index, slot));
    } else {
        heap.k_drop(slot).map_err(Err)?;
    }
    heap.k_construct_option(lease).map_err(Err)
}

/// Returns a leased slot to its pool.
pub fn release<H: ArenaBlockHeap>(
    heap: &mut H,
    execution: usize,
    lease: &H::Val,
) -> Outcome<H::Val> {
    let (_, _, index) = heap.k_view_place(lease).map_err(Err)?;
    if heap.k_buffer_block(execution, lease)?.0.pool_release(index) {
        Ok(H::Val::unit())
    } else {
        Err(Ok(DefectSpec::custom("the lease is not held")))
    }
}

/// Returns the slots `owner` still holds in the pool whose first slot is
/// `slot`. A pool whose arena closed first has nothing to return.
pub fn reclaim<H: ArenaBlockHeap>(heap: &mut H, slot: &H::Val, owner: usize) -> Result<(), Error> {
    let (_, execution, index) = heap.k_view_place(slot)?;
    match heap.k_buffer_block(execution, slot) {
        Ok((block, _)) => {
            block.pool_reclaim(index, owner);
            Ok(())
        }
        Err(Ok(_)) => Ok(()),
        Err(Err(e)) => Err(e),
    }
}
