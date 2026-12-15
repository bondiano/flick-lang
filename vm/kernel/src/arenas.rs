//! Shared `Ref` cell and `Arena` allocation/mutation helpers across Reference
//! and Engine VMs.

use flick_vm_core::{DefectSpec, Error};

use crate::kernel_heap::KernelHeap;
use crate::scopes::OwnerState;

/// Allocates a new `Arena` bound to `current_owner`, returning either
/// `Ok(handle)` or `Err(DefectSpec::arena_owner_closed())`.
pub fn arena_make<H: KernelHeap>(
    heap: &mut H,
    execution: usize,
    owners: &mut [OwnerState<H::Val, H::Cause, H::Id>],
    current_owner: usize,
) -> Result<H::Val, DefectSpec> {
    if owners[current_owner].is_closed() {
        return Err(DefectSpec::arena_owner_closed());
    }
    let (_id, handle, root) = heap.k_alloc_arena(execution);
    owners[current_owner].arenas.push(root);
    Ok(handle)
}

/// Pushes `contents_val` into an arena, returning either `Ok(arena_view)`
/// or `Err(Ok(defect))` on closed arena / `Err(Err(error))` on VM error.
pub fn arena_alloc<H: KernelHeap>(
    heap: &mut H,
    execution: usize,
    arena_val: &H::Val,
    contents_val: H::Val,
) -> Result<H::Val, Result<DefectSpec, Error>> {
    heap.k_arena_push(execution, arena_val, contents_val)
}

/// Duplicates the slot pointed to by `view_val`, distinguishing closed-arena
/// language defects from fatal VM errors.
pub fn arena_get<H: KernelHeap>(
    heap: &mut H,
    execution: usize,
    view_val: &H::Val,
) -> Result<H::Val, Result<DefectSpec, Error>> {
    heap.k_arena_get(execution, view_val)
}

/// Allocates a mutable `Cell` tracked in `cells`, returning its handle.
pub fn ref_make<H: KernelHeap>(
    heap: &mut H,
    execution: usize,
    cells: &mut Vec<H::Val>,
    contents: H::Val,
) -> H::Val {
    let (handle, root) = heap.k_alloc_cell(execution, contents);
    cells.push(root);
    handle
}

/// Duplicates the current contents of a mutable `Ref` cell.
pub fn ref_get<H: KernelHeap>(
    heap: &mut H,
    execution: usize,
    cell_val: &H::Val,
) -> Result<H::Val, Error> {
    heap.k_cell_read(execution, cell_val)
}

/// Replaces a `Ref` cell's value, returning the old value to be dropped.
pub fn ref_set<H: KernelHeap>(
    heap: &mut H,
    execution: usize,
    cell_val: &H::Val,
    replacement: H::Val,
) -> Result<H::Val, Error> {
    heap.k_cell_write(execution, cell_val, replacement)
}

/// Compares two validated `Ref` cells for identity equality.
pub fn ref_same<H: KernelHeap>(
    heap: &H,
    execution: usize,
    left: &H::Val,
    right: &H::Val,
) -> Result<bool, Error> {
    heap.k_cell_same(execution, left, right)
}

/// Validates the `$tuple(result, replacement)` returned by `Ref.modify`,
/// swaps `replacement` into `cell`, drops the pair and previous cell value,
/// and returns `result`.
pub fn apply_modify_pair<H: KernelHeap>(
    heap: &mut H,
    execution: usize,
    cell_id: H::Id,
    pair_val: H::Val,
) -> Result<H::Val, Error> {
    heap.k_apply_modify_pair(execution, cell_id, pair_val)
}
