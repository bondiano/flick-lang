//! Shared `Ref` cell and `Arena` allocation/mutation helpers across Reference
//! and Engine VMs.

use std::mem;

use flick_vm_core::{
    ArenaHandle, ArenaView, CellHandle, Data, DefectSpec, Error, Heap, Value, tagged_boundary,
};

use crate::scopes::OwnerState;

/// Allocates a new `Data::Arena` bound to `current_owner`, returning either
/// `Ok(Value::Arena(...))` or `Err(DefectSpec::arena_owner_closed())`.
pub fn arena_make<V>(
    heap: &mut Heap,
    execution: usize,
    owners: &mut [OwnerState<V>],
    current_owner: usize,
) -> Result<Value, DefectSpec> {
    if owners[current_owner].is_closed() {
        return Err(DefectSpec::arena_owner_closed());
    }
    let root = heap.allocate(Data::Arena {
        execution,
        contents: Vec::new(),
    });
    let id = root.object_id().expect("arena allocation");
    owners[current_owner].arenas.push(root);
    Ok(Value::Arena(ArenaHandle::from_raw(id, execution)))
}

/// Pushes `contents_val` into an arena, returning either `Ok(Value::ArenaView)`
/// or `Err(Ok(defect))` on closed arena / `Err(Err(error))` on VM error.
pub fn arena_alloc(
    heap: &mut Heap,
    execution: usize,
    arena_val: &Value,
    contents_val: Value,
) -> Result<Value, Result<DefectSpec, Error>> {
    let Value::Arena(arena) = arena_val else {
        let _ = heap.drop_value(contents_val);
        return Err(Err(Error::ExpectedArena));
    };
    let handle = ArenaHandle::from_raw(arena.id(), arena.execution());
    let contents = match heap.arena_contents_mut(execution, &handle) {
        Ok(contents) => contents,
        Err(Error::ClosedArena) => {
            let _ = heap.drop_value(contents_val);
            return Err(Ok(DefectSpec::arena_closed()));
        }
        Err(err) => {
            let _ = heap.drop_value(contents_val);
            return Err(Err(err));
        }
    };
    let index = contents.len();
    contents.push(contents_val);
    Ok(Value::ArenaView(ArenaView::from_raw(handle, index)))
}

/// Duplicates the slot pointed to by `view_val`, distinguishing closed-arena
/// language defects from fatal VM errors.
pub fn arena_get(
    heap: &mut Heap,
    execution: usize,
    view_val: &Value,
) -> Result<Value, Result<DefectSpec, Error>> {
    let Value::ArenaView(view) = view_val else {
        return Err(Err(Error::ExpectedArenaView));
    };
    let contents = match heap.arena_contents(execution, view.arena()) {
        Ok(contents) => contents,
        Err(Error::ClosedArena) => return Err(Ok(DefectSpec::arena_closed())),
        Err(err) => return Err(Err(err)),
    };
    let current = contents
        .get(view.index())
        .ok_or_else(|| Err(Error::MissingArenaSlot(view.index())))?
        .representation();
    heap.dup(&current).map_err(Err)
}

/// Allocates a mutable `Data::Cell` tracked in `cells`, returning `Value::Cell`.
pub fn ref_make(
    heap: &mut Heap,
    execution: usize,
    cells: &mut Vec<Value>,
    contents: Value,
) -> Value {
    let root = heap.allocate(Data::Cell {
        execution,
        contents: Some(contents),
    });
    let id = root.object_id().expect("allocated cell root");
    cells.push(root);
    Value::Cell(CellHandle::from_raw(id, execution))
}

/// Duplicates the current contents of a mutable `Ref` cell.
pub fn ref_get(heap: &mut Heap, execution: usize, cell_val: &Value) -> Result<Value, Error> {
    let Value::Cell(handle) = cell_val else {
        return Err(Error::ExpectedCell);
    };
    let current = heap.cell_contents(execution, handle)?.representation();
    heap.dup(&current)
}

/// Replaces a `Ref` cell's value, returning the old value to be dropped.
pub fn ref_set(
    heap: &mut Heap,
    execution: usize,
    cell_val: &Value,
    replacement: Value,
) -> Result<Value, Error> {
    let Value::Cell(handle) = cell_val else {
        let _ = heap.drop_value(replacement);
        return Err(Error::ExpectedCell);
    };
    let handle = CellHandle::from_raw(handle.id(), handle.execution());
    let contents = heap.cell_contents_mut(execution, &handle)?;
    Ok(mem::replace(contents, replacement))
}

/// Compares two validated `Ref` cells for identity equality.
pub fn ref_same(heap: &Heap, execution: usize, left: &Value, right: &Value) -> Result<bool, Error> {
    let (Value::Cell(l), Value::Cell(r)) = (left, right) else {
        return Err(Error::ExpectedCell);
    };
    heap.cell_contents(execution, l)?;
    heap.cell_contents(execution, r)?;
    Ok(l == r)
}

/// Validates the `$tuple(result, replacement)` returned by `Ref.modify`,
/// swaps `replacement` into `cell`, drops the pair and previous cell value,
/// and returns `result`.
pub fn apply_modify_pair(
    heap: &mut Heap,
    execution: usize,
    cell: &CellHandle,
    pair_val: Value,
) -> Result<Value, Error> {
    let Value::Object(token) = &pair_val else {
        let _ = heap.drop_value(pair_val);
        return Err(Error::ExpectedModifyPair);
    };
    let (is_valid, tag_check) = match heap.object(token.id()) {
        Ok(obj) => match &obj.data {
            Data::Tagged {
                tag,
                ordinary_fields,
                fields,
                ..
            } => {
                if let Err(err) = tagged_boundary(tag, *ordinary_fields, fields.len()) {
                    let _ = heap.drop_value(pair_val);
                    return Err(err);
                }
                (
                    true,
                    tag == "$tuple" && *ordinary_fields == 2 && fields.len() == 2,
                )
            }
            _ => (false, false),
        },
        Err(err) => {
            let _ = heap.drop_value(pair_val);
            return Err(err);
        }
    };
    if !is_valid || !tag_check {
        let _ = heap.drop_value(pair_val);
        return Err(Error::ExpectedModifyPair);
    }
    let result = match heap.project(&pair_val, 0) {
        Ok(v) => v,
        Err(err) => {
            let _ = heap.drop_value(pair_val);
            return Err(err);
        }
    };
    let replacement = match heap.project(&pair_val, 1) {
        Ok(v) => v,
        Err(err) => {
            let _ = heap.drop_values(vec![result, pair_val]);
            return Err(err);
        }
    };
    let old = match heap.cell_contents_mut(execution, cell) {
        Ok(contents) => mem::replace(contents, replacement),
        Err(err) => {
            let _ = heap.drop_values(vec![result, replacement, pair_val]);
            return Err(err);
        }
    };
    heap.drop_values(vec![old, pair_val])?;
    Ok(result)
}
