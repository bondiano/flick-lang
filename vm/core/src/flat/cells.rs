//! Cells: one slot with the contents, and the execution that owns the cell in
//! the header. Native code uses the words after the slot, and
//! `super::native_cells` says how.

#![expect(
    clippy::cast_possible_truncation,
    reason = "execution ID fits u32 FlatHeap header aux field"
)]

use super::heap::{FlatHeap, FlatId};
use super::layout::{
    CELL_NEXT, CELL_WORDS, HEADER_WORDS, OBJ_CELL, pack_word1, word0_kind, word1_aux_id,
};
use super::val::FlatVal;
use crate::heap::Error;

/// Stands in the header of a cell that was closed, where no execution matches.
const CLOSED: u32 = u32::MAX;

impl FlatHeap {
    pub fn alloc_cell(&mut self, execution: usize, val: FlatVal) -> (FlatId, FlatVal) {
        let cell = self.alloc_slot_cell(OBJ_CELL, execution as u32, val);
        self.stats.cells_allocated += 1;
        (FlatId::from_ptr_val(cell).expect("cell id"), cell)
    }

    /// The cell of a `Ref` or a variable, by its `kind`.
    pub(super) fn alloc_slot_cell(&mut self, kind: u8, execution: u32, val: FlatVal) -> FlatVal {
        let cell = self.alloc_inline_header(kind, 0, 1, execution, CELL_WORDS, 0);
        let ptr = cell.ptr_word_idx().expect("a cell") as usize;
        self.words[ptr + HEADER_WORDS] = val.raw();
        self.words[ptr + CELL_NEXT] = 0;
        cell
    }

    /// A cell of no execution, as one that was closed.
    pub fn alloc_closed_cell(&mut self) -> FlatVal {
        self.alloc_cell(CLOSED as usize, FlatVal::UNIT).1
    }

    pub fn cell_allocate(&mut self, execution: usize, contents: FlatVal) -> (FlatVal, FlatVal) {
        let (_, cell_val) = self.alloc_cell(execution, contents);
        let handle = self.dup(cell_val).expect("dup cell");
        (handle, cell_val)
    }

    /// What the cell at `ptr` holds and the execution it belongs to; `None`
    /// when it is closed.
    #[must_use]
    pub fn cell_contents(&self, ptr: u32) -> Option<(usize, FlatVal)> {
        debug_assert_eq!(word0_kind(self.word0(ptr)), OBJ_CELL);
        let execution = word1_aux_id(self.word1(ptr));
        (execution != CLOSED).then(|| (execution as usize, self.slot(ptr, 0)))
    }

    /// The cell `id` names when `execution` may use it.
    fn open_cell(&self, execution: usize, id: FlatId) -> Result<(u32, FlatVal), Error> {
        let ptr = self.check_id(id)?;
        if word0_kind(self.word0(ptr)) != OBJ_CELL {
            return Err(Error::ExpectedCell);
        }
        match self.cell_contents(ptr) {
            Some((owner, contents)) if owner == execution => Ok((ptr, contents)),
            Some(_) => Err(Error::ForeignCell),
            None => Err(Error::ClosedCell),
        }
    }

    pub fn cell_read(&mut self, execution: usize, id: FlatId) -> Result<FlatVal, Error> {
        let (_, contents) = self.open_cell(execution, id)?;
        self.dup(contents)
    }

    pub fn cell_read_val(&mut self, execution: usize, cell: FlatVal) -> Result<FlatVal, Error> {
        let id = FlatId::from_ptr_val(cell).ok_or(Error::ExpectedCell)?;
        self.cell_read(execution, id)
    }

    pub fn cell_write(
        &mut self,
        execution: usize,
        id: FlatId,
        new_val: FlatVal,
    ) -> Result<(), Error> {
        let old = self.cell_replace(execution, id, new_val)?;
        self.drop_val(old)
    }

    pub fn cell_write_val(
        &mut self,
        execution: usize,
        cell: FlatVal,
        replacement: FlatVal,
    ) -> Result<FlatVal, Error> {
        let id = FlatId::from_ptr_val(cell).ok_or(Error::ExpectedCell)?;
        self.cell_replace(execution, id, replacement)
    }

    /// Puts `new_val` into the cell and returns what it held.
    fn cell_replace(
        &mut self,
        execution: usize,
        id: FlatId,
        new_val: FlatVal,
    ) -> Result<FlatVal, Error> {
        match self.open_cell(execution, id) {
            Ok((ptr, old)) => {
                self.set_slot(ptr, 0, new_val);
                Ok(old)
            }
            Err(err) => {
                self.drop_val(new_val)?;
                Err(err)
            }
        }
    }

    pub fn cell_same(&self, execution: usize, l: FlatVal, r: FlatVal) -> Result<bool, Error> {
        let lid = FlatId::from_ptr_val(l).ok_or(Error::ExpectedCell)?;
        let rid = FlatId::from_ptr_val(r).ok_or(Error::ExpectedCell)?;
        self.open_cell(execution, lid)?;
        self.open_cell(execution, rid)?;
        Ok(lid == rid)
    }

    /// Closes the cell at `ptr` and returns what it held, `None` when it was
    /// closed before.
    pub(super) fn close_cell(&mut self, ptr: u32) -> Option<FlatVal> {
        let (_, contents) = self.cell_contents(ptr)?;
        self.set_slot(ptr, 0, FlatVal::UNIT);
        self.words[ptr as usize + 1] = pack_word1(CLOSED, CELL_WORDS as u16, 0);
        Some(contents)
    }
}
