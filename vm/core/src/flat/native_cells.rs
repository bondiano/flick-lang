//! Writes of native code to the cells that were there before its call.
//!
//! The first write to such a cell keeps what the cell held in the cell itself
//! and links the cell to the one written before. Undoing the call puts the
//! contents back. Until the end of the call nothing drops them, so they may be
//! borrowed like everything else that is older than the call.

#![expect(
    clippy::cast_possible_truncation,
    reason = "addresses in the heap have 32 bits"
)]

use std::iter;

use super::heap::FlatHeap;
use super::layout::{CELL_BEFORE, CELL_NEXT, HEADER_WORDS};
use super::native_objects::state;
use super::val::FlatVal;

/// Ends the list of written cells. No object has this address.
pub const NO_CELL: u64 = 1;

/// What native code leaves in a cell between giving the contents away and
/// writing the next ones.
pub const TAKEN: FlatVal = FlatVal::INITIALIZING;

impl FlatHeap {
    /// The words of the cells the running call wrote to, the last one first.
    pub(super) fn written_cells(&self) -> impl Iterator<Item = usize> {
        let cell = |next: u64| (next != NO_CELL).then_some(next as usize / 8);
        iter::successors(
            cell(self.words[self.native.state + state::WRITTEN]),
            move |&written| cell(self.words[written + CELL_NEXT]),
        )
    }

    /// Whether an error left a written cell without contents. The call cannot
    /// end like that.
    #[must_use]
    pub fn has_taken_cell(&self) -> bool {
        (self.written_cells()).any(|cell| self.words[cell + HEADER_WORDS] == TAKEN.raw())
    }

    /// Undoes every write to an older cell.
    pub(super) fn restore_cells(&mut self) {
        for cell in self.written_cells().collect::<Vec<_>>() {
            self.words[cell + HEADER_WORDS] = self.words[cell + CELL_BEFORE];
            self.words[cell + CELL_NEXT] = 0;
        }
        self.words[self.native.state + state::WRITTEN] = NO_CELL;
    }

    /// Forgets that `cells` were written and returns what they held before.
    pub(super) fn keep_cells(&mut self, cells: &[usize]) -> Vec<FlatVal> {
        self.words[self.native.state + state::WRITTEN] = NO_CELL;
        let mut before = Vec::with_capacity(cells.len());
        for &cell in cells {
            before.push(FlatVal::from_raw(self.words[cell + CELL_BEFORE]));
            self.words[cell + CELL_NEXT] = 0;
        }
        before
    }
}

#[cfg(test)]
#[path = "native_cells_tests.rs"]
mod tests;
