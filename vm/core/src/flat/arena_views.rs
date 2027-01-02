//! Handles to one arena of one execution, which are values but not objects.

use super::heap::{FlatHeap, FlatId};
use super::val::FlatVal;
use crate::heap::Error;

#[derive(Clone, Debug)]
pub struct FlatArenaView {
    pub arena: FlatId,
    pub execution: usize,
    pub index: usize,
    pub closed: bool,
}

impl FlatHeap {
    pub fn alloc_arena_view(&mut self, arena: FlatId, execution: usize, index: usize) -> FlatVal {
        let idx = u32::try_from(self.arena_views.len()).expect("arena_view overflow");
        self.arena_views.push(FlatArenaView {
            arena,
            execution,
            index,
            closed: false,
        });
        FlatVal::arena_view_idx(idx)
    }

    pub fn get_arena_view(&self, val: FlatVal) -> Result<&FlatArenaView, Error> {
        let idx = val.as_arena_view_idx().ok_or(Error::ExpectedArena)?;
        self.arena_views
            .get(idx as usize)
            .ok_or(Error::ForeignArena)
    }
}
