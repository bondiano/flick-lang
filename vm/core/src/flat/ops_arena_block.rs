//! Budgeted arenas on the flat heap: one block reserved at creation pays for
//! every request, and the slot table has room for each one.

use super::cold::ColdObject;
use super::heap::{FlatHeap, FlatId};
use super::layout::{OBJ_ARENA, word0_kind, word1_aux_id};
use super::val::FlatVal;
use crate::arena_block::ArenaBlock;
use crate::causes::DefectSpec;
use crate::heap::{Error, Heap};

impl FlatHeap {
    /// A budgeted arena of `execution` as `(id, handle, root)`, or `None` with
    /// nothing allocated when its block would exceed the byte limit or the
    /// allocator refuses.
    pub fn place_arena(
        &mut self,
        execution: usize,
        budget: usize,
    ) -> Option<(FlatId, FlatVal, FlatVal)> {
        let charge = Heap::placed_arena_bytes(budget);
        if self
            .byte_limit
            .is_some_and(|cap| self.live_bytes.saturating_add(charge) > cap)
        {
            return None;
        }
        let block = ArenaBlock::reserve(budget)?;
        let (id, root) = self.alloc_placed_arena(execution, Some(Box::new(block)));
        let handle = self.dup(root).expect("dup arena");
        Some((id, handle, root))
    }

    /// The block and slots of a budgeted arena while it is open.
    pub fn arena_block_mut(
        &mut self,
        execution: usize,
        arena_val: FlatVal,
    ) -> Result<(&mut ArenaBlock, &mut Vec<FlatVal>), Result<DefectSpec, Error>> {
        let id = FlatId::from_ptr_val(arena_val).ok_or(Err(Error::ExpectedArena))?;
        let ptr = self
            .check_id(id)
            .map_err(|_| Ok(DefectSpec::arena_closed()))?;
        if word0_kind(self.word0(ptr)) != OBJ_ARENA {
            return Err(Err(Error::ExpectedArena));
        }
        match self.cold_get_mut(word1_aux_id(self.word1(ptr))) {
            Some(ColdObject::Arena {
                execution: owner,
                contents,
                block: Some(block),
            }) => {
                if *owner != execution {
                    return Err(Err(Error::ForeignArena));
                }
                Ok((block, contents))
            }
            Some(ColdObject::Arena { .. }) => Err(Err(Error::ExpectedArena)),
            _ => Err(Ok(DefectSpec::arena_closed())),
        }
    }
}
