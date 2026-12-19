// Budgeted arenas: one block reserved at creation pays for every request,
// and the slot table has room for every request the block can pay for.

impl Heap {
    /// The bytes a budgeted arena of `budget` charges to the heap's limit.
    #[must_use]
    pub const fn placed_arena_bytes(budget: usize) -> usize {
        OBJECT_HEADER_BYTES
            + ArenaBlock::reserved_bytes_for(budget)
            + ArenaBlock::max_requests(budget) * VALUE_SLOT_BYTES
    }

    /// A budgeted arena of `execution`, or `None` with nothing allocated when
    /// its block would exceed the heap's byte limit or the allocator refuses.
    pub fn alloc_placed_arena(
        &mut self,
        execution: usize,
        budget: usize,
    ) -> Option<(ObjectId, Value, Value)> {
        if self.would_exceed_byte_limit(Self::placed_arena_bytes(budget)) {
            return None;
        }
        let block = ArenaBlock::reserve(budget)?;
        let mut contents = Vec::new();
        contents
            .try_reserve_exact(ArenaBlock::max_requests(budget))
            .ok()?;
        let root = self.allocate(Data::Arena {
            execution,
            contents,
            block: Some(Box::new(block)),
        });
        let id = root.object_id().expect("arena id");
        Some((id, Value::Arena(ArenaHandle::from_raw(id, execution)), root))
    }

    /// The block and slots of a budgeted arena while it is open.
    pub fn arena_block_mut<'a>(
        &'a mut self,
        execution: usize,
        arena: &ArenaHandle,
    ) -> Result<(&'a mut ArenaBlock, &'a mut Vec<Value>), Error> {
        if arena.execution != execution || arena.id.heap != self.identity {
            return Err(Error::ForeignArena);
        }
        let slot = self
            .objects
            .get_mut(arena.id.index)
            .ok_or(Error::InvalidObject(arena.id))?;
        if slot.generation != arena.id.generation {
            return Err(Error::ClosedArena);
        }
        let object = slot.object.as_mut().ok_or(Error::ClosedArena)?;
        let Data::Arena {
            execution: owner,
            contents,
            block: Some(block),
        } = &mut object.data
        else {
            return Err(Error::ExpectedArena);
        };
        if *owner != execution {
            return Err(Error::ForeignArena);
        }
        Ok((block, contents))
    }
}
