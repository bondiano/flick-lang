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
        let slots = contents.capacity() * size_of::<Value>();
        let block = block.counted(&mut self.reserved, slots);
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

    /// Drops the block of an arena that closes. One a host operation works
    /// with stays, still charged to the heap, until that ends.
    pub fn close_block(&mut self, arena: ObjectId, block: Option<Box<ArenaBlock>>) {
        if let Some(block) = block.filter(|block| block.in_flight()) {
            self.live_bytes = self.live_bytes.saturating_add(block.reserved_bytes());
            self.closed_blocks.push((arena, block));
        }
    }

    /// Starts a host operation on the slot of `lease`, as
    /// [`ArenaBlock::pool_hand_over`] does.
    pub fn hand_over_lease(&mut self, lease: &ArenaView) -> Option<(u64, Vec<u8>)> {
        let (block, _) = self.arena_block_mut(lease.arena.execution, &lease.arena).ok()?;
        block.pool_hand_over(lease.index)
    }

    /// Whether host operation `generation` still works with the slot of `lease`.
    #[must_use]
    pub fn lease_in_flight(&mut self, lease: &ArenaView, generation: u64) -> bool {
        self.arena_block_mut(lease.arena.execution, &lease.arena)
            .is_ok_and(|(block, _)| block.flight(lease.index) == Some(generation))
    }

    /// Ends host operation `generation` on the slot of `lease`, as
    /// [`ArenaBlock::pool_complete`] does, also after the arena closed.
    pub fn complete_lease(&mut self, lease: &ArenaView, generation: u64, received: &[u8]) -> bool {
        if let Ok((block, _)) = self.arena_block_mut(lease.arena.execution, &lease.arena) {
            return block.pool_complete(lease.index, generation, received);
        }
        let mut closed = self.closed_blocks.iter();
        let Some(at) = closed.position(|(arena, _)| *arena == lease.arena.id) else {
            return false;
        };
        let block = &mut self.closed_blocks[at].1;
        let ended = block.pool_complete(lease.index, generation, received);
        if !block.in_flight() {
            let (_, block) = self.closed_blocks.swap_remove(at);
            self.live_bytes = self.live_bytes.saturating_sub(block.reserved_bytes());
        }
        ended
    }

    /// What the storage takes now.
    fn storage_now(&self) -> StorageBytes {
        StorageBytes {
            objects: self.objects.capacity() * size_of::<Slot>(),
            metadata: self.free_list.capacity() * size_of::<usize>(),
            backing: Reserved::now(&self.reserved),
            machine: None,
        }
    }

    /// The most each part of the storage took: of this heap, and of the
    /// machines that ran on it.
    #[must_use]
    pub fn storage(&self) -> StorageBytes {
        self.storage.most(StorageBytes {
            backing: Reserved::most(&self.reserved),
            ..self.storage_now()
        })
    }
}
