//! Pools of equal buffers in a block. One request reserves a slot record for
//! the pool and a buffer for each slot, or nothing. A slot is lent to one
//! holder at a time. Ordinary leases retain the elements between holders.
//! A host operation keeps the slot it works with until it ends, also when the
//! lease goes back before that.

use std::ops::Range;

use super::{ArenaBlock, BufferDesc, Flight, Role, SLOT_BYTES, WIDTHS};

impl ArenaBlock {
    /// Reserves `slots` buffers of `count` elements of `code`, each at a
    /// multiple of `align`, after a slot record for the pool. Returns the
    /// index of the first slot, or `None` with nothing changed. The elements
    /// are zero until written.
    pub fn reserve_pool(
        &mut self,
        align: usize,
        code: u8,
        count: usize,
        slots: usize,
    ) -> Option<usize> {
        let width = *WIDTHS.get(usize::from(code))?;
        if slots == 0 || align < width || !align.is_power_of_two() {
            return None;
        }
        let payload = count.checked_mul(width)?;
        let (mut at, mut cost) = (self.offset, SLOT_BYTES);
        for _ in 0..slots {
            let step = (align - at % align) % align + payload;
            at = at.checked_add(step)?;
            cost = cost.checked_add(step + SLOT_BYTES)?;
        }
        if cost > self.remaining() {
            return None;
        }
        self.requests += 1;
        let first = self.buffers.len();
        for k in 0..slots {
            let index = self
                .reserve_buffer(align, code, count)
                .expect("the pool was checked to fit");
            self.buffers[index].role = if k == 0 { Role::First } else { Role::Next };
        }
        Some(first)
    }

    /// The slots of the pool whose first slot is `first`, or `None` when
    /// `first` is no pool's first slot.
    fn pool_slots(&self, first: usize) -> Option<Range<usize>> {
        if self.buffers.get(first)?.role != Role::First {
            return None;
        }
        let later = self.buffers[first + 1..]
            .iter()
            .take_while(|b| b.role == Role::Next)
            .count();
        Some(first..first + 1 + later)
    }

    /// The number of free slots of the pool from `first`.
    #[must_use]
    pub fn pool_free(&self, first: usize) -> Option<usize> {
        let slots = self.pool_slots(first)?;
        Some(slots.filter(|&i| self.is_free(i)).count())
    }

    fn is_free(&self, index: usize) -> bool {
        self.buffers[index].holder == 0 && self.flight(index).is_none()
    }

    /// The generation of the host operation that works with slot `index`.
    #[must_use]
    pub fn flight(&self, index: usize) -> Option<u64> {
        let mut flights = self.flights.iter();
        flights.find(|f| f.slot == index).map(|f| f.generation)
    }

    /// Lends the first free slot of the pool from `first` to `holder` and
    /// returns its index, or `Some(None)` when every slot is lent.
    pub fn pool_acquire(&mut self, first: usize, holder: usize) -> Option<Option<usize>> {
        let slots = self.pool_slots(first)?;
        let mark = u32::try_from(holder + 1).expect("owner indices fit u32");
        let free = slots.clone().find(|&i| self.is_free(i));
        if let Some(i) = free {
            self.buffers[i].holder = mark;
        }
        Some(free)
    }

    /// Clears the slot before lending it and again before it becomes free.
    pub fn pool_acquire_zeroed(&mut self, first: usize, holder: usize) -> Option<Option<usize>> {
        let taken = self.pool_acquire(first, holder)?;
        if let Some(index) = taken {
            self.zero_slot(index);
            self.buffers[index].zero_on_return = true;
        }
        Some(taken)
    }

    fn zero_slot(&mut self, index: usize) {
        let slot = self.buffers[index];
        for i in 0..slot.count {
            self.store(slot, i, 0).expect("in bounds");
        }
    }

    /// Returns slot `index` to its pool; `false` when it is no lent slot. One
    /// a host operation works with is free only when that ends.
    pub fn pool_release(&mut self, index: usize) -> bool {
        let Some(slot) = self.buffers.get(index) else {
            return false;
        };
        if slot.role == Role::Plain || slot.holder == 0 {
            return false;
        }
        if slot.zero_on_return {
            self.zero_slot(index);
            self.buffers[index].zero_on_return = false;
        }
        self.buffers[index].holder = 0;
        true
    }

    /// Lets a host operation work with lent slot `index`: its generation and
    /// the bytes of the slot, or `None` when the slot is not lent or an
    /// operation works with it already.
    pub fn pool_hand_over(&mut self, index: usize) -> Option<(u64, Vec<u8>)> {
        self.pool_holder(index)?;
        if self.flight(index).is_some() {
            return None;
        }
        let slot = self.buffers[index];
        let bytes = slot.start..slot.start + slot.count * slot.width();
        self.generation += 1;
        self.flights.push(Flight {
            slot: index,
            generation: self.generation,
        });
        let bytes = bytes.map(|at| self.byte(at).to_le_bytes()[0]);
        Some((self.generation, bytes.collect()))
    }

    /// Whether a host operation works with any slot.
    #[must_use]
    pub const fn in_flight(&self) -> bool {
        !self.flights.is_empty()
    }

    /// Ends operation `generation` on slot `index`, which wrote `received` to
    /// the start of the slot. Nobody reads these bytes when the lease went back
    /// before, so they are dropped. `false`, with nothing changed, when no such
    /// operation goes on.
    pub fn pool_complete(&mut self, index: usize, generation: u64, received: &[u8]) -> bool {
        let mut flights = self.flights.iter();
        let ended = flights.position(|f| f.slot == index && f.generation == generation);
        let Some(at) = ended else {
            return false;
        };
        self.flights.swap_remove(at);
        if self.pool_holder(index).is_some() {
            let slot = self.buffers[index];
            let bytes = BufferDesc {
                count: slot.count * slot.width(),
                code: 0,
                ..slot
            };
            for (i, byte) in received.iter().enumerate() {
                self.store(bytes, i, u64::from(*byte));
            }
        }
        true
    }

    /// Returns every slot of the pool from `first` that `holder` still holds.
    pub fn pool_reclaim(&mut self, first: usize, holder: usize) {
        let Some(slots) = self.pool_slots(first) else {
            return;
        };
        let mark = u32::try_from(holder + 1).expect("owner indices fit u32");
        for index in slots {
            if self.buffers[index].holder == mark {
                self.pool_release(index);
            }
        }
    }

    /// The holder of slot `index` while it is lent.
    #[must_use]
    pub fn pool_holder(&self, index: usize) -> Option<usize> {
        let BufferDesc { holder, .. } = *self.buffers.get(index)?;
        usize::try_from(holder).ok()?.checked_sub(1)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{ArenaBlock, SLOT_BYTES};

    #[test]
    fn a_pool_is_one_request_that_fits_whole_or_changes_nothing() {
        // a record for the pool, then two slots of three bytes and a record each
        let cost = SLOT_BYTES + 2 * (3 + SLOT_BYTES);
        let mut short = ArenaBlock::reserve(cost - 1).expect("reserved");
        let before = short.clone();
        assert_eq!(short.reserve_pool(1, 0, 3, 2), None);
        assert_eq!(short, before);
        let mut block = ArenaBlock::reserve(cost).expect("reserved");
        let first = block.reserve_pool(1, 0, 3, 2).expect("fits");
        assert_eq!(block.remaining(), 0);
        assert_eq!(block.pool_free(first), Some(2));
        assert_eq!(block.reserve_pool(1, 0, 3, 0), None);
    }

    #[test]
    fn a_zeroed_lease_clears_only_its_payload_on_acquire_release_and_reclaim() {
        // The middle slot spans two words and shares one with each neighbor.
        let mut block = ArenaBlock::reserve(128).expect("reserved");
        let first = block.reserve_pool(2, 1, 3, 3).expect("fits");
        let remaining = block.remaining();
        let [left, middle, right] =
            [first, first + 1, first + 2].map(|i| block.buffer(i).expect("slot"));
        for slot in [left, middle, right] {
            for i in 0..3 {
                block.store(slot, i, 0xabcd).expect("in bounds");
            }
        }
        assert_eq!(block.pool_acquire(first, 1), Some(Some(first)));
        assert_eq!(block.pool_acquire_zeroed(first, 2), Some(Some(first + 1)));
        assert_eq!(block.pool_acquire(first, 2), Some(Some(first + 2)));
        for i in 0..3 {
            assert_eq!(block.load(middle, i), Some(0));
            block.store(middle, i, 0xffff).expect("in bounds");
        }
        assert_eq!(block.pool_acquire_zeroed(first, 3), Some(None));
        assert_eq!(block.load(middle, 0), Some(0xffff));
        assert!(block.pool_release(first + 1));
        for i in 0..3 {
            assert_eq!(block.load(middle, i), Some(0));
        }
        assert_eq!(block.pool_acquire_zeroed(first, 2), Some(Some(first + 1)));
        block.store(middle, 2, 0x1234).expect("in bounds");
        block.pool_reclaim(first, 2);
        assert_eq!(block.pool_free(first), Some(2));
        assert_eq!(block.pool_holder(first), Some(1));
        for i in 0..3 {
            assert_eq!(block.load(left, i), Some(0xabcd));
            assert_eq!(block.load(middle, i), Some(0));
            assert_eq!(block.load(right, i), Some(0xabcd));
        }
        // A later ordinary lease of the same slot keeps its original semantics.
        assert_eq!(block.pool_acquire(first, 3), Some(Some(first + 1)));
        block.store(middle, 0, 0x4321).expect("in bounds");
        assert!(block.pool_release(first + 1));
        assert_eq!(block.load(middle, 0), Some(0x4321));
        assert_eq!(block.remaining(), remaining);
    }

    #[test]
    fn slots_are_lent_once_returned_and_reclaimed_by_holder() {
        let mut block = ArenaBlock::reserve(256).expect("reserved");
        let plain = block.reserve_buffer(1, 0, 1).expect("fits");
        let first = block.reserve_pool(4, 2, 2, 3).expect("fits");
        let other = block.reserve_pool(1, 0, 1, 1).expect("fits");
        assert_eq!(block.pool_free(plain), None);
        assert_eq!(block.pool_free(first + 1), None);
        let a = block.pool_acquire(first, 0).expect("pool").expect("free");
        let b = block.pool_acquire(first, 1).expect("pool").expect("free");
        let c = block.pool_acquire(first, 1).expect("pool").expect("free");
        assert_eq!((a, b, c), (first, first + 1, first + 2));
        assert_eq!(block.pool_acquire(first, 0), Some(None));
        assert_eq!(block.pool_free(other), Some(1));
        assert!(block.pool_release(a));
        assert!(!block.pool_release(a));
        assert!(!block.pool_release(plain));
        block.pool_reclaim(first, 1);
        assert_eq!(block.pool_free(first), Some(3));
        assert_eq!(block.pool_holder(b), None);
        let buffer = block.buffer(first + 2).expect("slot");
        assert_eq!(buffer.start % 4, 0);
    }

    #[test]
    fn a_slot_in_flight_is_neither_free_nor_lent_until_its_operation_ends() {
        let mut block = ArenaBlock::reserve(128).expect("reserved");
        let first = block.reserve_pool(2, 1, 2, 2).expect("fits");
        let remaining = block.remaining();
        assert_eq!(block.pool_hand_over(first), None, "a free slot");
        assert_eq!(block.pool_acquire(first, 0), Some(Some(first)));
        let slot = block.buffer(first).expect("slot");
        block.store(slot, 0, 0x0201).expect("in bounds");
        let (sent, bytes) = block.pool_hand_over(first).expect("lent");
        assert_eq!(bytes, [1, 2, 0, 0]);
        assert_eq!(block.pool_hand_over(first), None, "one operation at a time");
        // the lease goes back, by itself and with its owner, but not the slot
        assert!(block.pool_release(first));
        assert!(!block.pool_release(first), "a lease goes back once");
        block.pool_reclaim(first, 0);
        assert_eq!(block.pool_free(first), Some(1));
        assert_eq!(block.pool_acquire(first, 1), Some(Some(first + 1)));
        assert_eq!(block.pool_acquire(first, 1), Some(None));
        // the bytes of an operation nobody waits for are dropped
        assert!(block.pool_complete(first, sent, &[9, 9]));
        assert_eq!(block.load(slot, 0), Some(0x0201));
        assert_eq!(block.pool_acquire(first, 2), Some(Some(first)));
        assert_eq!(block.remaining(), remaining);
    }

    #[test]
    fn an_operation_ends_once_and_an_old_one_ends_nothing() {
        let mut block = ArenaBlock::reserve(128).expect("reserved");
        let first = block.reserve_pool(1, 0, 2, 2).expect("fits");
        assert_eq!(block.pool_acquire_zeroed(first, 0), Some(Some(first)));
        let slot = block.buffer(first).expect("slot");
        let (old, _) = block.pool_hand_over(first).expect("lent");
        assert!(block.pool_complete(first, old, &[7]));
        assert_eq!(block.load(slot, 0), Some(7));
        assert!(!block.pool_complete(first, old, &[8]), "twice");
        let (new, _) = block.pool_hand_over(first).expect("lent");
        let before = block.clone();
        for (slot, generation) in [(first, old), (first + 1, new), (99, new)] {
            assert!(!block.pool_complete(slot, generation, &[8]));
        }
        assert_eq!(block, before);
        // a zeroed lease is cleared on return, and late bytes do not undo it
        block.pool_reclaim(first, 0);
        assert_eq!(block.load(slot, 0), Some(0));
        assert!(block.pool_complete(first, new, &[8]));
        assert_eq!(block.load(slot, 0), Some(0));
        assert_eq!(block.pool_free(first), Some(2));
        assert!(!block.in_flight());
    }
}
