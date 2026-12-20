//! Pools of equal buffers in a block. One request reserves a slot record for
//! the pool and a buffer for each slot, or nothing. A slot is lent to one
//! holder at a time, and its elements stay as the last holder left them.

use std::ops::Range;

use super::{ArenaBlock, BufferDesc, Role, SLOT_BYTES, WIDTHS};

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
        Some(self.buffers[slots].iter().filter(|b| b.holder == 0).count())
    }

    /// Lends the first free slot of the pool from `first` to `holder` and
    /// returns its index, or `Some(None)` when every slot is lent.
    pub fn pool_acquire(&mut self, first: usize, holder: usize) -> Option<Option<usize>> {
        let slots = self.pool_slots(first)?;
        let mark = u32::try_from(holder + 1).expect("owner indices fit u32");
        let free = slots.clone().find(|&i| self.buffers[i].holder == 0);
        if let Some(i) = free {
            self.buffers[i].holder = mark;
        }
        Some(free)
    }

    /// Returns slot `index` to its pool; `false` when it is no lent slot.
    pub fn pool_release(&mut self, index: usize) -> bool {
        match self.buffers.get_mut(index) {
            Some(slot) if slot.role != Role::Plain && slot.holder != 0 => {
                slot.holder = 0;
                true
            }
            _ => false,
        }
    }

    /// Returns every slot of the pool from `first` that `holder` still holds.
    pub fn pool_reclaim(&mut self, first: usize, holder: usize) {
        let Some(slots) = self.pool_slots(first) else {
            return;
        };
        let mark = u32::try_from(holder + 1).expect("owner indices fit u32");
        for slot in &mut self.buffers[slots] {
            if slot.holder == mark {
                slot.holder = 0;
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
}
