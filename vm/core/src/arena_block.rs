//! The block of a budgeted arena. Each request is charged its padding, its
//! payload and `SLOT_BYTES` for its record against one budget, and a refused
//! request changes nothing. Elements are little-endian on every target.

mod pools;

use crate::storage_bytes::{Charge, Count};

/// The bytes each request charges for its slot record, on every target.
pub const SLOT_BYTES: usize = 16;

/// The boundary a block starts on: its storage is 8-byte words.
pub const BASE_ALIGNMENT: usize = 8;

/// The width of each element code of `Arena.Element`: u8 u16 u32 i32 i64 f32 f64.
pub const WIDTHS: [usize; 7] = [1, 2, 4, 4, 8, 4, 8];

/// What a `Static.area` of `elements` elements of the type `code` takes: the
/// pool's record, then its slot's record and elements.
#[must_use]
pub fn static_area_bytes(code: usize, elements: usize) -> Option<usize> {
    let payload = WIDTHS.get(code)?.checked_mul(elements)?;
    payload.checked_add(2 * SLOT_BYTES)
}

/// Where a buffer's elements are in its block.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BufferDesc {
    pub start: usize,
    pub count: usize,
    pub code: u8,
    /// Whether the buffer is a slot of a pool, and which.
    role: Role,
    /// The holder of a pool slot plus one, or 0 while it is free.
    holder: u32,
    /// Only the current lease can ask for clearing on return.
    zero_on_return: bool,
}

/// A buffer's place in a pool: a pool's slots are consecutive buffers, the
/// first of them `First` and every later one `Next`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Role {
    Plain,
    First,
    Next,
}

impl BufferDesc {
    #[must_use]
    pub fn width(self) -> usize {
        WIDTHS[usize::from(self.code)]
    }
}

/// One reservation, made at creation, for every later request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArenaBlock {
    words: Vec<u64>,
    budget: usize,
    offset: usize,
    requests: usize,
    buffers: Vec<BufferDesc>,
    /// The host operations that work with a slot now.
    flights: Vec<Flight>,
    /// The generation of the last operation. None is ever used again.
    generation: u64,
    charge: Option<Charge>,
}

/// A host operation that works with the slot of a lease by itself.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Flight {
    slot: usize,
    generation: u64,
}

impl ArenaBlock {
    /// Reserves `budget` bytes and room for every slot record the budget can
    /// pay for, or `None` when the allocator refuses either.
    #[must_use]
    pub fn reserve(budget: usize) -> Option<Self> {
        if budget == 0 {
            return None;
        }
        let mut words = Vec::new();
        words.try_reserve_exact(budget.div_ceil(8)).ok()?;
        words.resize(budget.div_ceil(8), 0);
        let mut buffers = Vec::new();
        buffers.try_reserve_exact(Self::max_requests(budget)).ok()?;
        Some(Self {
            words,
            budget,
            offset: 0,
            requests: 0,
            buffers,
            flights: Vec::new(),
            generation: 0,
            charge: None,
        })
    }

    /// Counts the block, and `slots` bytes for the values of its buffers, among
    /// what `heap` reserves for as long as it lives.
    #[must_use]
    pub(crate) fn counted(mut self, heap: &mut Count, slots: usize) -> Self {
        self.charge = Some(Charge::new(
            heap.get_or_insert_default(),
            self.reserved_bytes() + slots,
        ));
        self
    }

    /// The most requests a budget can pay for: each takes a slot record.
    #[must_use]
    pub const fn max_requests(budget: usize) -> usize {
        budget / SLOT_BYTES
    }

    /// The bytes reserved for payload and slot records at creation.
    #[must_use]
    pub fn reserved_bytes(&self) -> usize {
        self.words.capacity() * 8 + self.buffers.capacity() * size_of::<BufferDesc>()
    }

    /// What [`Self::reserve`] of `budget` takes, known before it allocates.
    #[must_use]
    pub const fn reserved_bytes_for(budget: usize) -> usize {
        budget.div_ceil(8) * 8 + Self::max_requests(budget) * size_of::<BufferDesc>()
    }

    #[must_use]
    pub const fn budget(&self) -> usize {
        self.budget
    }

    #[must_use]
    pub const fn offset(&self) -> usize {
        self.offset
    }

    #[must_use]
    pub const fn remaining(&self) -> usize {
        self.budget - self.offset - SLOT_BYTES * self.requests
    }

    /// Charges one slot record, or returns false and changes nothing.
    pub fn reserve_slot(&mut self) -> bool {
        if self.remaining() < SLOT_BYTES {
            return false;
        }
        self.requests += 1;
        true
    }

    /// Reserves `count` elements of `code` at a multiple of `align` from the
    /// start of the block and returns the index of the new buffer, or `None`
    /// with nothing changed. The elements are zero until written.
    pub fn reserve_buffer(&mut self, align: usize, code: u8, count: usize) -> Option<usize> {
        let width = *WIDTHS.get(usize::from(code))?;
        if align < width || !align.is_power_of_two() {
            return None;
        }
        let pad = (align - self.offset % align) % align;
        let cost = count.checked_mul(width)?.checked_add(pad + SLOT_BYTES)?;
        if cost > self.remaining() {
            return None;
        }
        let start = self.offset + pad;
        self.offset = start + count * width;
        self.requests += 1;
        self.buffers.push(BufferDesc {
            start,
            count,
            code,
            role: Role::Plain,
            holder: 0,
            zero_on_return: false,
        });
        Some(self.buffers.len() - 1)
    }

    #[must_use]
    pub fn buffer(&self, index: usize) -> Option<BufferDesc> {
        self.buffers.get(index).copied()
    }

    fn byte(&self, at: usize) -> u64 {
        (self.words[at / 8] >> (8 * (at % 8))) & 0xff
    }

    /// The bits of element `index`, zero-extended, or `None` out of bounds.
    #[must_use]
    pub fn load(&self, buffer: BufferDesc, index: usize) -> Option<u64> {
        if index >= buffer.count {
            return None;
        }
        let at = buffer.start + index * buffer.width();
        Some((0..buffer.width()).fold(0, |bits, i| bits | (self.byte(at + i) << (8 * i))))
    }

    /// Replaces element `index` with the low bits of `bits`. A store never
    /// allocates and never changes the budget.
    pub fn store(&mut self, buffer: BufferDesc, index: usize, bits: u64) -> Option<()> {
        if index >= buffer.count {
            return None;
        }
        let at = buffer.start + index * buffer.width();
        for i in 0..buffer.width() {
            let (word, shift) = ((at + i) / 8, 8 * ((at + i) % 8));
            let byte = (bits >> (8 * i)) & 0xff;
            self.words[word] = (self.words[word] & !(0xff << shift)) | (byte << shift);
        }
        Some(())
    }

    /// The largest power of two the buffer starts on, at most the block's.
    #[must_use]
    pub fn alignment(buffer: BufferDesc) -> usize {
        if buffer.start == 0 {
            BASE_ALIGNMENT
        } else {
            (1 << buffer.start.trailing_zeros()).min(BASE_ALIGNMENT)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{ArenaBlock, SLOT_BYTES};

    #[test]
    fn exact_fit_succeeds_and_one_byte_short_changes_nothing() {
        for (budget, fits) in [(40, true), (39, false)] {
            let mut block = ArenaBlock::reserve(budget).expect("reserved");
            let bytes = block.reserve_buffer(1, 0, 3).expect("three bytes");
            block
                .store(block.buffer(bytes).expect("buffer"), 1, 9)
                .expect("in bounds");
            let before = block.clone();
            // one byte of padding, four of payload, one slot record
            assert_eq!(block.reserve_buffer(4, 2, 1).is_some(), fits);
            if !fits {
                assert_eq!(block, before);
                assert_eq!(block.remaining(), 39 - 3 - SLOT_BYTES);
            }
        }
    }

    #[test]
    fn elements_round_trip_little_endian_and_writes_keep_the_budget() {
        let mut block = ArenaBlock::reserve(64).expect("reserved");
        let index = block.reserve_buffer(8, 4, 2).expect("fits");
        let buffer = block.buffer(index).expect("buffer");
        let remaining = block.remaining();
        block
            .store(buffer, 1, 0x0102_0304_0506_0708)
            .expect("in bounds");
        assert_eq!(block.load(buffer, 1), Some(0x0102_0304_0506_0708));
        assert_eq!(block.load(buffer, 0), Some(0));
        assert_eq!(block.load(buffer, 2), None);
        assert_eq!(block.remaining(), remaining);
    }

    #[test]
    fn layouts_slots_and_alignment() {
        let mut block = ArenaBlock::reserve(SLOT_BYTES).expect("reserved");
        assert_eq!(block.reserve_buffer(2, 2, 1), None);
        assert_eq!(block.reserve_buffer(3, 0, 1), None);
        assert!(block.reserve_slot());
        assert!(!block.reserve_slot());
        assert_eq!(block.remaining(), 0);
        assert_eq!(ArenaBlock::reserve(0), None);
        let mut block = ArenaBlock::reserve(64).expect("reserved");
        let a = block.reserve_buffer(1, 0, 3).expect("fits");
        let b = block.reserve_buffer(4, 2, 1).expect("fits");
        assert_eq!(ArenaBlock::alignment(block.buffer(a).expect("buffer")), 8);
        assert_eq!(ArenaBlock::alignment(block.buffer(b).expect("buffer")), 4);
    }
}
