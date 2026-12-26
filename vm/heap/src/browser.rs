//! The words of a pinned heap where there is no address space to reserve: they
//! are in the memory of the VM, like all it has, and committing more of them can
//! move them. Native code adds the base to each address there, and gets the new
//! one after a call that can grow the heap.

use crate::WORD;

/// The unit of commitment, as with a reservation.
const PAGE: usize = 64 * 1024;

/// The committed words, zero when committed.
pub(crate) struct Reservation(Vec<u64>);

impl Reservation {
    #[expect(clippy::unnecessary_wraps, reason = "as with a reservation")]
    pub(crate) const fn new(_reserved: usize) -> Option<Self> {
        Some(Self(Vec::new()))
    }

    /// The bytes the words can take without moving.
    pub(crate) const fn reserved(&self) -> usize {
        self.committed()
    }

    pub(crate) const fn committed(&self) -> usize {
        self.0.len() * WORD
    }

    /// Makes at least the first `bytes` bytes accessible. Returns `false`,
    /// changing nothing, when there is no memory for them.
    pub(crate) fn commit(&mut self, bytes: usize) -> bool {
        let Some(bytes) = bytes.checked_next_multiple_of(PAGE) else {
            return false;
        };
        let more = (bytes / WORD).saturating_sub(self.0.len());
        let fits = self.0.try_reserve(more).is_ok();
        if fits {
            self.0.resize(self.0.len() + more, 0);
        }
        fits
    }

    pub(crate) fn words(&self, len: usize) -> &[u64] {
        &self.0[..len]
    }

    pub(crate) fn words_mut(&mut self, len: usize) -> &mut [u64] {
        &mut self.0[..len]
    }

    pub(crate) fn base_address(&self) -> usize {
        self.0.as_ptr() as usize
    }
}
