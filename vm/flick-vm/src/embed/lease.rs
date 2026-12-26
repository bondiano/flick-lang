//! Leases of buffer pools that a host operation works with by itself.

use super::error::EmbedError;
use super::vm::EmbeddedVm;
use crate::reference::{ArenaHandle, ArenaView, Heap, ObjectId};

/// One host operation on one slot: the arena, which names its VM too, the slot
/// in it, and the generation of the operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Flight {
    arena: ObjectId,
    execution: usize,
    slot: usize,
    generation: u64,
}

impl Flight {
    const fn lease(self) -> ArenaView {
        ArenaView::from_raw(ArenaHandle::from_raw(self.arena, self.execution), self.slot)
    }

    pub(crate) fn goes_on(self, heap: &mut Heap) -> bool {
        heap.lease_in_flight(&self.lease(), self.generation)
    }

    /// `false`, with nothing changed, when the operation ended before.
    pub(crate) fn end(self, heap: &mut Heap, received: &[u8]) -> bool {
        heap.complete_lease(&self.lease(), self.generation, received)
    }
}

/// The lease of a pool slot, passed to a host function. The host may work with
/// the slot until the function answers. If it suspends, the slot is neither
/// free nor lent again until [`EmbeddedVm::complete_lease`], also when the
/// program stops waiting, releases the lease or closes the pool's arena.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostLease {
    pub(crate) flight: Flight,
    bytes: Vec<u8>,
}

impl HostLease {
    pub(crate) fn hand_over(heap: &mut Heap, lease: &ArenaView) -> Result<Self, EmbedError> {
        let (generation, bytes) = heap.hand_over_lease(lease).ok_or_else(|| {
            EmbedError::HostError("the buffer is not leased, or the host has it already".to_owned())
        })?;
        Ok(Self {
            flight: Flight {
                arena: lease.arena().id(),
                execution: lease.arena().execution(),
                slot: lease.index(),
                generation,
            },
            bytes,
        })
    }

    /// The bytes of the slot when the host got it, each element little-endian.
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

impl EmbeddedVm {
    /// Tells the VM that the host no longer works with the slot of `lease`,
    /// because its operation ended or was stopped for certain. `received` is
    /// what it wrote to the start of the slot; it is dropped when the program
    /// gave the lease back. The task of the operation can be answered only
    /// after this.
    ///
    /// Fails, with nothing changed, with [`EmbedError::StaleLease`] the second
    /// time and for a lease of another VM.
    pub fn complete_lease(&mut self, lease: &HostLease, received: &[u8]) -> Result<(), EmbedError> {
        if received.len() > lease.bytes.len() {
            return Err(EmbedError::HostError(format!(
                "{} bytes do not fit a slot of {}",
                received.len(),
                lease.bytes.len()
            )));
        }
        if lease.flight.end(&mut self.session.heap, received) {
            Ok(())
        } else {
            Err(EmbedError::StaleLease)
        }
    }
}
