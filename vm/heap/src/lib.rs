//! The word buffer of the VM's flat heap.
//!
//! [`HeapWords`] is a growable `[u64]` that starts as a `Vec`, like the heap
//! always was. [`HeapWords::pin`] moves it once into a range of address space
//! reserved up front, after which growth never moves a word: native code can
//! then address the heap at a fixed base. A heap that outgrows the reservation,
//! or a platform that cannot reserve, keeps a `Vec`, and code that needs a fixed
//! base checks [`HeapWords::base_address`]. On `wasm32` the base is not fixed:
//! `browser` says what replaces the range there.
//!
//! Every module of this crate forbids `unsafe_code` except `reserve`, the
//! audited boundary whose invariant its documentation states.

#[cfg(all(feature = "wasmtime", not(target_arch = "wasm32")))]
pub mod native;
#[cfg(not(target_arch = "wasm32"))]
mod reserve;
#[cfg(target_arch = "wasm32")]
#[path = "browser.rs"]
mod reserve;

use std::fmt;
use std::ops::{Deref, DerefMut};
#[cfg(all(feature = "wasmtime", not(target_arch = "wasm32")))]
use std::sync::Arc;

#[cfg(all(feature = "wasmtime", not(target_arch = "wasm32")))]
use reserve::Range;
use reserve::Reservation;

/// The bytes [`HeapWords::pin`] reserves: the reach of a 32-bit WebAssembly
/// memory, so every pinned word has a 32-bit byte address.
pub const PIN_RESERVATION_BYTES: usize = 4 << 30;

const WORD: usize = size_of::<u64>();

/// A growable word buffer that can be pinned at a fixed address.
#[derive(Default)]
pub struct HeapWords {
    repr: Repr,
}

enum Repr {
    Moving(Vec<u64>),
    Pinned { words: Reservation, len: usize },
}

impl Default for Repr {
    fn default() -> Self {
        Self::Moving(Vec::new())
    }
}

impl HeapWords {
    /// An empty buffer.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            repr: Repr::Moving(Vec::new()),
        }
    }

    /// The words of `words`, not pinned.
    #[must_use]
    pub const fn from_vec(words: Vec<u64>) -> Self {
        Self {
            repr: Repr::Moving(words),
        }
    }

    /// The number of words.
    #[must_use]
    pub fn len(&self) -> usize {
        match &self.repr {
            Repr::Moving(words) => words.len(),
            Repr::Pinned { len, .. } => *len,
        }
    }

    /// Whether there are no words.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The words the buffer holds without moving or reallocating.
    #[must_use]
    pub fn capacity(&self) -> usize {
        match &self.repr {
            Repr::Moving(words) => words.capacity(),
            Repr::Pinned { words, .. } => words.reserved() / WORD,
        }
    }

    /// The bytes the buffer has from the system: not those of a reservation
    /// that no word has reached.
    #[must_use]
    pub fn held_bytes(&self) -> usize {
        match &self.repr {
            Repr::Moving(words) => words.capacity() * WORD,
            Repr::Pinned { words, .. } => words.committed(),
        }
    }

    /// Resizes to `new_len` words, filling new ones with `value`, as
    /// [`Vec::resize`] does. A pinned buffer that would outgrow its
    /// reservation, or whose pages cannot be committed, moves back into a
    /// `Vec` first, so resizing succeeds whenever a `Vec` would.
    pub fn resize(&mut self, new_len: usize, value: u64) {
        if let Repr::Pinned { words, len } = &mut self.repr {
            if new_len <= *len {
                *len = new_len;
                return;
            }
            if new_len
                .checked_mul(WORD)
                .is_some_and(|bytes| words.commit(bytes))
            {
                words.words_mut(new_len)[*len..].fill(value);
                *len = new_len;
                return;
            }
            self.unpin();
        }
        let Repr::Moving(words) = &mut self.repr else {
            unreachable!("unpinned above")
        };
        words.resize(new_len, value);
    }

    /// Whether there is memory for `more` words after those there are, which
    /// [`Self::resize`] then finds ready.
    pub fn try_reserve(&mut self, more: usize) -> bool {
        let Some(len) = self.len().checked_add(more) else {
            return false;
        };
        match &mut self.repr {
            Repr::Moving(words) => words.try_reserve(more).is_ok(),
            Repr::Pinned { words, len: used } => {
                if len
                    .checked_mul(WORD)
                    .is_some_and(|bytes| words.commit(bytes))
                {
                    return true;
                }
                let mut moving = Vec::new();
                if moving.try_reserve_exact(len).is_err() {
                    return false;
                }
                moving.extend_from_slice(words.words(*used));
                self.repr = Repr::Moving(moving);
                true
            }
        }
    }

    /// Moves the words into a fresh reservation of
    /// [`PIN_RESERVATION_BYTES`], once; later growth never moves them. Returns
    /// whether the buffer is pinned: `false` when the platform cannot reserve
    /// or the words do not fit, and the buffer stays as it was.
    pub fn pin(&mut self) -> bool {
        self.pin_within(PIN_RESERVATION_BYTES)
    }

    fn pin_within(&mut self, reserved: usize) -> bool {
        let Repr::Moving(moving) = &self.repr else {
            return true;
        };
        let len = moving.len();
        let Some(mut words) = Reservation::new(reserved) else {
            return false;
        };
        if !len
            .checked_mul(WORD)
            .is_some_and(|bytes| words.commit(bytes))
        {
            return false;
        }
        words.words_mut(len).copy_from_slice(moving);
        self.repr = Repr::Pinned { words, len };
        true
    }

    fn unpin(&mut self) {
        if let Repr::Pinned { words, len } = &self.repr {
            self.repr = Repr::Moving(words.words(*len).to_vec());
        }
    }

    /// Makes the first `len` words, which can be more than there are, ready for
    /// native code to write, and returns how many are. `None` when the buffer is
    /// not pinned or the platform gives no memory.
    pub fn commit(&mut self, len: usize) -> Option<usize> {
        let Repr::Pinned { words, .. } = &mut self.repr else {
            return None;
        };
        let committed = words.commit(len.checked_mul(WORD)?);
        committed.then(|| words.committed() / WORD)
    }

    /// Takes in the words up to `new_len` as native code left them.
    ///
    /// # Panics
    ///
    /// When [`Self::commit`] did not make them ready.
    pub fn extend_committed(&mut self, new_len: usize) {
        let Repr::Pinned { words, len } = &mut self.repr else {
            panic!("only a pinned buffer has committed words");
        };
        assert!(*len <= new_len && new_len <= words.committed() / WORD);
        *len = new_len;
    }

    /// Whether the words sit at a fixed address.
    #[must_use]
    pub const fn is_pinned(&self) -> bool {
        matches!(self.repr, Repr::Pinned { .. })
    }

    /// The range the words sit in while the buffer is pinned.
    #[cfg(all(feature = "wasmtime", not(target_arch = "wasm32")))]
    pub(crate) const fn range(&self) -> Option<&Arc<Range>> {
        match &self.repr {
            Repr::Moving(_) => None,
            Repr::Pinned { words, .. } => Some(words.range()),
        }
    }

    /// The address of the first word while the buffer is pinned, fixed but on
    /// `wasm32`, where [`Self::commit`] and [`Self::resize`] can change it.
    #[must_use]
    pub fn base_address(&self) -> Option<usize> {
        match &self.repr {
            Repr::Moving(_) => None,
            Repr::Pinned { words, .. } => Some(words.base_address()),
        }
    }
}

impl Deref for HeapWords {
    type Target = [u64];

    fn deref(&self) -> &[u64] {
        match &self.repr {
            Repr::Moving(words) => words,
            Repr::Pinned { words, len } => words.words(*len),
        }
    }
}

impl DerefMut for HeapWords {
    fn deref_mut(&mut self) -> &mut [u64] {
        match &mut self.repr {
            Repr::Moving(words) => words,
            Repr::Pinned { words, len } => words.words_mut(*len),
        }
    }
}

impl fmt::Debug for HeapWords {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HeapWords")
            .field("len", &self.len())
            .field("pinned", &self.is_pinned())
            .finish()
    }
}

#[cfg(test)]
mod tests;
