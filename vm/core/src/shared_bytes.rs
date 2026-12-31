//! The contents of `Bytes`: a checked range of a backing that other values
//! may share. Bytes never change, so sharing shows only in time and memory.

use std::ops::{Deref, Range};
use std::sync::Arc;

use serde::{Deserialize, Serialize, Serializer};

/// A slice of at least half of the backing shares it, and a shorter one is a
/// copy. So a value holds at most twice the bytes that heap limits count for
/// it, however large the value it was cut from, and a loop that takes the rest
/// of its input again and again copies the input once.
///
/// A snapshot writes the bytes of the range alone.
#[derive(Debug, Clone, Deserialize)]
#[serde(from = "Vec<u8>")]
pub struct SharedBytes {
    backing: Arc<Vec<u8>>,
    range: Range<usize>,
}

impl SharedBytes {
    /// Whether a slice of `len` bytes is a view and not a copy.
    #[must_use]
    pub fn shares(&self, len: usize) -> bool {
        len >= self.backing.len().div_ceil(2)
    }

    /// The bytes at `range`, counted from the start of these; `None` when some
    /// of them are not there.
    #[must_use]
    pub fn slice(&self, range: Range<usize>) -> Option<Self> {
        let part = self.get(range.clone())?;
        if !self.shares(part.len()) {
            return Some(part.to_vec().into());
        }
        Some(Self {
            backing: Arc::clone(&self.backing),
            range: self.range.start + range.start..self.range.start + range.end,
        })
    }
}

impl From<Vec<u8>> for SharedBytes {
    fn from(bytes: Vec<u8>) -> Self {
        Self {
            range: 0..bytes.len(),
            backing: Arc::new(bytes),
        }
    }
}

impl Deref for SharedBytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.backing[self.range.clone()]
    }
}

impl PartialEq for SharedBytes {
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl Eq for SharedBytes {}

impl Serialize for SharedBytes {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        (**self).serialize(serializer)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn numbers(len: u8) -> SharedBytes {
        (0..len).collect::<Vec<u8>>().into()
    }

    #[test]
    fn slices_of_slices_count_from_their_own_start() {
        let whole = numbers(10);
        let part = whole.slice(2..9).expect("inside");
        assert_eq!(*part, [2, 3, 4, 5, 6, 7, 8]);
        let nested = part.slice(1..6).expect("inside");
        assert_eq!(*nested, [3, 4, 5, 6, 7]);
        for shared in [&part, &nested, &whole.slice(0..10).expect("all")] {
            assert!(Arc::ptr_eq(&whole.backing, &shared.backing));
        }
        assert_eq!(nested, vec![3, 4, 5, 6, 7].into());
        // inside the backing, outside the slice
        assert_eq!(part.slice(0..8), None);
        assert_eq!(part.slice(7..8), None);
        assert_eq!(whole.slice(0..usize::MAX), None);
        assert_eq!(whole.slice(Range { start: 5, end: 4 }), None);
    }

    #[test]
    fn a_short_slice_leaves_the_whole_to_its_owners() {
        let whole = numbers(100);
        let (one, none) = (whole.slice(40..41), whole.slice(100..100));
        assert_eq!(one.expect("inside").backing.len(), 1);
        assert_eq!(none.expect("empty").backing.len(), 0);
        let half = whole.slice(50..100).expect("inside");
        assert_eq!(Arc::strong_count(&whole.backing), 2);
        assert_eq!(half.slice(1..50).expect("inside").backing.len(), 49);
        drop(whole);
        assert_eq!(Arc::strong_count(&half.backing), 1);
        assert_eq!((half[0], half.len()), (50, 50));
    }
}
