//! Bytes that several owners hold without a copy for each.

use std::fmt;
use std::ops::{Deref, Range};
use std::sync::Arc;

/// A part of some bytes, which a clone shares.
#[derive(Clone)]
pub struct Shared {
    whole: Arc<dyn AsRef<[u8]> + Send + Sync>,
    part: Range<usize>,
}

impl Shared {
    /// The `part` of `whole`, or `None` when it reaches past its end.
    pub fn new(whole: Arc<dyn AsRef<[u8]> + Send + Sync>, part: Range<usize>) -> Option<Self> {
        (*whole).as_ref().get(part.clone())?;
        Some(Self { whole, part })
    }

    /// The `part` of these bytes, or `None` when it reaches past their end.
    pub fn part(&self, part: Range<usize>) -> Option<Self> {
        self.get(part.clone())?;
        let start = self.part.start;
        Some(Self {
            whole: Arc::clone(&self.whole),
            part: start + part.start..start + part.end,
        })
    }

    /// Whether `other` is the same part of the same bytes, not equal ones.
    pub fn is(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.whole, &other.whole) && self.part == other.part
    }
}

impl Deref for Shared {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &(*self.whole).as_ref()[self.part.clone()]
    }
}

impl From<Vec<u8>> for Shared {
    fn from(bytes: Vec<u8>) -> Self {
        let part = 0..bytes.len();
        Self {
            whole: Arc::new(bytes),
            part,
        }
    }
}

impl Default for Shared {
    fn default() -> Self {
        Vec::new().into()
    }
}

impl fmt::Debug for Shared {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} shared bytes", self.len())
    }
}

#[cfg(test)]
mod tests {
    use super::Shared;

    #[test]
    fn a_part_of_a_part_stays_inside_it() {
        let whole = Shared::from(b"0123456789".to_vec());
        let part = whole.part(2..6).expect("inside");
        assert_eq!(&*part, b"2345");
        assert_eq!(&*part.part(1..3).expect("inside"), b"34");
        // the whole has these, the part does not
        assert!(part.part(1..5).is_none());
        assert!(whole.part(4..11).is_none());
        assert!(part.is(&whole.part(2..6).expect("inside")));
        assert!(!part.is(&Shared::from(b"2345".to_vec())));
    }
}
