//! Configuration and memory measurements for the shared record shape experiment.

use std::cmp::Ordering;

mod transitions;
pub use transitions::ShapeTransitions;

/// Maximum number of shapes remembered by a named Engine field instruction.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum RecordReadCache {
    #[default]
    Off,
    /// Remember the last shape seen at the instruction.
    Mono,
    /// Remember up to four shapes at the instruction.
    Poly,
}

/// Selects how a heap stores structural records and resolves open field reads.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum RecordShapeConfig {
    /// Keep a label with each value in the instance.
    #[default]
    Named,
    /// Share immutable descriptors of canonical label sets across instances.
    #[cfg(feature = "record-shapes")]
    Shared {
        read_cache: RecordReadCache,
        /// Reuse the resulting descriptor and slot for repeated adds and removes.
        cache_transitions: bool,
    },
}

impl RecordShapeConfig {
    #[must_use]
    pub const fn read_cache(self) -> RecordReadCache {
        match self {
            Self::Named => RecordReadCache::Off,
            #[cfg(feature = "record-shapes")]
            Self::Shared { read_cache, .. } => read_cache,
        }
    }

    #[must_use]
    pub const fn cache_transitions(self) -> bool {
        match self {
            Self::Named => false,
            #[cfg(feature = "record-shapes")]
            Self::Shared {
                cache_transitions, ..
            } => cache_transitions,
        }
    }
}

/// Heap-local shape metadata, measured independently of the VM's logical byte budget.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RecordShapeStats {
    /// Requested bytes in live records' entry/value buffers, per-instance labels and order maps.
    pub record_storage_bytes: usize,
    /// Nonempty backing allocations retained by these instances, excluding shared descriptors.
    pub record_storage_buffers: usize,
    /// Descriptors created since this heap was constructed.
    pub descriptor_allocations: u64,
    /// Requested bytes retained by live descriptors, including their label storage.
    pub descriptor_bytes: usize,
    /// Requested bytes retained by the interning index and expired weak references.
    pub interner_bytes: usize,
    /// Requested bytes retained by transition table storage, excluding its target descriptors.
    pub transition_cache_bytes: usize,
    pub transition_cache_entries: usize,
    pub transition_cache_hits: u64,
    pub transition_cache_misses: u64,
    /// Backing allocations, including growth of the transition table.
    pub transition_cache_allocations: u64,
}

/// The order produced by structural record extension, projection and removal.
pub fn canonical_record_key_cmp(a: &str, b: &str) -> Ordering {
    fn array_index(key: &str) -> Option<u32> {
        let digits = key.as_bytes();
        if !digits.first()?.is_ascii_digit() || (digits.len() > 1 && digits[0] == b'0') {
            return None;
        }
        key.parse::<u32>().ok().filter(|n| *n < u32::MAX)
    }
    match (array_index(a), array_index(b)) {
        (Some(na), Some(nb)) => na.cmp(&nb),
        (Some(_), None) => Ordering::Less,
        (None, Some(_)) => Ordering::Greater,
        (None, None) => a.encode_utf16().cmp(b.encode_utf16()),
    }
}

/// Sorts strings in UTF-16 code-unit order without instantiating `slice::sort`
/// per call site in `wasm32` builds.
#[cfg_attr(target_arch = "wasm32", inline(never))]
pub fn sort_strings_utf16(items: &mut [String]) {
    let n = items.len();
    let mut gap = 1usize;
    while gap < n / 3 {
        gap = gap * 3 + 1;
    }
    while gap > 0 {
        for i in gap..n {
            let mut j = i;
            while j >= gap
                && items[j - gap]
                    .encode_utf16()
                    .cmp(items[j].encode_utf16())
                    .is_gt()
            {
                items.swap(j - gap, j);
                j -= gap;
            }
        }
        gap /= 3;
    }
}
