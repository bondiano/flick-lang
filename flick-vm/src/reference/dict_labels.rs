//! Process-wide append-only interner for dictionary entry labels (`#981`).
//!
//! Replaces per-allocation `String` clones, `BTreeSet` duplicate-label checks,
//! and runtime string byte-loops on dictionary allocation and method lookup
//! while preserving exact logical byte accounting and fuel charges.

use std::collections::HashMap;
use std::fmt;
use std::sync::{OnceLock, RwLock};

use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// Compact interned identifier for a dictionary field label, carrying its UTF-8
/// byte length inline so heap-limit and fuel accounting never touch a lock.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DictLabelId {
    id: u32,
    byte_len: u32,
}

#[derive(Default)]
struct DictLabelTable {
    by_str: HashMap<&'static str, DictLabelId>,
    strings: Vec<&'static str>,
}

fn table() -> &'static RwLock<DictLabelTable> {
    static TABLE: OnceLock<RwLock<DictLabelTable>> = OnceLock::new();
    TABLE.get_or_init(|| RwLock::new(DictLabelTable::default()))
}

impl DictLabelId {
    /// Interns `label` into the process-wide dictionary label table.
    #[must_use]
    pub fn intern(label: &str) -> Self {
        if let Some(&id) = table()
            .read()
            .expect("dict label table read lock")
            .by_str
            .get(label)
        {
            return id;
        }
        let mut guard = table().write().expect("dict label table write lock");
        if let Some(&id) = guard.by_str.get(label) {
            return id;
        }
        let idx = u32::try_from(guard.strings.len()).expect("dict label table overflow");
        let byte_len = u32::try_from(label.len()).unwrap_or(u32::MAX);
        let leaked: &'static str = Box::leak(label.to_owned().into_boxed_str());
        let id = Self { id: idx, byte_len };
        guard.strings.push(leaked);
        guard.by_str.insert(leaked, id);
        id
    }

    /// Dense `u32` identity of this interned label.
    #[inline]
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.id
    }

    /// Exact UTF-8 byte length of the interned label.
    #[inline]
    #[must_use]
    pub const fn byte_len(self) -> usize {
        self.byte_len as usize
    }

    /// Resolves this interned label back to its static UTF-8 string slice.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        let guard = table().read().expect("dict label table read lock");
        guard.strings[self.id as usize]
    }
}

impl fmt::Display for DictLabelId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl PartialEq<str> for DictLabelId {
    fn eq(&self, other: &str) -> bool {
        self.byte_len() == other.len() && self.as_str() == other
    }
}

impl PartialEq<&str> for DictLabelId {
    fn eq(&self, other: &&str) -> bool {
        self == *other
    }
}

impl PartialEq<String> for DictLabelId {
    fn eq(&self, other: &String) -> bool {
        self == other.as_str()
    }
}

impl Serialize for DictLabelId {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.as_str())
    }
}

impl<'de> Deserialize<'de> for DictLabelId {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let s = String::deserialize(deserializer)?;
        Ok(Self::intern(&s))
    }
}
