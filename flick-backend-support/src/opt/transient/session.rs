//! Canonical transient-session IR markers shared across VM and LLVM native
//! backends (`#2563`).
//!
//! Materialized sessions encode explicit session boundaries (`BeginSession`,
//! in-session linear mutations, `FreezeSession`, and `AbortSession`) using
//! reserved `$transient` global/foreign symbols so they survive whole-program
//! specialization without changing the portable `flick-ir` wire format.

use super::{CollectionKind, UpdateOp};

/// Reserved synthetic module namespace for materialized transient-session ops.
pub const TRANSIENT_MODULE: &str = "$transient";

/// Lifecycle and mutation operations on a bounded edit-token transient session.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SessionOp {
    /// Opens a fresh edit-token session borrowing `orig` without mutating it.
    BeginSession,
    /// Inserts or replaces an entry in place on session-owned nodes.
    InsertMut,
    /// Removes an entry in place on session-owned nodes.
    RemoveMut,
    /// Applies a value-updating callback in place on session-owned nodes.
    ModifyMut,
    /// Adds or replaces a weighted node in a `HashRing` session.
    AddMut,
    /// Closes the edit token in O(1) and returns the immutable collection.
    FreezeSession,
    /// Closes the edit token and releases transient state on error or abort.
    AbortSession,
}

/// Typed pair identifying one collection family and one session operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SessionMarker {
    pub collection: CollectionKind,
    pub op: SessionOp,
}

impl SessionMarker {
    /// Maps a persistent [`UpdateOp`] to its in-session mutation marker.
    #[must_use]
    pub const fn from_update(collection: CollectionKind, op: UpdateOp) -> Self {
        let sop = match op {
            UpdateOp::Insert => SessionOp::InsertMut,
            UpdateOp::Remove => SessionOp::RemoveMut,
            UpdateOp::Modify => SessionOp::ModifyMut,
            UpdateOp::Add => SessionOp::AddMut,
        };
        Self {
            collection,
            op: sop,
        }
    }

    /// Returns the `BeginSession` marker for `collection`.
    #[must_use]
    pub const fn begin(collection: CollectionKind) -> Self {
        Self {
            collection,
            op: SessionOp::BeginSession,
        }
    }

    /// Returns the `FreezeSession` marker for `collection`.
    #[must_use]
    pub const fn freeze(collection: CollectionKind) -> Self {
        Self {
            collection,
            op: SessionOp::FreezeSession,
        }
    }

    /// Returns the `AbortSession` marker for `collection`.
    #[must_use]
    pub const fn abort(collection: CollectionKind) -> Self {
        Self {
            collection,
            op: SessionOp::AbortSession,
        }
    }

    /// Canonical symbol name within [`TRANSIENT_MODULE`].
    #[must_use]
    pub const fn symbol(self) -> &'static str {
        match (self.collection, self.op) {
            (CollectionKind::HashMap, SessionOp::BeginSession) => "hashmap_begin",
            (CollectionKind::HashMap, SessionOp::InsertMut) => "hashmap_insert",
            (CollectionKind::HashMap, SessionOp::RemoveMut) => "hashmap_remove",
            (CollectionKind::HashMap, SessionOp::ModifyMut) => "hashmap_modify",
            (CollectionKind::HashMap, SessionOp::FreezeSession) => "hashmap_freeze",
            (CollectionKind::HashMap, SessionOp::AbortSession) => "hashmap_abort",
            (CollectionKind::HashSet, SessionOp::BeginSession) => "hashset_begin",
            (CollectionKind::HashSet, SessionOp::InsertMut) => "hashset_insert",
            (CollectionKind::HashSet, SessionOp::RemoveMut) => "hashset_remove",
            (CollectionKind::HashSet, SessionOp::FreezeSession) => "hashset_freeze",
            (CollectionKind::HashSet, SessionOp::AbortSession) => "hashset_abort",
            (CollectionKind::Trie, SessionOp::BeginSession) => "trie_begin",
            (CollectionKind::Trie, SessionOp::InsertMut) => "trie_insert",
            (CollectionKind::Trie, SessionOp::RemoveMut) => "trie_remove",
            (CollectionKind::Trie, SessionOp::ModifyMut) => "trie_modify",
            (CollectionKind::Trie, SessionOp::FreezeSession) => "trie_freeze",
            (CollectionKind::Trie, SessionOp::AbortSession) => "trie_abort",
            (CollectionKind::HashRing, SessionOp::BeginSession) => "hashring_begin",
            (CollectionKind::HashRing, SessionOp::AddMut) => "hashring_add",
            (CollectionKind::HashRing, SessionOp::RemoveMut) => "hashring_remove",
            (CollectionKind::HashRing, SessionOp::FreezeSession) => "hashring_freeze",
            (CollectionKind::HashRing, SessionOp::AbortSession) => "hashring_abort",
            _ => "invalid_transient_op",
        }
    }

    /// Parses a `(module, name)` global/foreign reference back into a marker.
    #[must_use]
    pub fn parse(module: &str, name: &str) -> Option<Self> {
        if module != TRANSIENT_MODULE {
            return None;
        }
        let (collection, op) = match name {
            "hashmap_begin" => (CollectionKind::HashMap, SessionOp::BeginSession),
            "hashmap_insert" => (CollectionKind::HashMap, SessionOp::InsertMut),
            "hashmap_remove" => (CollectionKind::HashMap, SessionOp::RemoveMut),
            "hashmap_modify" => (CollectionKind::HashMap, SessionOp::ModifyMut),
            "hashmap_freeze" => (CollectionKind::HashMap, SessionOp::FreezeSession),
            "hashmap_abort" => (CollectionKind::HashMap, SessionOp::AbortSession),
            "hashset_begin" => (CollectionKind::HashSet, SessionOp::BeginSession),
            "hashset_insert" => (CollectionKind::HashSet, SessionOp::InsertMut),
            "hashset_remove" => (CollectionKind::HashSet, SessionOp::RemoveMut),
            "hashset_freeze" => (CollectionKind::HashSet, SessionOp::FreezeSession),
            "hashset_abort" => (CollectionKind::HashSet, SessionOp::AbortSession),
            "trie_begin" => (CollectionKind::Trie, SessionOp::BeginSession),
            "trie_insert" => (CollectionKind::Trie, SessionOp::InsertMut),
            "trie_remove" => (CollectionKind::Trie, SessionOp::RemoveMut),
            "trie_modify" => (CollectionKind::Trie, SessionOp::ModifyMut),
            "trie_freeze" => (CollectionKind::Trie, SessionOp::FreezeSession),
            "trie_abort" => (CollectionKind::Trie, SessionOp::AbortSession),
            "hashring_begin" => (CollectionKind::HashRing, SessionOp::BeginSession),
            "hashring_add" => (CollectionKind::HashRing, SessionOp::AddMut),
            "hashring_remove" => (CollectionKind::HashRing, SessionOp::RemoveMut),
            "hashring_freeze" => (CollectionKind::HashRing, SessionOp::FreezeSession),
            "hashring_abort" => (CollectionKind::HashRing, SessionOp::AbortSession),
            _ => return None,
        };
        Some(Self { collection, op })
    }

    /// Expected curried argument count (including the session handle).
    #[must_use]
    pub const fn arity(self) -> usize {
        match self.op {
            SessionOp::BeginSession | SessionOp::FreezeSession | SessionOp::AbortSession => 1,
            SessionOp::RemoveMut => 2,
            SessionOp::InsertMut => match self.collection {
                CollectionKind::HashSet => 2,
                CollectionKind::HashMap | CollectionKind::Trie | CollectionKind::HashRing => 3,
            },
            SessionOp::ModifyMut | SessionOp::AddMut => 3,
        }
    }
}
