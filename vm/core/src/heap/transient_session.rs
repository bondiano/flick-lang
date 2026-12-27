//! Counted-heap payloads for bounded edit-token transient collection sessions
//! (`HashMap`, `HashSet`, `Trie`, and `HashRing`) on the Reference VM tier.

use super::{VALUE_SLOT_BYTES, Value, value_inline_bytes};

/// Child pointer inside a transient `Trie` session. Untouched subtrees from
/// the base persistent trie remain [`Self::Orig`] and are reused verbatim on
/// freeze; nodes modified during the session live in the session's private vec.
#[derive(Debug)]
pub enum TrieChild {
    Tip,
    Orig(Value),
    Owned(usize),
}

/// Privately owned mutable ternary search tree node inside a `Trie` session.
#[derive(Debug)]
pub struct TrieSessNode {
    pub code: i32,
    pub entry: Option<(Value, Value)>,
    pub left: TrieChild,
    pub mid: TrieChild,
    pub right: TrieChild,
}

/// Bounded edit-token transient session payload owned by a counted heap slot.
///
/// Dropping a live or aborted session releases all owned children with zero
/// leaks; once frozen or aborted, `active` is `false` and `token == 0`.
#[derive(Debug)]
pub enum TransientSessionData {
    Hamt {
        active: bool,
        token: u64,
        is_set: bool,
        is_prim: bool,
        witness: Value,
        root: Value,
        size: i32,
    },
    Trie {
        active: bool,
        token: u64,
        blank: Option<Value>,
        nodes: Vec<TrieSessNode>,
        root: TrieChild,
        count: i32,
    },
    HashRing {
        active: bool,
        token: u64,
        key_fn: Value,
        base: f64,
        nodes: Vec<(String, Value, f64)>,
        orig_points: Value,
        orig_hashes: Value,
        removed_names: Vec<String>,
        dirty_nodes: Vec<(String, Value, f64)>,
        dirty: bool,
    },
}

impl TransientSessionData {
    /// Deterministic byte size for heap-limit accounting.
    #[must_use]
    pub fn byte_size(&self) -> usize {
        match self {
            Self::Hamt { witness, root, .. } => {
                32 + value_inline_bytes(witness) + value_inline_bytes(root)
            }
            Self::Trie { blank, nodes, .. } => {
                let mut total = 32usize;
                if let Some(v) = blank {
                    total = total.saturating_add(value_inline_bytes(v));
                }
                for node in nodes {
                    total = total.saturating_add(48);
                    if let Some((k, v)) = &node.entry {
                        total = total
                            .saturating_add(value_inline_bytes(k))
                            .saturating_add(value_inline_bytes(v));
                    }
                }
                total
            }
            Self::HashRing {
                nodes,
                removed_names,
                dirty_nodes,
                ..
            } => {
                let mut total = 64usize;
                for (name, v, _) in nodes {
                    total = total
                        .saturating_add(name.len())
                        .saturating_add(value_inline_bytes(v))
                        .saturating_add(16);
                }
                for name in removed_names {
                    total = total.saturating_add(name.len() + 16);
                }
                for (name, v, _) in dirty_nodes {
                    total = total
                        .saturating_add(name.len())
                        .saturating_add(value_inline_bytes(v))
                        .saturating_add(16);
                }
                total.saturating_add(VALUE_SLOT_BYTES * 3)
            }
        }
    }

    /// Drains every owned [`Value`] child into `pending` for iterative drop.
    pub fn drain_all_values(self, pending: &mut Vec<Value>) {
        match self {
            Self::Hamt { witness, root, .. } => {
                pending.push(witness);
                pending.push(root);
            }
            Self::Trie {
                blank, nodes, root, ..
            } => {
                if let Some(v) = blank {
                    pending.push(v);
                }
                if let TrieChild::Orig(v) = root {
                    pending.push(v);
                }
                for node in nodes {
                    if let Some((k, v)) = node.entry {
                        pending.push(k);
                        pending.push(v);
                    }
                    if let TrieChild::Orig(v) = node.left {
                        pending.push(v);
                    }
                    if let TrieChild::Orig(v) = node.mid {
                        pending.push(v);
                    }
                    if let TrieChild::Orig(v) = node.right {
                        pending.push(v);
                    }
                }
            }
            Self::HashRing {
                key_fn,
                nodes,
                orig_points,
                orig_hashes,
                dirty_nodes,
                ..
            } => {
                pending.push(key_fn);
                pending.push(orig_points);
                pending.push(orig_hashes);
                for (_, v, _) in nodes {
                    pending.push(v);
                }
                for (_, v, _) in dirty_nodes {
                    pending.push(v);
                }
            }
        }
    }

    /// Pushes borrowed references to all owned [`Value`] children for reachability walks.
    pub fn push_child_refs<'a>(&'a self, out: &mut Vec<&'a Value>) {
        match self {
            Self::Hamt { witness, root, .. } => {
                out.push(witness);
                out.push(root);
            }
            Self::Trie {
                blank, nodes, root, ..
            } => {
                if let Some(v) = blank {
                    out.push(v);
                }
                if let TrieChild::Orig(v) = root {
                    out.push(v);
                }
                for node in nodes {
                    if let Some((k, v)) = &node.entry {
                        out.push(k);
                        out.push(v);
                    }
                    if let TrieChild::Orig(v) = &node.left {
                        out.push(v);
                    }
                    if let TrieChild::Orig(v) = &node.mid {
                        out.push(v);
                    }
                    if let TrieChild::Orig(v) = &node.right {
                        out.push(v);
                    }
                }
            }
            Self::HashRing {
                key_fn,
                nodes,
                orig_points,
                orig_hashes,
                dirty_nodes,
                ..
            } => {
                out.push(key_fn);
                out.push(orig_points);
                out.push(orig_hashes);
                for (_, v, _) in nodes {
                    out.push(v);
                }
                for (_, v, _) in dirty_nodes {
                    out.push(v);
                }
            }
        }
    }
}
