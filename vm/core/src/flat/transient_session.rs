//! Cold-object payloads for bounded edit-token transient collection sessions
//! (`HashMap`, `HashSet`, `Trie`, and `HashRing`) on the Engine [`super::FlatHeap`].

use super::val::FlatVal;

/// Child pointer inside a `FlatHeap` transient `Trie` session.
#[derive(Clone, Copy, Debug)]
pub enum FlatTrieChild {
    Tip,
    Orig(FlatVal),
    Owned(usize),
}

/// Privately owned mutable ternary search tree node inside a `FlatHeap` `Trie` session.
#[derive(Clone, Debug)]
pub struct FlatTrieSessNode {
    pub code: i32,
    pub entry: Option<(FlatVal, FlatVal)>,
    pub left: FlatTrieChild,
    pub mid: FlatTrieChild,
    pub right: FlatTrieChild,
}

/// Bounded edit-token transient session payload stored as a cold object on [`super::FlatHeap`].
#[derive(Debug)]
pub enum FlatTransientSessionData {
    Hamt {
        active: bool,
        token: u64,
        is_set: bool,
        is_prim: bool,
        witness: FlatVal,
        root: FlatVal,
        size: i32,
    },
    Trie {
        active: bool,
        token: u64,
        blank: Option<FlatVal>,
        nodes: Vec<FlatTrieSessNode>,
        root: FlatTrieChild,
        count: i32,
    },
    HashRing {
        active: bool,
        token: u64,
        key_fn: FlatVal,
        base: f64,
        nodes: Vec<(String, FlatVal, f64)>,
        orig_points: FlatVal,
        orig_hashes: FlatVal,
        removed_names: Vec<String>,
        dirty_nodes: Vec<(String, FlatVal, f64)>,
        dirty: bool,
    },
}

impl FlatTransientSessionData {
    /// Deterministic byte size for `FlatHeap` memory-limit accounting.
    #[must_use]
    pub fn byte_size(&self) -> usize {
        match self {
            Self::Hamt { .. } => 48,
            Self::Trie { nodes, .. } => 48 + nodes.len().saturating_mul(48),
            Self::HashRing {
                nodes,
                removed_names,
                dirty_nodes,
                ..
            } => {
                let mut total = 64usize;
                for (name, _, _) in nodes {
                    total = total.saturating_add(name.len() + 24);
                }
                for name in removed_names {
                    total = total.saturating_add(name.len() + 16);
                }
                for (name, _, _) in dirty_nodes {
                    total = total.saturating_add(name.len() + 24);
                }
                total
            }
        }
    }

    /// Visits every owned [`FlatVal`] child for iterative `FlatHeap` drop.
    pub fn each_child(&self, visit: &mut impl FnMut(FlatVal)) {
        match self {
            Self::Hamt { witness, root, .. } => {
                visit(*witness);
                visit(*root);
            }
            Self::Trie {
                blank, nodes, root, ..
            } => {
                if let Some(v) = blank {
                    visit(*v);
                }
                if let FlatTrieChild::Orig(v) = root {
                    visit(*v);
                }
                for node in nodes {
                    if let Some((k, v)) = node.entry {
                        visit(k);
                        visit(v);
                    }
                    if let FlatTrieChild::Orig(v) = node.left {
                        visit(v);
                    }
                    if let FlatTrieChild::Orig(v) = node.mid {
                        visit(v);
                    }
                    if let FlatTrieChild::Orig(v) = node.right {
                        visit(v);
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
                visit(*key_fn);
                visit(*orig_points);
                visit(*orig_hashes);
                for &(_, v, _) in nodes {
                    visit(v);
                }
                for &(_, v, _) in dirty_nodes {
                    visit(v);
                }
            }
        }
    }
}
