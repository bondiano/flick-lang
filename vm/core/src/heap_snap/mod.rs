//! Sharing- and cycle-preserving snapshots of counted [`crate::Heap`] graphs,
//! used by both `.fvm` images (`flick-vm::image`) and HTTP worker VMs
//! (`flick-vm-host`).

use std::{error, fmt};

use flick_core::ir::memory::Name;

pub mod heap_restore;
pub mod heap_restore_extra;
pub mod heap_snap_extra;
pub mod heap_types;
pub mod heap_validate;
pub mod snap;

pub use heap_restore::RestoredHeap;
pub use heap_types::{HeapSnapshot, SnapNode, SnapObject, SnapValue};
pub use snap::HeapSnapper;

/// Errors produced while snapshotting, validating, or restoring a [`HeapSnapshot`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HeapSnapError {
    Corrupt(String),
    UnserializableHostResource {
        global: Name,
        path: String,
        kind: String,
    },
    Vm(String),
}

impl fmt::Display for HeapSnapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Corrupt(msg) => write!(f, "corrupt heap snapshot: {msg}"),
            Self::UnserializableHostResource { global, path, kind } => write!(
                f,
                "cannot serialize host resource `{kind}` reachable from `{}.{}` at `{path}`",
                global.module, global.name
            ),
            Self::Vm(msg) => write!(f, "VM heap snapshot error: {msg}"),
        }
    }
}

impl error::Error for HeapSnapError {}
