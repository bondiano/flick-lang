//! What a run took from memory, in the form `flick build --memory-report`
//! reads. It names the built file and the tier, so the report shows a run only
//! beside the program that ran, and it says what nothing measured.

use std::collections::BTreeMap;
use std::env::consts::{ARCH, OS};
use std::fs::{self, File};
use std::io;
use std::path::Path;

use flick_vm_alloc::{loaded, taken};
use flick_vm_core::StorageBytes;
use serde::Serialize;
use sha2::{Digest as _, Sha256};

use crate::quickbin::VmExecTier;

pub use flick_vm_core::storage_bytes::MEMORY_LOG;

const SCHEMA: u32 = 1;

/// The peaks of one run. A part need not have been at its most together with
/// another, so their sum says nothing.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MemoryLog {
    schema: u32,
    target: &'static str,
    artifact: String,
    engine: String,
    pub peaks: BTreeMap<&'static str, u64>,
    /// How many objects the program put on the heap.
    pub allocations: u64,
    /// The most the process had from its allocator.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub allocator: Option<u64>,
    /// What it still had from there after the run.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub retained: Option<u64>,
    pub unmeasured: BTreeMap<&'static str, &'static str>,
    /// Live resources of a plugin run, after releasing its outcome.
    #[serde(skip_serializing_if = "Option::is_none")]
    #[cfg(feature = "vm-plugins")]
    teardown: Option<Teardown>,
}

#[cfg(feature = "vm-plugins")]
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
struct Teardown {
    heap_objects: usize,
    native_handles: usize,
}

impl MemoryLog {
    /// The run of the built file at `path` on `tier`, whose storage took
    /// `storage` and which made `allocations` objects.
    ///
    /// # Errors
    /// When the file cannot be read again.
    pub fn new(
        path: &Path,
        tier: VmExecTier,
        storage: StorageBytes,
        allocations: usize,
    ) -> io::Result<Self> {
        let (counted, ready) = (taken(), loaded()); // reading the file is not part of the run
        let mut digest = Sha256::new();
        io::copy(&mut File::open(path)?, &mut digest)?;
        let mut peaks = BTreeMap::from([
            ("heap", storage.objects + storage.metadata),
            ("buffers", storage.backing),
        ]);
        let mut unmeasured =
            BTreeMap::from([("task-stack", "the stack of the thread that ran the program")]);
        match storage.machine {
            Some(machine) => peaks.extend([
                ("frames", machine.frames),
                ("registers", machine.registers),
                ("arguments", machine.arguments),
                ("scratch", machine.scratch),
                ("scheduler", machine.fibers),
            ]),
            None => unmeasured.extend(
                ["frames", "registers", "arguments", "scratch", "scheduler"].map(|name| {
                    (
                        name,
                        "the Reference tier keeps no stack of its own for them",
                    )
                }),
            ),
        }
        match ready {
            Some(ready) => peaks.extend([
                ("bytecode", ready.now),
                ("verifier", ready.most - ready.now),
            ]),
            None => unmeasured.extend(
                ["bytecode", "verifier"]
                    .map(|name| (name, "not counted apart from the rest of the process")),
            ),
        }
        if counted.is_none() {
            unmeasured.insert("allocator", "the process ran more than this program");
        }
        if tier.native() {
            unmeasured.insert("native code", "its pages are not from the allocator");
        }
        let number = |n: usize| u64::try_from(n).unwrap_or(u64::MAX);
        let engine = match tier {
            VmExecTier::Reference => "reference",
            VmExecTier::Engine => "engine without native code",
            VmExecTier::EngineNative => "engine with native code",
        };
        let version = env!("CARGO_PKG_VERSION");
        Ok(Self {
            schema: SCHEMA,
            target: "vm",
            artifact: format!("{:x}", digest.finalize()),
            engine: format!("{engine}, flick-vm {version}, {OS} {ARCH}"),
            peaks: (peaks.into_iter())
                .map(|(name, n)| (name, number(n)))
                .collect(),
            allocations: number(allocations),
            allocator: counted.map(|it| number(it.most)),
            retained: counted.map(|it| number(it.now)),
            unmeasured,
            #[cfg(feature = "vm-plugins")]
            teardown: None,
        })
    }

    #[cfg(feature = "vm-plugins")]
    pub(crate) fn with_teardown(mut self, stats: flick_vm_core::Stats) -> Self {
        self.teardown = stats.native_handles.map(|native_handles| Teardown {
            heap_objects: stats.live_objects,
            native_handles,
        });
        self
    }

    /// # Errors
    /// When the file cannot be written.
    pub fn write(&self, path: &Path) -> io::Result<()> {
        let mut text = serde_json::to_string(self).map_err(io::Error::other)?;
        text.push('\n');
        fs::write(path, text)
    }
}
