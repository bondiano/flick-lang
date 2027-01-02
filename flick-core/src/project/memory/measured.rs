//! The peaks a run of a program showed, with what was run.

use std::collections::BTreeMap;
use std::path::Path;

use serde::Deserialize;

use super::firmware::text;
use super::{Firmware, Use};
use crate::project::Host;

/// The version of the file this compiler reads.
const SCHEMA: u32 = 1;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Measured {
    pub path: String,
    pub run: Run,
}

/// What ran, and the most bytes each use took.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Run {
    schema: u32,
    target: String,
    /// The SHA-256 of the built file, or the identity of all its modules when
    /// an engine loads the program from several.
    artifact: String,
    /// The engine that ran it, when the build does not decide which.
    #[serde(default)]
    pub engine: Option<String>,
    /// The identity of the firmware, when there was one.
    #[serde(default)]
    firmware: Option<String>,
    pub peaks: BTreeMap<Use, u64>,
    /// The most its arenas had given out of `buffers`.
    #[serde(default)]
    pub used: Option<u64>,
    /// What the runtime made itself, by kind, when nothing counts all objects.
    #[serde(default)]
    pub made: BTreeMap<String, u64>,
    /// How many objects it put on the heap.
    #[serde(default)]
    pub allocations: Option<u64>,
    /// The bytes the heap still held at its end.
    #[serde(default)]
    pub retained: Option<u64>,
    /// The part of `retained` that is storage of buffers and bytes.
    #[serde(default)]
    pub backing: Option<u64>,
    /// The most the whole process had from the allocator of the system.
    #[serde(default)]
    pub allocator: Option<u64>,
    /// What the run took and nothing measured, with the reason.
    #[serde(default)]
    pub unmeasured: BTreeMap<String, String>,
}

impl Measured {
    pub(super) fn read(host: &dyn Host, path: &Path) -> Result<Self, String> {
        let run: Run = serde_json::from_str(&text(host, path)?)
            .map_err(|error| format!("the measurement is not valid: {error}"))?;
        if run.schema != SCHEMA {
            return Err(format!(
                "this compiler reads version {SCHEMA} of a measurement, not {}",
                run.schema
            ));
        }
        Ok(Self {
            path: host.display(path),
            run,
        })
    }

    /// What of this program the run differs in; `None` when it was this one.
    #[must_use]
    pub fn differs(
        &self,
        target: &str,
        artifact: &str,
        firmware: Option<&Firmware>,
    ) -> Option<&'static str> {
        if self.run.target != target {
            Some("target")
        } else if self.run.firmware.as_deref() != firmware.map(|it| it.identity.as_str()) {
            Some("firmware")
        } else if self.run.artifact != artifact {
            Some("artifact")
        } else {
            None
        }
    }
}
