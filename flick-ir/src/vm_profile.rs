//! Versioned, privacy-safe VM execution profiles (`flick.vm-profile` v1, `#2565`).
//!
//! Profiles carry aggregate execution counters keyed by stable logical
//! identities (`(module, name, ordinal)` + pre-VM-rewrite `body_hash`) and are
//! encoded as deterministic CBOR with an optional JSON inspection view. They
//! contain zero raw application values, payloads, or private filesystem paths,
//! and observations never substitute for soundness proofs.

mod hash;
mod sites;
#[cfg(test)]
mod tests;
mod validate;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::{error, fmt};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

pub use hash::{
    compute_ir_body_hash, compute_memory_body_hash, compute_modules_body_hashes,
    compute_program_body_hashes, compute_typed_memory_hashes,
};
pub use sites::{IrSiteInfo, collect_item_sites, collect_modules_sites};
pub use validate::{ProfileDiagnostic, ProfileDiagnosticKind, ValidatedVmProfile};

/// Canonical schema identifier embedded in every [`VmProfileHeader`].
pub const VM_PROFILE_SCHEMA: &str = "flick.vm-profile";

/// Current schema version of [`VmProfile`].
pub const VM_PROFILE_SCHEMA_VERSION: u32 = 1;

/// Number of collection-length histogram buckets:
/// `0`, `1..=8`, `9..=64`, `65..=512`, `513+`.
pub const COLLECTION_SIZE_BUCKET_COUNT: usize = 5;

/// Human-readable labels for the five collection-size buckets.
pub const COLLECTION_SIZE_BUCKET_LABELS: [&str; COLLECTION_SIZE_BUCKET_COUNT] =
    ["0", "1..=8", "9..=64", "65..=512", "513+"];

/// Maximum permitted length (in bytes) of a sanitized training provenance label.
const MAX_PROVENANCE_LABEL_LEN: usize = 128;

/// Maps an observed collection length to its deterministic histogram bucket index (`0..5`).
#[must_use]
pub const fn collection_size_bucket(len: usize) -> usize {
    match len {
        0 => 0,
        1..=8 => 1,
        9..=64 => 2,
        65..=512 => 3,
        _ => 4,
    }
}

/// Sanitizes a training provenance label so private filesystem paths, control
/// characters, and oversized payloads never enter a serialized [`VmProfile`].
#[must_use]
pub fn sanitize_provenance_label(raw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed.is_empty()
        || trimmed.starts_with('/')
        || trimmed.starts_with('\\')
        || trimmed.starts_with('~')
        || trimmed.contains("..")
        || trimmed.contains(":\\")
        || trimmed.contains(":/")
        || trimmed.contains('/')
        || trimmed.contains('\\')
    {
        return "vm-run".to_owned();
    }
    let cleaned: String = trimmed
        .chars()
        .filter(|c| c.is_ascii_graphic() || *c == ' ')
        .take(MAX_PROVENANCE_LABEL_LEN)
        .collect();
    let final_label = cleaned.trim();
    if final_label.is_empty() {
        "vm-run".to_owned()
    } else {
        final_label.to_owned()
    }
}

/// Returns whether `label` satisfies the privacy-safe provenance invariant
/// (non-empty printable ASCII, bounded length, and free of path separators or
/// parent-directory escapes).
#[must_use]
pub fn is_safe_provenance_label(label: &str) -> bool {
    !label.is_empty()
        && label.len() <= MAX_PROVENANCE_LABEL_LEN
        && !label.starts_with('/')
        && !label.starts_with('\\')
        && !label.starts_with('~')
        && !label.contains("..")
        && !label.contains('/')
        && !label.contains('\\')
        && !label.contains(':')
        && label.chars().all(|c| c.is_ascii_graphic() || c == ' ')
}

/// Target assumptions under which the VM profile was collected.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TargetAssumptions {
    /// Target pointer width (`64` or `32`).
    pub pointer_bits: u8,
    /// VM tier name (`"engine"` or `"engine-native"`).
    pub vm_tier: String,
    /// Whether the profiled program used release-optimized IR before lowering.
    pub release_ir: bool,
}

impl Default for TargetAssumptions {
    fn default() -> Self {
        Self {
            pointer_bits: 64,
            vm_tier: "engine".to_owned(),
            release_ir: false,
        }
    }
}

/// Privacy-safe provenance identifying the training workload without storing
/// filesystem paths or application data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TrainingProvenance {
    /// Sanitized human-readable workload label (never a filesystem path).
    pub label: String,
    /// Logical Flick entry module name (e.g. `"App.Main"`).
    pub entry_module: String,
    /// Logical entry definition name (e.g. `"main"`).
    pub entry_name: String,
}

impl Default for TrainingProvenance {
    fn default() -> Self {
        Self {
            label: "vm-run".to_owned(),
            entry_module: String::new(),
            entry_name: "main".to_owned(),
        }
    }
}

/// Function where VM native acceleration bypassed interpreter-level counters.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct BypassedFunction {
    pub module: String,
    pub name: String,
    pub native_entries: u64,
    pub reason: String,
}

/// Coverage gaps recorded when VM native acceleration bypassed interpreter
/// counters, alongside deterministic counter-overhead telemetry.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoverageGaps {
    /// Functions whose executions entered VM native regions/loops directly.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub bypassed_functions: Vec<BypassedFunction>,
    /// Total native-region or native-loop entries observed during recording.
    #[serde(default)]
    pub total_native_region_entries: u64,
    /// Total interpreted VM instruction dispatches observed during recording.
    #[serde(default)]
    pub total_interpreted_dispatches: u64,
    /// Deterministic instrumentation/sampling overhead estimate in basis points
    /// (`100` bps = `1.00%` of dispatched instructions touching profile counters).
    #[serde(default)]
    pub sampling_overhead_bps: u32,
}

/// Versioned header for a [`VmProfile`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VmProfileHeader {
    pub schema: String,
    pub schema_version: u32,
    pub ir_version: String,
    pub compiler_version: String,
    pub target_assumptions: TargetAssumptions,
    pub training_provenance: TrainingProvenance,
    #[serde(default)]
    pub coverage_gaps: CoverageGaps,
}

impl VmProfileHeader {
    /// Creates a new v1 header stamped with the current IR version and sanitized
    /// provenance label.
    #[must_use]
    pub fn new(
        compiler_version: impl Into<String>,
        target_assumptions: TargetAssumptions,
        label: &str,
        entry_module: impl Into<String>,
        entry_name: impl Into<String>,
    ) -> Self {
        Self {
            schema: VM_PROFILE_SCHEMA.to_owned(),
            schema_version: VM_PROFILE_SCHEMA_VERSION,
            ir_version: crate::VERSION.to_owned(),
            compiler_version: compiler_version.into(),
            target_assumptions,
            training_provenance: TrainingProvenance {
                label: sanitize_provenance_label(label),
                entry_module: entry_module.into(),
                entry_name: entry_name.into(),
            },
            coverage_gaps: CoverageGaps::default(),
        }
    }
}

/// Stable logical identity and pre-VM-rewrite body digest for one profiled
/// definition.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ProfileIdentity {
    pub module: String,
    pub name: String,
    /// Deterministic per-owner ordinal (`0` for the primary top-level item).
    #[serde(default)]
    pub ordinal: u32,
    /// Lowercase 64-hex SHA-256 digest of the canonical pre-VM-rewrite body.
    pub body_hash: String,
}

/// Taken and not-taken execution counts for a single conditional branch site.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct BranchCounts {
    pub taken: u64,
    pub not_taken: u64,
}

impl BranchCounts {
    /// Total observed branch executions (`taken + not_taken`).
    #[must_use]
    pub const fn total(self) -> u64 {
        self.taken.saturating_add(self.not_taken)
    }
}

/// Aggregate per-function execution counts collected by the VM profiler.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FunctionProfile {
    pub call_count: u64,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub branch_counts: BTreeMap<u32, BranchCounts>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub closure_targets: BTreeMap<u32, BTreeMap<String, u64>>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub adt_case_counts: BTreeMap<u32, BTreeMap<u32, u64>>,
    #[serde(default)]
    pub alloc_count: u64,
    #[serde(default)]
    pub suspend_count: u64,
    #[serde(default)]
    pub collection_size_buckets: [u64; COLLECTION_SIZE_BUCKET_COUNT],
}

impl FunctionProfile {
    /// Deterministic composite hotness score combining calls and branch activity
    /// so hot functions and loop-heavy functions rank ahead of cold ones.
    #[must_use]
    pub fn hotness_score(&self) -> u64 {
        let branch_total: u64 = self
            .branch_counts
            .values()
            .fold(0u64, |acc, bc| acc.saturating_add(bc.total()));
        let adt_total: u64 = self
            .adt_case_counts
            .values()
            .flat_map(BTreeMap::values)
            .fold(0u64, |acc, &c| acc.saturating_add(c));
        self.call_count
            .saturating_mul(4)
            .saturating_add(branch_total)
            .saturating_add(adt_total)
    }

    /// Records one collection length observation into its histogram bucket.
    pub fn record_collection_len(&mut self, len: usize) {
        let bucket = collection_size_bucket(len);
        self.collection_size_buckets[bucket] =
            self.collection_size_buckets[bucket].saturating_add(1);
    }

    /// Merges `other` counts into `self` deterministically.
    pub fn merge_from(&mut self, other: &Self) {
        self.call_count = self.call_count.saturating_add(other.call_count);
        self.alloc_count = self.alloc_count.saturating_add(other.alloc_count);
        self.suspend_count = self.suspend_count.saturating_add(other.suspend_count);
        for (dst, src) in self
            .collection_size_buckets
            .iter_mut()
            .zip(other.collection_size_buckets)
        {
            *dst = dst.saturating_add(src);
        }
        for (&site, &bc) in &other.branch_counts {
            let entry = self.branch_counts.entry(site).or_default();
            entry.taken = entry.taken.saturating_add(bc.taken);
            entry.not_taken = entry.not_taken.saturating_add(bc.not_taken);
        }
        for (&site, targets) in &other.closure_targets {
            let dst = self.closure_targets.entry(site).or_default();
            for (callee, &count) in targets {
                let c = dst.entry(callee.clone()).or_insert(0);
                *c = c.saturating_add(count);
            }
        }
        for (&site, tags) in &other.adt_case_counts {
            let dst = self.adt_case_counts.entry(site).or_default();
            for (&tag, &count) in tags {
                let c = dst.entry(tag).or_insert(0);
                *c = c.saturating_add(count);
            }
        }
    }
}

/// One keyed entry in [`VmProfile::entries`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FunctionProfileEntry {
    pub identity: ProfileIdentity,
    pub counts: FunctionProfile,
}

/// Complete versioned VM profile artifact (`flick.vm-profile` v1).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VmProfile {
    pub header: VmProfileHeader,
    /// Profiled functions sorted deterministically by [`ProfileIdentity`].
    #[serde(default)]
    pub entries: Vec<FunctionProfileEntry>,
}

impl VmProfile {
    /// Creates an empty profile with `header`.
    #[must_use]
    pub fn new(header: VmProfileHeader) -> Self {
        Self {
            header,
            entries: Vec::new(),
        }
    }

    /// Sorts entries and coverage-gap records into canonical deterministic order.
    pub fn canonicalize(&mut self) {
        self.entries.sort_by(|a, b| a.identity.cmp(&b.identity));
        self.header.coverage_gaps.bypassed_functions.sort();
    }

    /// Computes a deterministic SHA-256 hex digest of this profile's canonical
    /// contents (available regardless of feature flags).
    #[must_use]
    pub fn canonical_digest_sha256(&self) -> String {
        let mut copy = self.clone();
        copy.canonicalize();
        hash::hash_serde_value("flick.vm-profile.canonical.v1", &copy)
    }

    /// Encodes this profile into deterministic CBOR bytes.
    #[cfg(feature = "cbor")]
    pub fn to_cbor(&self) -> Result<Vec<u8>, VmProfileError> {
        let mut canonical = self.clone();
        canonical.canonicalize();
        let mut out = Vec::new();
        ciborium::into_writer(&canonical, &mut out)
            .map_err(|err| VmProfileError::Codec(err.to_string()))?;
        Ok(out)
    }

    /// Decodes a [`VmProfile`] from CBOR bytes, rejecting trailing bytes.
    #[cfg(feature = "cbor")]
    pub fn from_cbor(bytes: &[u8]) -> Result<Self, VmProfileError> {
        let mut slice = bytes;
        let profile: Self = ciborium::from_reader(&mut slice)
            .map_err(|err| VmProfileError::Codec(err.to_string()))?;
        if !slice.is_empty() {
            return Err(VmProfileError::Codec(format!(
                "trailing {} bytes after VM profile CBOR payload",
                slice.len()
            )));
        }
        Ok(profile)
    }

    /// Formats this profile as pretty-printed JSON for CLI inspection and docs.
    #[cfg(feature = "json")]
    pub fn to_json_pretty(&self) -> Result<String, VmProfileError> {
        let mut canonical = self.clone();
        canonical.canonicalize();
        serde_json::to_string_pretty(&canonical)
            .map_err(|err| VmProfileError::Codec(err.to_string()))
    }

    /// Parses a [`VmProfile`] from JSON text.
    #[cfg(feature = "json")]
    pub fn from_json(text: &str) -> Result<Self, VmProfileError> {
        serde_json::from_str(text).map_err(|err| VmProfileError::Codec(err.to_string()))
    }
}

/// Computes the lowercase 64-character hex SHA-256 digest of raw bytes.
#[must_use]
pub fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut hex = String::with_capacity(64);
    for b in digest {
        let _ = write!(hex, "{b:02x}");
    }
    hex
}

/// Error returned while encoding or decoding a [`VmProfile`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VmProfileError {
    Codec(String),
}

impl fmt::Display for VmProfileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Codec(msg) => write!(f, "invalid VM profile payload: {msg}"),
        }
    }
}

impl error::Error for VmProfileError {}
