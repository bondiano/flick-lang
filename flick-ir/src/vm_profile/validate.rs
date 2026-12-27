//! Strict schema, version, provenance, ambiguity, and body-hash validation for
//! [`VmProfile`] against a compiled [`Program`] or [`TypedMemoryProgram`].

use std::collections::{BTreeMap, BTreeSet};

use crate::Program;
use crate::memory::TypedMemoryProgram;

use super::hash::{compute_program_body_hashes, compute_typed_memory_hashes};
#[cfg(feature = "cbor")]
use super::sha256_hex;
use super::{
    BranchCounts, FunctionProfile, VM_PROFILE_SCHEMA, VM_PROFILE_SCHEMA_VERSION, VmProfile,
    VmProfileHeader, is_safe_provenance_label,
};

/// Category of a structured profile-validation diagnostic.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProfileDiagnosticKind {
    /// Profile entry matched the target program's identity and `body_hash`.
    Matched,
    /// Profile entry's `body_hash` did not match the current program body and
    /// was rejected; the compiler falls back to ordinary heuristics for it.
    StaleBodyHash,
    /// Profile header schema, version, IR compatibility, or provenance safety
    /// failed; the entire profile is ignored in favor of ordinary heuristics.
    IncompatibleSchema,
    /// Duplicate or conflicting `(module, name, ordinal)` identities appeared
    /// in the profile; all conflicting entries are rejected.
    AmbiguousIdentity,
    /// Raw CBOR payload could not be decoded cleanly; ignored safely.
    CorruptPayload,
    /// Profile entry named a function not present in the target program.
    UnmatchedFunction,
}

/// Structured validation record emitted while checking a [`VmProfile`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProfileDiagnostic {
    pub kind: ProfileDiagnosticKind,
    pub module: Option<String>,
    pub name: Option<String>,
    pub message: String,
}

/// Validated subset of a [`VmProfile`] verified against one target program.
///
/// Entries with stale `body_hash`es, ambiguous identities, incompatible schema
/// versions, or corrupt CBOR payloads are never admitted into [`Self::matched`],
/// guaranteeing safe fallback to ordinary heuristics.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedVmProfile {
    /// Lowercase 64-hex SHA-256 digest of the profile input (exact wire bytes
    /// when validated from CBOR, or canonical digest when validated in memory).
    pub digest_sha256: String,
    /// Header from the profile (default placeholder on `CorruptPayload`).
    pub header: Option<VmProfileHeader>,
    /// Verified top-level `(module, name)` function profiles whose `body_hash`
    /// matched the target program.
    pub matched: BTreeMap<(String, String), FunctionProfile>,
    /// Verified `(module, name, ordinal)` profiles for ordinal-keyed consumers.
    pub matched_ordinals: BTreeMap<(String, String, u32), FunctionProfile>,
    /// Full diagnostic log in deterministic order.
    pub diagnostics: Vec<ProfileDiagnostic>,
    /// Whether the profile header was compatible (even if some entries were stale).
    pub usable: bool,
}

impl ValidatedVmProfile {
    /// Returns the verified [`FunctionProfile`] for `(module, name)`, if any.
    #[must_use]
    pub fn function(&self, module: &str, name: &str) -> Option<&FunctionProfile> {
        self.matched.get(&(module.to_owned(), name.to_owned()))
    }

    /// Returns verified observed call count for `(module, name)`, or `0`.
    #[must_use]
    pub fn call_count(&self, module: &str, name: &str) -> u64 {
        self.function(module, name).map_or(0, |f| f.call_count)
    }

    /// Returns verified hotness score for `(module, name)`, or `0`.
    #[must_use]
    pub fn hotness_score(&self, module: &str, name: &str) -> u64 {
        self.function(module, name)
            .map_or(0, FunctionProfile::hotness_score)
    }

    /// Returns verified branch counts for `(module, name)` at pre-order `site`.
    #[must_use]
    pub fn branch_counts(&self, module: &str, name: &str, site: u32) -> Option<BranchCounts> {
        self.function(module, name)
            .and_then(|f| f.branch_counts.get(&site).copied())
    }

    /// Returns verified ADT discriminant tag counts for `(module, name)` at `site`.
    #[must_use]
    pub fn adt_case_counts(
        &self,
        module: &str,
        name: &str,
        site: u32,
    ) -> Option<&BTreeMap<u32, u64>> {
        self.function(module, name)
            .and_then(|f| f.adt_case_counts.get(&site))
    }

    /// Returns verified indirect closure target symbol counts for `(module, name)` at `site`.
    #[must_use]
    pub fn closure_targets(
        &self,
        module: &str,
        name: &str,
        site: u32,
    ) -> Option<&BTreeMap<String, u64>> {
        self.function(module, name)
            .and_then(|f| f.closure_targets.get(&site))
    }

    /// Number of entries that matched their target `body_hash`.
    #[must_use]
    pub fn matched_count(&self) -> usize {
        self.matched_ordinals.len()
    }

    /// Number of entries rejected due to stale `body_hash`.
    #[must_use]
    pub fn stale_count(&self) -> usize {
        self.diagnostics
            .iter()
            .filter(|d| d.kind == ProfileDiagnosticKind::StaleBodyHash)
            .count()
    }

    /// Number of diagnostics matching `kind`.
    #[must_use]
    pub fn count_kind(&self, kind: ProfileDiagnosticKind) -> usize {
        self.diagnostics.iter().filter(|d| d.kind == kind).count()
    }
}

impl VmProfile {
    /// Decodes CBOR `bytes` and validates the profile against `program`,
    /// returning a safe fallback [`ValidatedVmProfile`] with a
    /// [`ProfileDiagnosticKind::CorruptPayload`] diagnostic on corrupt input.
    #[cfg(feature = "cbor")]
    #[must_use]
    pub fn validate_cbor_against_program(bytes: &[u8], program: &Program) -> ValidatedVmProfile {
        let digest = sha256_hex(bytes);
        match Self::from_cbor(bytes) {
            Ok(profile) => profile.validate_with_digest(program, digest),
            Err(err) => ValidatedVmProfile {
                digest_sha256: digest,
                header: None,
                matched: BTreeMap::new(),
                matched_ordinals: BTreeMap::new(),
                diagnostics: vec![ProfileDiagnostic {
                    kind: ProfileDiagnosticKind::CorruptPayload,
                    module: None,
                    name: None,
                    message: format!("{err}; falling back to ordinary heuristic"),
                }],
                usable: false,
            },
        }
    }

    /// Validates this profile against `program`'s IR version and pre-VM-rewrite
    /// function `body_hash`es.
    #[must_use]
    pub fn validate_against_program(&self, program: &Program) -> ValidatedVmProfile {
        let digest = self.canonical_digest_sha256();
        self.validate_with_digest(program, digest)
    }

    /// Validates this profile against a [`TypedMemoryProgram`]'s `CodeIdentity`
    /// body hashes.
    #[must_use]
    pub fn validate_against_typed_memory(&self, typed: &TypedMemoryProgram) -> ValidatedVmProfile {
        let digest = self.canonical_digest_sha256();
        if let Some(diag) = validate_header(&self.header, crate::VERSION) {
            return rejected_header(digest, self.header.clone(), diag);
        }
        let expected = compute_typed_memory_hashes(typed);
        validate_entries(digest, &self.header, &self.entries, |m, n, ord| {
            expected.get(&(m.to_owned(), n.to_owned(), ord))
        })
    }

    fn validate_with_digest(&self, program: &Program, digest: String) -> ValidatedVmProfile {
        if let Some(diag) = validate_header(&self.header, &program.ir_version) {
            return rejected_header(digest, self.header.clone(), diag);
        }
        let expected = compute_program_body_hashes(program);
        validate_entries(digest, &self.header, &self.entries, |m, n, ord| {
            if ord == 0 {
                expected.get(&(m.to_owned(), n.to_owned()))
            } else {
                None
            }
        })
    }
}

fn rejected_header(
    digest_sha256: String,
    header: VmProfileHeader,
    diag: ProfileDiagnostic,
) -> ValidatedVmProfile {
    ValidatedVmProfile {
        digest_sha256,
        header: Some(header),
        matched: BTreeMap::new(),
        matched_ordinals: BTreeMap::new(),
        diagnostics: vec![diag],
        usable: false,
    }
}

fn validate_header(
    header: &VmProfileHeader,
    expected_ir_version: &str,
) -> Option<ProfileDiagnostic> {
    if header.schema != VM_PROFILE_SCHEMA {
        return Some(ProfileDiagnostic {
            kind: ProfileDiagnosticKind::IncompatibleSchema,
            module: None,
            name: None,
            message: format!(
                "unsupported VM profile schema `{}` (expected `{VM_PROFILE_SCHEMA}`)",
                header.schema
            ),
        });
    }
    if header.schema_version != VM_PROFILE_SCHEMA_VERSION {
        return Some(ProfileDiagnostic {
            kind: ProfileDiagnosticKind::IncompatibleSchema,
            module: None,
            name: None,
            message: format!(
                "unsupported VM profile schema version {} (expected {VM_PROFILE_SCHEMA_VERSION})",
                header.schema_version
            ),
        });
    }
    if !ir_versions_compatible(&header.ir_version, expected_ir_version) {
        return Some(ProfileDiagnostic {
            kind: ProfileDiagnosticKind::IncompatibleSchema,
            module: None,
            name: None,
            message: format!(
                "incompatible VM profile IR version `{}` for compiler IR `{expected_ir_version}`",
                header.ir_version
            ),
        });
    }
    if !is_safe_provenance_label(&header.training_provenance.label) {
        return Some(ProfileDiagnostic {
            kind: ProfileDiagnosticKind::IncompatibleSchema,
            module: None,
            name: None,
            message: "VM profile training provenance label failed privacy validation".to_owned(),
        });
    }
    if header.target_assumptions.pointer_bits != 32 && header.target_assumptions.pointer_bits != 64
    {
        return Some(ProfileDiagnostic {
            kind: ProfileDiagnosticKind::IncompatibleSchema,
            module: None,
            name: None,
            message: format!(
                "invalid target pointer width `{}` in VM profile header",
                header.target_assumptions.pointer_bits
            ),
        });
    }
    None
}

fn validate_entries<'a>(
    digest_sha256: String,
    header: &VmProfileHeader,
    entries: &[super::FunctionProfileEntry],
    lookup_hash: impl Fn(&str, &str, u32) -> Option<&'a String>,
) -> ValidatedVmProfile {
    // Detect duplicate `(module, name, ordinal)` keys upfront so ambiguous
    // identities are rejected completely rather than picking one arbitrarily.
    let mut seen_keys = BTreeSet::new();
    let mut ambiguous_keys = BTreeSet::new();
    for entry in entries {
        let key = (
            entry.identity.module.clone(),
            entry.identity.name.clone(),
            entry.identity.ordinal,
        );
        if !seen_keys.insert(key.clone()) {
            ambiguous_keys.insert(key);
        }
    }

    let mut matched = BTreeMap::new();
    let mut matched_ordinals = BTreeMap::new();
    let mut diagnostics = Vec::new();
    let mut reported_ambiguous = BTreeSet::new();

    for entry in entries {
        let id = &entry.identity;
        let key = (id.module.clone(), id.name.clone(), id.ordinal);
        if ambiguous_keys.contains(&key) {
            if reported_ambiguous.insert(key) {
                diagnostics.push(ProfileDiagnostic {
                    kind: ProfileDiagnosticKind::AmbiguousIdentity,
                    module: Some(id.module.clone()),
                    name: Some(id.name.clone()),
                    message: format!(
                        "duplicate VM profile identity `{}.{}` (ordinal {}); rejecting ambiguous entries",
                        id.module, id.name, id.ordinal
                    ),
                });
            }
            continue;
        }
        let Some(expected_hash) = lookup_hash(&id.module, &id.name, id.ordinal) else {
            diagnostics.push(ProfileDiagnostic {
                kind: ProfileDiagnosticKind::UnmatchedFunction,
                module: Some(id.module.clone()),
                name: Some(id.name.clone()),
                message: format!(
                    "VM profile entry `{}.{}` (ordinal {}) is not present in target program",
                    id.module, id.name, id.ordinal
                ),
            });
            continue;
        };
        if id.body_hash != *expected_hash {
            diagnostics.push(ProfileDiagnostic {
                kind: ProfileDiagnosticKind::StaleBodyHash,
                module: Some(id.module.clone()),
                name: Some(id.name.clone()),
                message: format!(
                    "stale VM profile body hash for `{}.{}` (profile={}, current={}); falling back to heuristic",
                    id.module,
                    id.name,
                    &id.body_hash[..id.body_hash.len().min(12)],
                    &expected_hash[..expected_hash.len().min(12)],
                ),
            });
            continue;
        }
        matched_ordinals.insert(key, entry.counts.clone());
        if id.ordinal == 0 {
            matched.insert((id.module.clone(), id.name.clone()), entry.counts.clone());
        }
        diagnostics.push(ProfileDiagnostic {
            kind: ProfileDiagnosticKind::Matched,
            module: Some(id.module.clone()),
            name: Some(id.name.clone()),
            message: format!(
                "matched VM profile for `{}.{}` (calls={})",
                id.module, id.name, entry.counts.call_count
            ),
        });
    }

    ValidatedVmProfile {
        digest_sha256,
        header: Some(header.clone()),
        matched,
        matched_ordinals,
        diagnostics,
        usable: true,
    }
}

fn ir_versions_compatible(profile_ver: &str, expected_ver: &str) -> bool {
    let parse = |v: &str| -> Option<(u64, u64)> {
        let mut parts = v.split('.').map(str::parse::<u64>);
        let major = parts.next()?.ok()?;
        let minor = parts.next()?.ok()?;
        let _patch = parts.next()?.ok()?;
        Some((major, minor))
    };
    match (parse(expected_ver), parse(profile_ver)) {
        (Some((0, expected_minor)), Some((0, profile_minor))) => expected_minor == profile_minor,
        (Some((expected_major, _)), Some((profile_major, _))) => {
            expected_major != 0 && expected_major == profile_major
        }
        _ => false,
    }
}
