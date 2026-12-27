//! Inspection helper for `flick inspect <path.vmprof> --emit vm-profile` (`#2565`).

use std::fs;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::source::SourceMap;
use flick_ir::vm_profile::{VM_PROFILE_SCHEMA, VmProfile};

use crate::command::Outcome;

/// Decodes a CBOR `flick.vm-profile` artifact and prints its structured JSON
/// representation together with its canonical SHA-256 digest.
pub(super) fn inspect(path: &str) -> Outcome {
    let bytes = match fs::read(path) {
        Ok(b) => b,
        Err(err) => {
            return Outcome {
                sources: SourceMap::default(),
                diagnostics: vec![Diagnostic::new(
                    codes::P010,
                    Severity::Error,
                    format!("cannot read VM profile `{path}`: {err}"),
                )],
            };
        }
    };
    let profile = match VmProfile::from_cbor(&bytes) {
        Ok(p) => p,
        Err(err) => {
            return Outcome {
                sources: SourceMap::default(),
                diagnostics: vec![Diagnostic::new(
                    codes::P012,
                    Severity::Error,
                    format!("invalid VM profile `{path}`: {err}"),
                )],
            };
        }
    };
    let digest = profile.canonical_digest_sha256();
    let doc = serde_json::json!({
        "schema": VM_PROFILE_SCHEMA,
        "digest_sha256": digest,
        "entry_count": profile.entries.len(),
        "profile": profile,
    });
    match serde_json::to_string_pretty(&doc) {
        Ok(text) => {
            println!("{text}");
            Outcome::default()
        }
        Err(err) => Outcome {
            sources: SourceMap::default(),
            diagnostics: vec![Diagnostic::new(
                codes::P012,
                Severity::Error,
                format!("cannot format VM profile `{path}` as JSON: {err}"),
            )],
        },
    }
}
