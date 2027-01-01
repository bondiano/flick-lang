//! Validate everything before the host executes a step or publishes a file.

mod graph;
pub(super) mod path;

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
use std::str;

use crate::{
    BuildRequest, BuildResult, Diagnostic, Inputs, Launch, Severity, Toolchain, ToolchainStep,
};
use ciborium::ser::Error as SerializeError;
use serde::Serialize;

use path::Paths;

/// Host limits, independent of a backend's claims about its capabilities.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub request_bytes: usize,
    pub result_bytes: usize,
    pub artifact_bytes: usize,
    pub files: usize,
    pub steps: usize,
    pub diagnostics: usize,
    pub string_bytes: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            request_bytes: 256 << 20,
            result_bytes: 128 << 20,
            artifact_bytes: 32 << 20,
            files: 20_000,
            steps: 1024,
            diagnostics: 4096,
            string_bytes: 16 << 10,
        }
    }
}

/// Actual project policy, not policy supplied by the guest. Only the pinned
/// tools and environment names listed here may be used by a toolchain step.
pub struct Policy<'a> {
    pub toolchains: &'a [Toolchain],
    pub environment: &'a [String],
    /// Outputs owned by the shared compiler, such as `.iface` and `.d.ts`.
    pub reserved_paths: &'a [String],
    /// The host's own check of a complete step, as the variables its tool's
    /// adapter lets it set. Whether a tool may run at all is the project's
    /// grant, which the host checks before running any step.
    pub authorize_step: &'a dyn Fn(&ToolchainStep) -> Result<(), String>,
    /// The host's own check of a launch's runtime arguments and environment
    /// variables against the runtime adapter's launch policy.
    pub authorize_launch: &'a dyn Fn(&Launch) -> Result<(), String>,
    pub limits: Limits,
}

/// A non-allocating upper bound on the complete serialized result, including
/// metadata, strings and diagnostics as well as artifact payloads.
pub(super) struct Budget(pub(super) usize);

impl Write for Budget {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.0 = self
            .0
            .checked_sub(bytes.len())
            .ok_or_else(|| io::Error::other("backend result exceeds its total output limit"))?;
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Apply the same portable path policy to the complete host output set,
/// including shared files, cached files and legacy text-hook results.
pub fn validate_output_paths<'a>(
    paths: impl IntoIterator<Item = &'a str>,
    limits: Limits,
) -> Result<(), String> {
    let mut seen = Paths::default();
    for (n, name) in paths.into_iter().enumerate() {
        if n >= limits.files {
            return Err("backend output file count exceeds its limit".into());
        }
        seen.insert(name, limits)?;
    }
    Ok(())
}

/// Bound the serialized envelope without allocating an encoded copy.
pub fn validate_serialized_size<T: Serialize + ?Sized>(
    value: &T,
    bytes: usize,
) -> Result<(), String> {
    ciborium::into_writer(value, Budget(bytes)).map_err(|error| match error {
        SerializeError::Io(_) => "backend payload exceeds its serialized size limit".into(),
        SerializeError::Value(message) => {
            format!("cannot serialize backend payload: {message}")
        }
    })
}

pub(super) fn string(s: &str, limits: Limits) -> Result<(), String> {
    if s.len() > limits.string_bytes || s.contains('\0') {
        return Err("backend string exceeds its limit or contains NUL".into());
    }
    Ok(())
}

pub(super) fn runtime_dependency(
    dependency: &crate::RuntimeDependency,
    limits: Limits,
) -> Result<(), String> {
    for value in [&dependency.package, &dependency.version, &dependency.sha256] {
        string(value, limits)?;
    }
    if dependency.package.is_empty()
        || dependency.sha256.len() != 64
        || !dependency.sha256.bytes().all(|b| b.is_ascii_hexdigit())
    {
        return Err("backend runtime dependency needs a package and SHA-256 pin".into());
    }
    Ok(())
}

pub(super) fn id<'a>(
    value: &'a str,
    ids: &mut BTreeSet<&'a str>,
    limits: Limits,
) -> Result<(), String> {
    string(value, limits)?;
    if value.is_empty() || !ids.insert(value) {
        return Err(format!("empty or duplicate backend id `{value}`"));
    }
    Ok(())
}

pub(super) fn diagnostics(
    request: &BuildRequest,
    diagnostics: &[Diagnostic],
    inputs: &mut dyn Inputs,
    limits: Limits,
) -> Result<(), String> {
    ciborium::into_writer(diagnostics, Budget(limits.result_bytes))
        .map_err(|_| "backend diagnostics exceed their total output limit")?;
    if diagnostics.len() > limits.diagnostics {
        return Err("backend diagnostic count exceeds its limit".into());
    }
    if let Some(declared) = inputs.declared() {
        let mut sources = BTreeMap::new();
        for diagnostic in diagnostics {
            string(&diagnostic.code, limits)?;
            string(&diagnostic.message, limits)?;
            for note in &diagnostic.notes {
                string(note, limits)?;
            }
            if let Some(span) = diagnostic.span {
                let source = request
                    .sources
                    .get(span.file as usize)
                    .ok_or("backend diagnostic references an unknown source file")?;
                let text = match sources.entry(&source.input) {
                    Entry::Occupied(entry) => *entry.get(),
                    Entry::Vacant(entry) => {
                        let bytes = declared
                            .slice(&source.input)
                            .ok_or("backend diagnostic source is unavailable")?;
                        let text = str::from_utf8(bytes)
                            .map_err(|_| "backend diagnostic source is not UTF-8")?;
                        *entry.insert(text)
                    }
                };
                if span.start > span.end
                    || !text.is_char_boundary(span.start as usize)
                    || !text.is_char_boundary(span.end as usize)
                {
                    return Err(
                        "backend diagnostic span is outside its source or splits UTF-8".into(),
                    );
                }
            }
        }
        return Ok(());
    }
    let mut sources = BTreeMap::new();
    for diagnostic in diagnostics {
        string(&diagnostic.code, limits)?;
        string(&diagnostic.message, limits)?;
        for note in &diagnostic.notes {
            string(note, limits)?;
        }
        if let Some(span) = diagnostic.span {
            let source = request
                .sources
                .get(span.file as usize)
                .ok_or("backend diagnostic references an unknown source file")?;
            let text = match sources.entry(&source.input) {
                Entry::Occupied(entry) => entry.into_mut(),
                Entry::Vacant(entry) => {
                    let bytes = inputs
                        .read(&source.input)
                        .map_err(|_| "backend diagnostic source is unavailable")?;
                    entry.insert(
                        String::from_utf8(bytes)
                            .map_err(|_| "backend diagnostic source is not UTF-8")?,
                    )
                }
            };
            if span.start > span.end
                || !text.is_char_boundary(span.start as usize)
                || !text.is_char_boundary(span.end as usize)
            {
                return Err("backend diagnostic span is outside its source or splits UTF-8".into());
            }
        }
    }
    Ok(())
}

#[derive(Serialize)]
struct ArtifactMeta<'a> {
    id: &'a str,
    path: &'a str,
    kind: crate::ArtifactKind,
    byte_len: usize,
}

#[derive(Serialize)]
struct ResultMetadata<'a> {
    artifacts: Vec<ArtifactMeta<'a>>,
    steps: &'a [ToolchainStep],
    runtime_dependencies: &'a [crate::RuntimeDependency],
    launches: &'a [Launch],
    diagnostics: &'a [Diagnostic],
}

/// Return the DAG's execution order. A failure rejects the entire result;
/// callers must not execute steps or publish individual files before this.
pub fn validate_result(
    request: &BuildRequest,
    result: &BuildResult,
    policy: &Policy,
    inputs: &mut dyn Inputs,
) -> Result<Vec<usize>, String> {
    let limits = policy.limits;
    let payload_bytes = result
        .artifacts
        .iter()
        .try_fold(0_usize, |acc, artifact| {
            acc.checked_add(artifact.bytes.len())
        })
        .ok_or("backend result exceeds its total output limit")?;
    let remaining = limits
        .result_bytes
        .checked_sub(payload_bytes)
        .ok_or("backend result exceeds its total output limit")?;
    let metadata = ResultMetadata {
        artifacts: result
            .artifacts
            .iter()
            .map(|a| ArtifactMeta {
                id: &a.id,
                path: &a.path,
                kind: a.kind,
                byte_len: a.bytes.len(),
            })
            .collect(),
        steps: &result.steps,
        runtime_dependencies: &result.runtime_dependencies,
        launches: &result.launches,
        diagnostics: &result.diagnostics,
    };
    ciborium::into_writer(&metadata, Budget(remaining))
        .map_err(|_| "backend result exceeds its total output limit")?;
    diagnostics(request, &result.diagnostics, inputs, limits)?;
    if result
        .diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error)
    {
        return Err("backend generation returned error diagnostics".into());
    }
    graph::validate(request, result, policy)
}
