//! Narrow binary result validation for browser-hosted Wasm export (`#2538`).
//!
//! Preserves every browser host restriction (`deny_step`, `deny_launch`,
//! `validate_result`, zero ambient fs/net/process access) while allowing a
//! single validated `.wasm` binary (`ArtifactKind::Object` with `\0asm\x01\0\0\0`
//! magic and bounded size) alongside optional LLVM IR and export metadata.

use std::path::Path;

#[cfg(not(target_arch = "wasm32"))]
use flick_backend::handshake;
use flick_backend::{
    ArtifactKind, DeclaredInputs, Limits, Policy, Severity as BackendSeverity, validate_result,
};
use flick_core::diagnostics::{Diagnostic, Severity, codes};

use super::finish::map_backend_diagnostic;
use super::support::base64_decode;
use super::{ComponentReply, PreparedEmit};

/// Maximum accepted `.wasm` artifact size in the browser export worker (16 MiB).
pub(crate) const MAX_WASM_OUTPUT_BYTES: usize = 16 * 1024 * 1024;

const WASM_BINARY_MAGIC: &[u8; 8] = b"\0asm\x01\0\0\0";

/// Validated outputs produced by an isolated browser Wasm export job.
#[derive(Default)]
pub(crate) struct ValidatedWasmExport {
    pub(crate) wasm_bytes: Option<Vec<u8>>,
    pub(crate) llvm_ir: Option<String>,
    pub(crate) exports_json: Option<String>,
    pub(crate) sourcemap_json: Option<String>,
}

/// Validates a `flick:backend@0.1.0` component reply under strict browser host
/// policy plus narrow `.wasm` binary verification.
#[allow(clippy::too_many_lines)]
pub(crate) fn finish_wasm_binary(
    prepared: &PreparedEmit,
    reply: ComponentReply,
    artifact_blob: &[u8],
) -> (ValidatedWasmExport, Vec<Diagnostic>) {
    let mut diagnostics = prepared.diagnostics.clone();
    let pin = &prepared.request.backend;
    let map_diag = |d: &flick_backend::Diagnostic| map_backend_diagnostic(pin, d, &prepared.files);
    let protocol_error = |why: String| {
        Diagnostic::new(
            codes::P013,
            Severity::Error,
            format!(
                "backend {}@{}#{}: {why}",
                pin.identity.id, pin.identity.version, pin.sha256
            ),
        )
    };

    let mut result = match reply {
        ComponentReply::TransportError { message } => {
            diagnostics.push(protocol_error(message));
            return (ValidatedWasmExport::default(), diagnostics);
        }
        ComponentReply::Err {
            #[cfg(not(target_arch = "wasm32"))]
            descriptor,
            diagnostics: guest_diags,
        } => {
            #[cfg(not(target_arch = "wasm32"))]
            if let Some(desc) = descriptor
                && let Err(why) = handshake(pin, &desc, &prepared.request.target)
            {
                diagnostics.push(protocol_error(why));
                return (ValidatedWasmExport::default(), diagnostics);
            }
            for d in &guest_diags {
                diagnostics.push(map_diag(d));
            }
            if !diagnostics.iter().any(|d| d.severity == Severity::Error) {
                diagnostics.push(protocol_error("backend refused the Wasm export".into()));
            }
            return (ValidatedWasmExport::default(), diagnostics);
        }
        ComponentReply::Ok {
            #[cfg(not(target_arch = "wasm32"))]
            descriptor,
            mut result,
            artifact_ranges,
            artifact_bytes_b64,
        } => {
            #[cfg(not(target_arch = "wasm32"))]
            if let Some(desc) = descriptor
                && let Err(why) = handshake(pin, &desc, &prepared.request.target)
            {
                diagnostics.push(protocol_error(why));
                return (ValidatedWasmExport::default(), diagnostics);
            }
            if let Some(ranges) = artifact_ranges {
                if ranges.len() != result.artifacts.len() {
                    diagnostics.push(protocol_error(
                        "artifact range table length differs from artifact count".into(),
                    ));
                    return (ValidatedWasmExport::default(), diagnostics);
                }
                for (artifact, (offset, len)) in result.artifacts.iter_mut().zip(ranges) {
                    let Some(end) = offset.checked_add(len) else {
                        diagnostics.push(protocol_error(format!(
                            "artifact byte range overflow for `{}`",
                            artifact.path
                        )));
                        return (ValidatedWasmExport::default(), diagnostics);
                    };
                    if offset > end || end > artifact_blob.len() {
                        diagnostics.push(protocol_error(format!(
                            "artifact byte range [{offset}, {len}] out of bounds for `{}`",
                            artifact.path
                        )));
                        return (ValidatedWasmExport::default(), diagnostics);
                    }
                    artifact.bytes = artifact_blob[offset..end].to_vec();
                }
            } else if let Some(encoded) = artifact_bytes_b64 {
                if encoded.len() != result.artifacts.len() {
                    diagnostics.push(protocol_error(
                        "artifact byte table length differs from artifact count".into(),
                    ));
                    return (ValidatedWasmExport::default(), diagnostics);
                }
                for (artifact, b64) in result.artifacts.iter_mut().zip(encoded) {
                    match base64_decode(&b64) {
                        Ok(bytes) => artifact.bytes = bytes,
                        Err(why) => {
                            diagnostics.push(protocol_error(format!(
                                "invalid base64 payload for `{}`: {why}",
                                artifact.path
                            )));
                            return (ValidatedWasmExport::default(), diagnostics);
                        }
                    }
                }
            }
            result
        }
    };

    let deny_step = |_step: &flick_backend::ToolchainStep| {
        Err("browser host executes no toolchain steps".to_owned())
    };
    let deny_launch = |_launch: &flick_backend::Launch| {
        Err("browser host executes no native launches".to_owned())
    };
    let policy = Policy {
        toolchains: &[],
        environment: &[],
        reserved_paths: &[],
        authorize_step: &deny_step,
        authorize_launch: &deny_launch,
        limits: Limits::default(),
    };
    let mut declared = match DeclaredInputs::new(&prepared.request.inputs, |id| {
        prepared.inputs.get(id).cloned()
    }) {
        Ok(d) => d,
        Err(why) => {
            diagnostics.push(protocol_error(why));
            return (ValidatedWasmExport::default(), diagnostics);
        }
    };

    if result
        .diagnostics
        .iter()
        .any(|d| d.severity == BackendSeverity::Error)
    {
        for d in &result.diagnostics {
            diagnostics.push(map_diag(d));
        }
        return (ValidatedWasmExport::default(), diagnostics);
    }

    if let Err(why) = validate_result(&prepared.request, &result, &policy, &mut declared) {
        diagnostics.push(protocol_error(why));
        return (ValidatedWasmExport::default(), diagnostics);
    }

    for d in &result.diagnostics {
        diagnostics.push(map_diag(d));
    }

    let mut out = ValidatedWasmExport::default();
    for artifact in result.artifacts.drain(..) {
        match artifact.kind {
            ArtifactKind::Object => {
                if !Path::new(&artifact.path)
                    .extension()
                    .is_some_and(|ext| ext.eq_ignore_ascii_case("wasm"))
                {
                    diagnostics.push(protocol_error(format!(
                        "binary browser artifact `{}` must have `.wasm` extension",
                        artifact.path
                    )));
                    return (ValidatedWasmExport::default(), diagnostics);
                }
                if artifact.bytes.len() > MAX_WASM_OUTPUT_BYTES {
                    diagnostics.push(protocol_error(format!(
                        "Wasm artifact `{}` exceeds {MAX_WASM_OUTPUT_BYTES}-byte browser limit",
                        artifact.path
                    )));
                    return (ValidatedWasmExport::default(), diagnostics);
                }
                if artifact.bytes.len() < WASM_BINARY_MAGIC.len()
                    || &artifact.bytes[..8] != WASM_BINARY_MAGIC
                {
                    diagnostics.push(protocol_error(format!(
                        "Wasm artifact `{}` is missing WebAssembly binary header",
                        artifact.path
                    )));
                    return (ValidatedWasmExport::default(), diagnostics);
                }
                if out.wasm_bytes.is_some() {
                    diagnostics.push(protocol_error(
                        "Wasm export returned more than one `.wasm` binary artifact".into(),
                    ));
                    return (ValidatedWasmExport::default(), diagnostics);
                }
                out.wasm_bytes = Some(artifact.bytes);
            }
            ArtifactKind::Source => {
                let Ok(text) = String::from_utf8(artifact.bytes) else {
                    diagnostics.push(protocol_error(format!(
                        "source artifact `{}` is not valid UTF-8",
                        artifact.path
                    )));
                    return (ValidatedWasmExport::default(), diagnostics);
                };
                if Path::new(&artifact.path)
                    .extension()
                    .is_some_and(|ext| ext.eq_ignore_ascii_case("ll"))
                {
                    out.llvm_ir = Some(text);
                }
            }
            ArtifactKind::Metadata => {
                let Ok(text) = String::from_utf8(artifact.bytes) else {
                    diagnostics.push(protocol_error(format!(
                        "metadata artifact `{}` is not valid UTF-8",
                        artifact.path
                    )));
                    return (ValidatedWasmExport::default(), diagnostics);
                };
                if artifact.path == "exports.json" {
                    out.exports_json = Some(text);
                }
            }
            ArtifactKind::SourceMap => {
                let Ok(text) = String::from_utf8(artifact.bytes) else {
                    diagnostics.push(protocol_error(format!(
                        "source map artifact `{}` is not valid UTF-8",
                        artifact.path
                    )));
                    return (ValidatedWasmExport::default(), diagnostics);
                };
                out.sourcemap_json = Some(text);
            }
            other => {
                diagnostics.push(protocol_error(format!(
                    "browser Wasm export refuses artifact kind `{other:?}` for `{}`",
                    artifact.path
                )));
                return (ValidatedWasmExport::default(), diagnostics);
            }
        }
    }
    (out, diagnostics)
}

/// Parses and validates a worker reply JSON + binary artifact blob into the
/// browser Wasm export result envelope.
pub(crate) fn finish_wasm_export_json(
    prepared: Option<&PreparedEmit>,
    profile: &str,
    result_json: &str,
    artifact_blob: &[u8],
    encode_diags: impl Fn(&[Diagnostic]) -> serde_json::Value,
) -> String {
    let empty_with = |diag: Diagnostic| {
        serde_json::json!({
            "llvm_ir": null,
            "exports_json": null,
            "sourcemap_json": null,
            "wasm_b64": null,
            "wasm_bytes": 0,
            "diagnostics": encode_diags(&[diag]),
        })
        .to_string()
    };
    let Some(prepared) = prepared else {
        return empty_with(Diagnostic::new(
            codes::P013,
            Severity::Error,
            "finish_wasm_export called without a matching prepare_wasm_export",
        ));
    };
    if prepared.profile != profile {
        return empty_with(Diagnostic::new(
            codes::P013,
            Severity::Error,
            "finish_wasm_export profile differs from prepare_wasm_export",
        ));
    }
    let reply = match ComponentReply::from_json_str(result_json) {
        Ok(reply) => reply,
        Err(error) => ComponentReply::TransportError {
            message: format!("invalid Wasm export worker reply JSON: {error}"),
        },
    };
    let (out, diagnostics) = finish_wasm_binary(prepared, reply, artifact_blob);
    let failed = diagnostics.iter().any(|d| d.severity == Severity::Error);
    let wasm_len = if failed {
        0
    } else {
        out.wasm_bytes.as_ref().map_or(0, Vec::len)
    };
    let wasm_b64 = if failed {
        None
    } else {
        out.wasm_bytes.as_deref().map(super::support::base64_encode)
    };
    serde_json::json!({
        "llvm_ir": if failed { None } else { out.llvm_ir },
        "exports_json": if failed { None } else { out.exports_json },
        "sourcemap_json": if failed { None } else { out.sourcemap_json },
        "wasm_b64": wasm_b64,
        "wasm_bytes": wasm_len,
        "diagnostics": encode_diags(&diagnostics),
    })
    .to_string()
}
