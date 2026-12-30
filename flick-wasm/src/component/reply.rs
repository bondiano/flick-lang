//! Wire reply types and manual JSON parsing for `flick:backend@0.1.0` worker messages.

use std::collections::BTreeMap;

#[cfg(not(target_arch = "wasm32"))]
use flick_backend::Descriptor;
use flick_backend::{
    BackendId, BackendPin, BuildRequest, BuildResult, Diagnostic as BackendDiagnostic,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;

/// The checked-in pin of the official `flick/js` component.
const JS_BACKEND_PIN_JSON: &str = include_str!("../../../backends/js/package/backend.json");
/// The checked-in pin of the official `flick/native` component.
const NATIVE_BACKEND_PIN_JSON: &str = include_str!("../../../backends/native/package/backend.json");

#[derive(Deserialize)]
struct PinFile {
    identity: PinIdentity,
    sha256: String,
}

#[derive(Deserialize)]
struct PinIdentity {
    id: String,
    version: String,
}

fn parse_pin(raw: &str) -> BackendPin {
    let parsed: PinFile = serde_json::from_str(raw).expect("checked-in backend.json is valid");
    BackendPin {
        identity: BackendId {
            id: parsed.identity.id,
            version: parsed.identity.version,
        },
        sha256: parsed.sha256,
    }
}

pub(crate) fn js_backend_pin() -> BackendPin {
    parse_pin(JS_BACKEND_PIN_JSON)
}

pub(crate) fn native_backend_pin() -> BackendPin {
    parse_pin(NATIVE_BACKEND_PIN_JSON)
}

/// JSON payload returned by `Session::prepare_emit`.
#[derive(Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub(crate) enum PrepareReply {
    /// Frontend diagnostics already failed; no backend component call is needed.
    Done { emitted: Value },
    /// Ready to invoke the pinned `flick/js` component with `request` and `prepared_blob`.
    Ready {
        pin: BackendPin,
        request: Box<BuildRequest>,
        program_range: [usize; 2],
        input_ranges: BTreeMap<String, [usize; 2]>,
    },
}

/// JSON payload passed into `Session::finish_emit` / `finish_emit_with_bytes`.
pub(crate) enum ComponentReply {
    Ok {
        #[cfg(not(target_arch = "wasm32"))]
        descriptor: Option<Descriptor>,
        result: BuildResult,
        /// Byte `[offset, len]` ranges inside the transferable `artifact_blob`.
        artifact_ranges: Option<Vec<(usize, usize)>>,
        /// Base64-encoded bytes aligned 1:1 with `result.artifacts` (fallback when `artifact_ranges` is absent).
        artifact_bytes_b64: Option<Vec<String>>,
    },
    Err {
        #[cfg(not(target_arch = "wasm32"))]
        descriptor: Option<Descriptor>,
        diagnostics: Vec<BackendDiagnostic>,
    },
    TransportError {
        message: String,
    },
}

#[derive(Deserialize)]
struct RawComponentReply {
    status: String,
    #[cfg(not(target_arch = "wasm32"))]
    descriptor: Option<Descriptor>,
    result: Option<BuildResult>,
    artifact_ranges: Option<Vec<(usize, usize)>>,
    artifact_bytes_b64: Option<Vec<String>>,
    diagnostics: Option<Vec<BackendDiagnostic>>,
    message: Option<String>,
}

impl ComponentReply {
    /// Parses `ComponentReply` via a flat struct without `#[serde(tag = "...")]`
    /// or `serde_json::from_value`, avoiding both `serde`'s `ContentDeserializer`
    /// and `serde_json::value::Deserializer` instantiations on `wasm32`.
    pub(crate) fn from_json_str(raw: &str) -> Result<Self, String> {
        let parsed: RawComponentReply = serde_json::from_str(raw).map_err(|err| err.to_string())?;
        match parsed.status.as_str() {
            "ok" => {
                let result = parsed
                    .result
                    .ok_or_else(|| "missing field `result`".to_owned())?;
                Ok(Self::Ok {
                    #[cfg(not(target_arch = "wasm32"))]
                    descriptor: parsed.descriptor,
                    result,
                    artifact_ranges: parsed.artifact_ranges,
                    artifact_bytes_b64: parsed.artifact_bytes_b64,
                })
            }
            "err" => {
                let diagnostics = parsed
                    .diagnostics
                    .ok_or_else(|| "missing field `diagnostics`".to_owned())?;
                Ok(Self::Err {
                    #[cfg(not(target_arch = "wasm32"))]
                    descriptor: parsed.descriptor,
                    diagnostics,
                })
            }
            "transport_error" => {
                let message = parsed
                    .message
                    .ok_or_else(|| "missing field `message`".to_owned())?;
                Ok(Self::TransportError { message })
            }
            other => Err(format!("unknown status `{other}`")),
        }
    }
}
