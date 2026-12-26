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

impl ComponentReply {
    /// Parses `ComponentReply` manually from JSON without `#[serde(tag = "...")]`
    /// so `serde::private::de::content::ContentDeserializer` is not instantiated.
    pub(crate) fn from_json_str(raw: &str) -> Result<Self, String> {
        let Value::Object(mut map) =
            serde_json::from_str::<Value>(raw).map_err(|err| err.to_string())?
        else {
            return Err("expected JSON object".to_owned());
        };
        let status = map
            .get("status")
            .and_then(Value::as_str)
            .ok_or_else(|| "missing or non-string field `status`".to_owned())?
            .to_owned();
        match status.as_str() {
            "ok" => {
                #[cfg(not(target_arch = "wasm32"))]
                let descriptor = match map.remove("descriptor") {
                    None | Some(Value::Null) => None,
                    Some(val) => Some(
                        serde_json::from_value(val)
                            .map_err(|err| format!("invalid `descriptor`: {err}"))?,
                    ),
                };
                let result_val = map
                    .remove("result")
                    .ok_or_else(|| "missing field `result`".to_owned())?;
                let result: BuildResult = serde_json::from_value(result_val)
                    .map_err(|err| format!("invalid `result`: {err}"))?;
                let artifact_ranges = match map.remove("artifact_ranges") {
                    None | Some(Value::Null) => None,
                    Some(val) => Some(parse_artifact_ranges(val)?),
                };
                let artifact_bytes_b64 = match map.remove("artifact_bytes_b64") {
                    None | Some(Value::Null) => None,
                    Some(val) => Some(
                        serde_json::from_value(val)
                            .map_err(|err| format!("invalid `artifact_bytes_b64`: {err}"))?,
                    ),
                };
                Ok(Self::Ok {
                    #[cfg(not(target_arch = "wasm32"))]
                    descriptor,
                    result,
                    artifact_ranges,
                    artifact_bytes_b64,
                })
            }
            "err" => {
                #[cfg(not(target_arch = "wasm32"))]
                let descriptor = match map.remove("descriptor") {
                    None | Some(Value::Null) => None,
                    Some(val) => Some(
                        serde_json::from_value(val)
                            .map_err(|err| format!("invalid `descriptor`: {err}"))?,
                    ),
                };
                let diags_val = map
                    .remove("diagnostics")
                    .ok_or_else(|| "missing field `diagnostics`".to_owned())?;
                let diagnostics: Vec<BackendDiagnostic> = serde_json::from_value(diags_val)
                    .map_err(|err| format!("invalid `diagnostics`: {err}"))?;
                Ok(Self::Err {
                    #[cfg(not(target_arch = "wasm32"))]
                    descriptor,
                    diagnostics,
                })
            }
            "transport_error" => {
                let msg_val = map
                    .remove("message")
                    .ok_or_else(|| "missing field `message`".to_owned())?;
                let Value::String(message) = msg_val else {
                    return Err("invalid field `message`: expected string".to_owned());
                };
                Ok(Self::TransportError { message })
            }
            other => Err(format!("unknown status `{other}`")),
        }
    }
}

fn parse_artifact_ranges(value: Value) -> Result<Vec<(usize, usize)>, String> {
    let Value::Array(items) = value else {
        return Err("invalid `artifact_ranges`: expected array".to_owned());
    };
    let mut ranges = Vec::with_capacity(items.len());
    for item in items {
        let Value::Array(pair) = item else {
            return Err("invalid `artifact_ranges` entry: expected [offset, len]".to_owned());
        };
        if pair.len() != 2 {
            return Err("invalid `artifact_ranges` entry: expected 2 elements".to_owned());
        }
        let offset_u64 = pair[0]
            .as_u64()
            .ok_or_else(|| "invalid `artifact_ranges` offset".to_owned())?;
        let len_u64 = pair[1]
            .as_u64()
            .ok_or_else(|| "invalid `artifact_ranges` len".to_owned())?;
        let offset = usize::try_from(offset_u64)
            .map_err(|_| "`artifact_ranges` offset overflows usize".to_owned())?;
        let len = usize::try_from(len_u64)
            .map_err(|_| "`artifact_ranges` len overflows usize".to_owned())?;
        ranges.push((offset, len));
    }
    Ok(ranges)
}
