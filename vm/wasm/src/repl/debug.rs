//! The browser REPL's debugger wasm-bindgen bridge over
//! [`flick_vm::repl_host::ReplHost`].

use flick_core::repl::debug_command::parse;
use flick_core::repl::{PrintLimits, TypePrintContext};
use flick_vm::repl_host::{
    DebugCommandReply, DebugSourceInfo, DebugSourceInput, FrameEvalRequest,
    resolve_qualified_break_target,
};
use flick_vm::session::{EvalOutcome, PrintableEvalOutcome};
use serde::Deserialize;
use serde_json::json;
use wasm_bindgen::prelude::*;

use crate::config::encode_eval_outcome;
use crate::wire::{
    NameJson, PrintLimitsJson, TypeDescriptorJson, apply_type_descriptor,
    decode_memory_program_b64, encode_wire_value,
};

use super::ReplVmSession;

#[derive(Debug, Deserialize)]
struct SourceJson {
    file: u32,
    path: String,
    starts: Vec<u32>,
    #[serde(default)]
    input: Option<InputJson>,
}

#[derive(Debug, Deserialize)]
struct InputJson {
    file: u32,
    runs: Vec<(u32, u32, u32)>,
}

#[derive(Deserialize)]
struct FrameEvalJson {
    entry: NameJson,
    names: Vec<String>,
    #[serde(default)]
    type_descriptor: Option<TypeDescriptorJson>,
    #[serde(default)]
    limits: Option<PrintLimitsJson>,
}

fn answer(result: Result<String, String>) -> String {
    match result {
        Ok(text) => json!({ "ok": true, "text": text }),
        Err(message) => json!({ "ok": false, "message": message }),
    }
    .to_string()
}

#[wasm_bindgen]
impl ReplVmSession {
    /// Tells the debugger the compiler's sources, `[{ file, path, starts,
    /// input }]` (see `ReplSession::debug_sources`): it steps by their lines
    /// and shows places in them.
    ///
    /// # Errors
    /// The JSON is malformed.
    pub fn debug_set_sources(&mut self, sources_json: &str) -> Result<(), JsValue> {
        let sources: Vec<SourceJson> = serde_json::from_str(sources_json)
            .map_err(|err| JsValue::from_str(&format!("invalid sources JSON: {err}")))?;
        self.host
            .set_debug_sources(sources.into_iter().map(|source| DebugSourceInfo {
                file: source.file,
                path: source.path,
                starts: source.starts,
                input: source.input.map(|input| DebugSourceInput {
                    file: input.file,
                    runs: input.runs,
                }),
            }));
        Ok(())
    }

    /// Whether phrases run where breakpoints can stop them.
    #[must_use]
    pub fn debugging(&self) -> bool {
        self.host.debugging()
    }

    /// Where the paused phrase stopped, `Module.fn:42`.
    #[must_use]
    pub fn debug_location(&self) -> Option<String> {
        self.host.debug_location().map(str::to_owned)
    }

    /// Runs a debugger command as `ReplSession::debug_command` resolved it:
    /// `{ ok: true, text }` or `{ ok: false, message }`; a resume answers
    /// `{ ok: true, resume: true }`, after which `step_phrase` runs the
    /// phrase on, and `:abort` `{ ok: true, abort: true }`.
    pub fn debug_command(&mut self, input: &str) -> String {
        let input = input.trim();
        let (cmd, rest) = input.split_once(char::is_whitespace).unwrap_or((input, ""));
        let command = match parse(cmd, rest) {
            Some(Ok(command)) => command,
            Some(Err(usage)) => return answer(Err(usage)),
            None => return answer(Err(format!("not a debugger command: {input}"))),
        };
        match self
            .host
            .debug_command(command, |_, target| resolve_qualified_break_target(target))
        {
            DebugCommandReply::Output(text) => answer(Ok(text)),
            DebugCommandReply::Resume => json!({ "ok": true, "resume": true }).to_string(),
            DebugCommandReply::Abort => json!({ "ok": true, "abort": true }).to_string(),
            DebugCommandReply::Error(message) => answer(Err(message)),
        }
    }

    /// A phrase at a stop as the function the compiler checks:
    /// `{ ok: true, source, names }` or `{ ok: false, message }`.
    #[must_use]
    pub fn debug_frame_function(&self, input: &str) -> String {
        match self.host.debug_frame_function(input, true) {
            Ok((source, names)) => {
                json!({ "ok": true, "source": source, "names": names }).to_string()
            }
            Err(message) => answer(Err(message)),
        }
    }

    /// Applies the frame function `ReplSession::compile_in_frame` checked
    /// (`request_json`: `{ entry, names, type_descriptor, limits }`) to
    /// copies of the selected frame's values: an outcome as `step_phrase`
    /// completes with.
    pub fn debug_eval_in_frame(&mut self, cbor_b64: &str, request_json: &str) -> String {
        let fault = |message: String| {
            encode_eval_outcome(&EvalOutcome::Fault {
                message,
                stdout: String::new(),
            })
        };
        let request: FrameEvalJson = match serde_json::from_str(request_json) {
            Ok(request) => request,
            Err(err) => return fault(format!("invalid frame phrase JSON: {err}")).to_string(),
        };
        let program = match decode_memory_program_b64(cbor_b64) {
            Ok(program) => program,
            Err(err) => return fault(err).to_string(),
        };
        let entry = request.entry.into_name();
        let limits = request.limits.map_or_else(PrintLimits::default, Into::into);
        let outcome = self.host.eval_in_active_frame(
            &FrameEvalRequest {
                program: &program,
                entry: &entry,
                names: &request.names,
                value_type: None,
                type_ctx: &TypePrintContext::default(),
                limits: &limits,
            },
            None,
        );
        match outcome {
            PrintableEvalOutcome::Value { value, stdout } => {
                let masked = apply_type_descriptor(value, request.type_descriptor.as_ref());
                json!({ "kind": "value", "wireValue": encode_wire_value(&masked), "stdout": stdout })
            }
            PrintableEvalOutcome::Other(outcome) => encode_eval_outcome(&outcome),
        }
        .to_string()
    }
}
