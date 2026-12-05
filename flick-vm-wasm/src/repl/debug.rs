//! The browser REPL's debugger on the VM's side: breakpoints, the stops of
//! the cooperative phrase, its stack and frames, and phrases run in a
//! frame. `flick-wasm` resolves what a command names, and both REPLs print
//! through `flick_vm::debug::report`.

use std::collections::BTreeMap;
use std::mem;

use flick_core::ir::memory::Name;
use flick_core::repl::debug_command::{BreakTarget, DebugCommand, Resume, parse};
use flick_core::repl::{PrintLimits, TypePrintContext};
use flick_vm::debug::repl::ReplBreakpoints;
use flick_vm::debug::report::{self, Place};
use flick_vm::debug::{BreakpointSpec, DebugFrame, DebugSnapshot, StepMode, StopReason};
use flick_vm::session::{EvalOutcome, PrintableEvalOutcome};
use serde::Deserialize;
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

use crate::config::encode_eval_outcome;
use crate::wire::{
    NameJson, PrintLimitsJson, TypeDescriptorJson, apply_type_descriptor,
    decode_memory_program_b64, encode_wire_value,
};

use super::ReplVmSession;

/// The breakpoints of the session and the state of the phrase a stop paused.
#[derive(Debug, Default)]
pub(super) struct WebDebugger {
    breakpoints: ReplBreakpoints,
    /// The compiler's sources, by file id.
    sources: BTreeMap<u32, SourceJson>,
    /// The frame `:frame` selected, innermost first.
    frame: usize,
    /// Program output of the paused phrase already shown at stops.
    printed: usize,
    /// `Module.fn:42` while a phrase is paused.
    location: Option<String>,
    /// What `:finish` shows the returned value as.
    finish_ty: Option<String>,
}

#[derive(Debug, Deserialize)]
struct SourceJson {
    file: u32,
    path: String,
    starts: Vec<u32>,
    /// For a phrase's module, where its text came from in the phrase.
    #[serde(default)]
    input: Option<InputJson>,
}

#[derive(Debug, Deserialize)]
struct InputJson {
    file: u32,
    /// (module offset, input offset, length).
    runs: Vec<(u32, u32, u32)>,
}

/// The 0-based line of `starts` that holds byte `offset`.
fn line_of(starts: &[u32], offset: u32) -> u32 {
    let line = starts
        .partition_point(|&start| start <= offset)
        .saturating_sub(1);
    u32::try_from(line).unwrap_or(u32::MAX)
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

impl WebDebugger {
    pub(super) fn breakpoint_count(mut self) -> usize {
        self.breakpoints.take().len()
    }

    /// Where a frame is, as the terminal REPL's session resolves it: a line
    /// of a phrase's module shows as the phrase's line it came from.
    fn place(&self, frame: &DebugFrame) -> Option<Place> {
        let span = frame.span?;
        let source = self.sources.get(&span.file)?;
        let Some(input) = &source.input else {
            return report::shown_place(source.path.clone(), line_of(&source.starts, span.start));
        };
        let phrase = self.sources.get(&input.file)?;
        let run = (input.runs.iter()).find(|&&(at, _, len)| {
            span.start >= at
                && (span.start < at + len || (span.start == span.end && span.start == at + len))
        });
        // A generated line, which no run covers, shows as the phrase's second.
        let line = run.map_or(1, |&(at, from, _)| {
            line_of(&phrase.starts, from + span.start - at)
        });
        report::shown_place(phrase.path.clone(), line)
    }

    /// Forgets the paused phrase, which finished or was abandoned.
    pub(super) fn finish(&mut self, outcome: &mut Value) {
        let printed = mem::take(&mut self.printed);
        if let Some(Value::String(stdout)) = outcome.get_mut("stdout") {
            stdout.drain(..printed.min(stdout.len()));
        }
        self.frame = 0;
        self.location = None;
        self.finish_ty = None;
    }

    /// What `step_phrase` reports for a stop of the phrase in `snapshot`,
    /// whose output so far is `stdout`.
    pub(super) fn stop(
        &mut self,
        stop: &StopReason,
        snapshot: &DebugSnapshot,
        stdout: &str,
    ) -> Value {
        self.frame = 0;
        let shown = stdout.get(self.printed..).unwrap_or_default();
        self.printed = stdout.len();
        let top = snapshot.frames.first();
        let place = top.and_then(|frame| self.place(frame));
        self.location = top.map(|frame| report::location(frame, place.as_ref()));
        let number = match stop {
            StopReason::Breakpoint(vm) => self.breakpoints.number(*vm),
            _ => 0,
        };
        let finish_ty = self.finish_ty.take();
        let text =
            report::stop_report(stop, number, snapshot, place.as_ref(), finish_ty.as_deref());
        json!({ "status": "stopped", "report": text, "location": self.location, "stdout": shown })
    }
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
        for source in sources {
            self.inner
                .set_source_lines(source.file, source.starts.clone());
            self.debugger.sources.insert(source.file, source);
        }
        Ok(())
    }

    /// Whether phrases run where breakpoints can stop them.
    #[must_use]
    pub fn debugging(&self) -> bool {
        !self.inner.breakpoints().is_empty() || self.inner.break_on_failure()
    }

    /// Where the paused phrase stopped, `Module.fn:42`.
    #[must_use]
    pub fn debug_location(&self) -> Option<String> {
        self.debugger.location.clone()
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
        let paused = self.inner.active_stop().is_some();
        match command {
            DebugCommand::Break(target) => {
                let spec = match &target {
                    BreakTarget::Error => None,
                    BreakTarget::Function(name) => {
                        let (module, function) = name.rsplit_once('.').unwrap_or(("", name));
                        Some(BreakpointSpec::Function(Name::new(module, function)))
                    }
                    BreakTarget::Operation { effect, op } => Some(BreakpointSpec::Operation {
                        effect: effect.clone(),
                        op: op.clone(),
                    }),
                    BreakTarget::Line { file, .. } => {
                        return answer(Err(format!("no loaded module was read from `{file}`")));
                    }
                };
                answer((self.debugger.breakpoints).add(&mut self.inner, target, spec))
            }
            DebugCommand::Breaks => answer(Ok(self.debugger.breakpoints.list())),
            DebugCommand::Delete(id) => {
                answer(self.debugger.breakpoints.delete(&mut self.inner, id))
            }
            _ if !paused => answer(Err("no phrase is paused".to_owned())),
            DebugCommand::Resume(resume) => {
                let mode = match resume {
                    Resume::Continue => StepMode::Continue,
                    Resume::Step => StepMode::Into,
                    Resume::Next => StepMode::Over,
                    Resume::Finish => StepMode::Out,
                };
                self.debugger.finish_ty = (mode == StepMode::Out)
                    .then(|| self.inner.active_debug_snapshot(0))
                    .flatten()
                    .and_then(|snapshot| snapshot.frames.into_iter().find(|f| !f.helper)?.result);
                self.inner.debug_active_eval(mode);
                json!({ "ok": true, "resume": true }).to_string()
            }
            DebugCommand::Abort => json!({ "ok": true, "abort": true }).to_string(),
            DebugCommand::Stack { handlers } => answer(self.with_snapshot(|debugger, snapshot| {
                let place = |frame: &DebugFrame| debugger.place(frame);
                Ok(report::stack(snapshot, debugger.frame, handlers, place))
            })),
            DebugCommand::Frame(index) => answer(self.with_snapshot(|debugger, snapshot| {
                let frame =
                    (snapshot.frames.get(index)).ok_or_else(|| format!("no frame {index}"))?;
                debugger.frame = index;
                Ok(report::frame_report(
                    index,
                    frame,
                    debugger.place(frame).as_ref(),
                ))
            })),
            DebugCommand::Locals => answer(self.with_snapshot(|debugger, snapshot| {
                let frame = (snapshot.frames.get(debugger.frame))
                    .ok_or_else(|| "no frame is selected".to_owned())?;
                Ok(report::locals(frame))
            })),
        }
    }

    /// A phrase at a stop as the function the compiler checks:
    /// `{ ok: true, source, names }` or `{ ok: false, message }`.
    #[must_use]
    pub fn debug_frame_function(&self, input: &str) -> String {
        let Some(snapshot) = self.inner.active_debug_snapshot(self.debugger.frame) else {
            return answer(Err("no phrase is paused".to_owned()));
        };
        let Some(frame) = snapshot.frames.get(self.debugger.frame) else {
            return answer(Err("no frame is selected".to_owned()));
        };
        let (source, names) = report::frame_function(frame, input, true);
        json!({ "ok": true, "source": source, "names": names }).to_string()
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
        let limits = request.limits.map_or_else(PrintLimits::default, Into::into);
        let outcome = self.inner.eval_in_active_frame(
            &program,
            &request.entry.into_name(),
            self.debugger.frame,
            &request.names,
            None,
            &TypePrintContext::default(),
            &limits,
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

impl ReplVmSession {
    fn with_snapshot(
        &mut self,
        show: impl FnOnce(&mut WebDebugger, &DebugSnapshot) -> Result<String, String>,
    ) -> Result<String, String> {
        let snapshot = (self.inner.active_debug_snapshot(self.debugger.frame))
            .ok_or_else(|| "no phrase is paused".to_owned())?;
        show(&mut self.debugger, &snapshot)
    }
}
