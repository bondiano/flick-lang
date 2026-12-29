//! Bounded REPL response rendering and JSON diagnostic fallback formatting.

use std::io::{self, Write};

use flick_core::diagnostics::render as diag_render;
use serde::Serialize;

use super::engine::{EngineResponse, ReplEngine, StructuredDiag};
use super::output::OutputBuffer;
use super::{DispatchOutcome, DispatchState};
use crate::args::DiagnosticsFormat;

pub(super) fn write_notices<WErr: Write>(notices: &[String], stderr: &mut WErr) -> io::Result<()> {
    for notice in notices {
        writeln!(stderr, "{notice}")?;
    }
    if !notices.is_empty() {
        stderr.flush()?;
    }
    Ok(())
}

pub(super) fn write_error_message<WErr: Write>(
    state: &DispatchState,
    stderr: &mut WErr,
    message: &str,
) -> io::Result<()> {
    match state.diagnostics {
        DiagnosticsFormat::Human => writeln!(stderr, "{message}"),
        DiagnosticsFormat::Json => {
            write_json_fallback(stderr, None, "error", &strip_ansi(message), None)
        }
    }
}

pub(super) fn finish_response<E, WOut, WErr>(
    engine: &E,
    response: EngineResponse,
    interrupt_note: Option<&str>,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine + ?Sized,
    WOut: Write,
    WErr: Write,
{
    let errored = matches!(
        response,
        EngineResponse::TypedError { .. }
            | EngineResponse::UnhandledEffect { .. }
            | EngineResponse::Error { .. }
    );
    if let EngineResponse::Output { result, .. } = &response {
        state.last_result.clone_from(result);
    }
    let last_diags = if state.diagnostics == DiagnosticsFormat::Json
        && matches!(response, EngineResponse::Error { .. })
    {
        engine.last_diagnostics()
    } else {
        Vec::new()
    };
    write_response(
        response,
        interrupt_note,
        &last_diags,
        state.diagnostics,
        &mut state.output,
        stdout,
        stderr,
    )?;
    if errored {
        return Ok(record_error(state));
    }
    Ok(DispatchOutcome::Continue)
}

pub(super) fn record_error(state: &mut DispatchState) -> DispatchOutcome {
    state.had_error = true;
    state.last_failed = true;
    if state.stop_on_error() {
        DispatchOutcome::Quit
    } else {
        DispatchOutcome::Continue
    }
}

fn write_response<WOut: Write, WErr: Write>(
    response: EngineResponse,
    interrupt_note: Option<&str>,
    last_diags: &[StructuredDiag],
    diagnostics_format: DiagnosticsFormat,
    output: &mut OutputBuffer,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> io::Result<()> {
    match response {
        EngineResponse::Output {
            stdout: captured,
            result,
        } => {
            output.write_stdout(&captured, stdout)?;
            if let Some(line) = result {
                writeln!(stdout, "{line}")?;
            }
            stdout.flush()?;
        }
        EngineResponse::TypedError {
            stdout: captured,
            message,
        } => {
            output.write_stdout(&captured, stdout)?;
            stdout.flush()?;
            match diagnostics_format {
                DiagnosticsFormat::Human => writeln!(stderr, "error: {message}")?,
                DiagnosticsFormat::Json => {
                    let clean = format!("error: {}", strip_ansi(&message));
                    write_json_fallback(stderr, None, "error", &clean, None)?;
                }
            }
            stderr.flush()?;
        }
        EngineResponse::UnhandledEffect {
            stdout: captured,
            hint,
            ..
        } => {
            output.write_stdout(&captured, stdout)?;
            stdout.flush()?;
            match diagnostics_format {
                DiagnosticsFormat::Human => writeln!(stderr, "{hint}")?,
                DiagnosticsFormat::Json => {
                    write_json_fallback(stderr, None, "error", &strip_ansi(&hint), None)?;
                }
            }
            stderr.flush()?;
        }
        EngineResponse::Interrupted { stdout: captured } => {
            output.write_stdout(&captured, stdout)?;
            stdout.flush()?;
            let line = match interrupt_note {
                Some(note) => format!("interrupted ({note})"),
                None => "interrupted".to_owned(),
            };
            match diagnostics_format {
                DiagnosticsFormat::Human => writeln!(stderr, "{line}")?,
                DiagnosticsFormat::Json => {
                    write_json_fallback(stderr, None, "error", &strip_ansi(&line), None)?;
                }
            }
            stderr.flush()?;
        }
        EngineResponse::Error {
            stdout: captured,
            message,
        } => {
            output.write_stdout(&captured, stdout)?;
            stdout.flush()?;
            match diagnostics_format {
                DiagnosticsFormat::Human => writeln!(stderr, "{message}")?,
                DiagnosticsFormat::Json => {
                    if last_diags.is_empty() {
                        write_json_fallback(stderr, None, "error", &strip_ansi(&message), None)?;
                    } else {
                        for diag in last_diags {
                            if let Some(line) = &diag.json {
                                writeln!(stderr, "{line}")?;
                            } else {
                                write_json_fallback(
                                    stderr,
                                    Some(&diag.code),
                                    diag.severity,
                                    &diag.message,
                                    Some(JsonRange {
                                        start: diag.start,
                                        end: diag.end,
                                    }),
                                )?;
                            }
                        }
                    }
                }
            }
            stderr.flush()?;
        }
    }
    Ok(())
}

#[derive(Serialize)]
struct JsonRange {
    start: u32,
    end: u32,
}

#[derive(Serialize)]
#[serde(rename_all = "kebab-case")]
struct FallbackJsonDiag<'a> {
    schema_version: u32,
    #[serde(rename = "type")]
    kind: &'static str,
    code: Option<&'a str>,
    severity: &'a str,
    message: &'a str,
    path: Option<&'a str>,
    range: Option<JsonRange>,
    related: [(); 0],
    fixes: [(); 0],
}

fn write_json_fallback<WErr: Write>(
    stderr: &mut WErr,
    code: Option<&str>,
    severity: &str,
    message: &str,
    range: Option<JsonRange>,
) -> io::Result<()> {
    let event = FallbackJsonDiag {
        schema_version: diag_render::SCHEMA_VERSION,
        kind: "diagnostic",
        code,
        severity,
        message,
        path: None,
        range,
        related: [],
        fixes: [],
    };
    let line = serde_json::to_string(&event).expect("fallback diagnostic serializes");
    writeln!(stderr, "{line}")
}

fn strip_ansi(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    let mut chars = input.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\x1b' && chars.peek() == Some(&'[') {
            let _ = chars.next();
            for c in chars.by_ref() {
                if ('@'..='~').contains(&c) {
                    break;
                }
            }
        } else {
            out.push(ch);
        }
    }
    out
}
