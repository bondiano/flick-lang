//! Backend-neutral REPL loop (`BufRead` + `Write` + interrupt flag),
//! `--eval` runner, and shared command dispatch.

#[cfg(feature = "vm")]
pub mod attach;
pub mod backend_catalog;
pub mod backend_engine;
mod backend_engine_open;
mod backend_engine_trait;
mod backend_history;
#[cfg(feature = "vm")]
mod backend_pinned;
mod backend_prepare;
mod backend_replay;
pub mod backend_session;
pub mod backend_switch;
mod backend_switch_trait;
mod backend_types;
#[cfg(feature = "vm")]
mod bytecode;
#[cfg(feature = "vm")]
mod bytecode_ui;
pub mod compare;
pub mod completer;
mod completer_paths;
pub mod config;
#[cfg(test)]
mod conformance_tests;
pub(crate) use flick_core::repl::debug_command;
mod dispatch;
mod dispatch_inspect;
mod dispatch_response;
mod dispatch_runtime;
mod editing;
pub mod editor;
pub mod engine;
mod engine_types;
mod execution_start;
#[cfg(all(test, feature = "wasm-backends"))]
mod go_conformance_tests;
#[cfg(test)]
mod graph_tests;
mod hangup;
mod help;
pub mod highlighter;
pub mod history;
#[cfg(all(test, feature = "wasm-backends"))]
mod js_conformance_tests;
pub mod listen;
pub mod measure;
#[cfg(test)]
mod measure_tests;
pub mod output;
mod pager;
mod project_cmds;
mod promote_cmd;
pub mod recovery;
#[cfg(test)]
mod recovery_crash_tests;
#[cfg(test)]
mod recovery_tests;
pub mod replay;
pub mod session_io;
#[cfg(test)]
mod session_io_tests;
mod signature;
mod spinner;
mod terminal;
pub(crate) mod transcript;
#[cfg(test)]
mod transcript_tests;
mod tui;
pub mod validator;
pub mod view;
mod view_emit;
mod view_fold;
mod view_highlight;
#[cfg(test)]
mod view_tests;
#[cfg(feature = "vm")]
mod vm_breakpoints;
#[cfg(all(test, feature = "vm"))]
mod vm_breakpoints_machine_tests;
#[cfg(all(test, feature = "vm"))]
mod vm_breakpoints_tests;
#[cfg(feature = "vm")]
mod vm_debug;
#[cfg(feature = "vm")]
mod vm_debug_stops;
#[cfg(feature = "vm")]
pub mod vm_engine;
#[cfg(feature = "vm")]
mod vm_engine_compare;
#[cfg(feature = "vm")]
mod vm_engine_effects;
mod vm_errors;
#[cfg(feature = "vm")]
mod vm_image;
#[cfg(feature = "vm")]
mod vm_measure;
#[cfg(feature = "vm")]
mod vm_pinned;
#[cfg(feature = "vm")]
pub mod vm_project;
#[cfg(feature = "vm")]
mod vm_redef;
#[cfg(feature = "vm")]
mod vm_reload;
#[cfg(feature = "vm")]
mod vm_test;
#[cfg(feature = "vm")]
mod vm_watch;
pub mod watch;
pub mod watch_trace;
pub mod watches;
#[cfg(any(feature = "vm", test))]
pub mod worker;
#[cfg(any(feature = "vm", test))]
mod worker_dispatch;
#[cfg(any(feature = "vm", test))]
mod worker_engine;
#[cfg(any(feature = "vm", test))]
mod worker_helpers;
#[cfg(any(feature = "vm", test))]
mod worker_loop;

use std::io::{self, BufRead, Write};
use std::mem;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use reedline::ValidationResult;

use crate::args::DiagnosticsFormat;
pub use config::{EditModeKind, ReplConfig, SessionSettings};
pub(crate) use dispatch::dispatch_input;
pub use engine::ReplEngine;
pub use output::OutputBuffer;

/// Shared cancellation flag toggled by `SIGINT` or programmatic test harnesses.
pub type InterruptHandle = Arc<AtomicBool>;

/// Execution options for [`run_loop`] and [`run_eval_phrases`].
#[derive(Debug, Clone, Copy, Default)]
pub struct LoopOptions {
    pub interactive: bool,
    pub keep_going: bool,
    pub color: bool,
    pub timeout: Option<Duration>,
    pub diagnostics: DiagnosticsFormat,
}

/// Summary returned when a non-interactive or interactive REPL session finishes.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct RunSummary {
    pub had_error: bool,
}

/// Action returned by [`dispatch_input`] to the driving loop.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum DispatchOutcome {
    Continue,
    Quit,
    SwitchEditMode(EditModeKind),
    EditInput(String),
}

/// Interactive vs non-interactive error-handling mode for [`DispatchState`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SessionMode {
    Interactive,
    Batch { stop_on_error: bool },
}

/// Mutable per-session state shared by both interactive and non-interactive loops.
pub(crate) struct DispatchState {
    pub settings: SessionSettings,
    pub config_path: Option<PathBuf>,
    pub output: OutputBuffer,
    pub color: bool,
    pub diagnostics: DiagnosticsFormat,
    pub mode: SessionMode,
    pub had_error: bool,
    pub last_failed: bool,
    /// The printed result of the last phrase or command, if it had one.
    pub last_result: Option<String>,
    pub transcript: Vec<session_io::TranscriptEntry>,
    #[cfg(feature = "vm")]
    pub last_bytecode: Option<bytecode::BytecodeView>,
}

impl DispatchState {
    pub(crate) fn load(
        color: bool,
        interactive: bool,
        stop_on_error: bool,
        timeout: Option<Duration>,
    ) -> (Self, Option<String>) {
        let config_path = config::config_path();
        let (cfg, warn) = match config_path.as_deref() {
            Some(path) => config::load(path),
            None => (ReplConfig::default(), None),
        };
        let mode = if interactive {
            SessionMode::Interactive
        } else {
            SessionMode::Batch { stop_on_error }
        };
        (Self::new(cfg, config_path, color, mode, timeout), warn)
    }

    pub(crate) fn new(
        cfg: ReplConfig,
        config_path: Option<PathBuf>,
        color: bool,
        mode: SessionMode,
        timeout: Option<Duration>,
    ) -> Self {
        Self {
            settings: SessionSettings::new(cfg, timeout),
            config_path,
            output: OutputBuffer::new(),
            color,
            diagnostics: DiagnosticsFormat::Human,
            mode,
            had_error: false,
            last_failed: false,
            last_result: None,
            transcript: Vec::new(),
            #[cfg(feature = "vm")]
            last_bytecode: None,
        }
    }

    pub(crate) fn is_interactive(&self) -> bool {
        matches!(self.mode, SessionMode::Interactive)
    }

    pub(crate) fn stop_on_error(&self) -> bool {
        matches!(
            self.mode,
            SessionMode::Batch {
                stop_on_error: true
            }
        )
    }

    pub(crate) fn sync_engine<E: ReplEngine>(&self, engine: &mut E) {
        engine.set_print_options(self.settings.print_options(self.color));
        engine.set_max_value_bytes(self.settings.max_value_bytes);
        engine.set_timeout(self.settings.timeout);
        engine.set_replay_effects(self.settings.replay_effects);
        engine.set_redef_mode(self.settings.redef_mode);
    }
}

/// Evaluates a list of `--eval` phrases non-interactively in sequence.
pub fn run_eval_phrases<E, WOut, WErr>(
    engine: &mut E,
    phrases: &[String],
    stdout: &mut WOut,
    stderr: &mut WErr,
    options: &LoopOptions,
    interrupt: &InterruptHandle,
) -> io::Result<RunSummary>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    let (mut state, cfg_warn) =
        DispatchState::load(options.color, false, !options.keep_going, options.timeout);
    state.diagnostics = options.diagnostics;
    if let Some(warning) = cfg_warn {
        writeln!(stderr, "{warning}")?;
    }
    state.sync_engine(engine);
    if let Some((startup_err, fatal)) = engine.take_startup_error() {
        writeln!(stderr, "{startup_err}")?;
        stderr.flush()?;
        if fatal {
            let _ = engine.shutdown();
            return Ok(RunSummary { had_error: true });
        }
    }

    for phrase in phrases {
        match dispatch_input(engine, phrase, None, &mut state, stdout, stderr, interrupt)? {
            DispatchOutcome::Quit => break,
            DispatchOutcome::Continue
            | DispatchOutcome::SwitchEditMode(_)
            | DispatchOutcome::EditInput(_) => {}
        }
    }

    if let Err(err) = engine.shutdown() {
        writeln!(stderr, "error: shutdown failed: {err}")?;
        state.had_error = true;
    }
    Ok(RunSummary {
        had_error: state.had_error,
    })
}

/// Runs the plain line-based REPL loop over `reader`, using `#1006`'s
/// `flick-syntax` validator for multi-line phrases.
pub fn run_loop<E, R, WOut, WErr>(
    engine: &mut E,
    mut reader: R,
    stdout: &mut WOut,
    stderr: &mut WErr,
    options: &LoopOptions,
    interrupt: &InterruptHandle,
) -> io::Result<RunSummary>
where
    E: ReplEngine,
    R: BufRead,
    WOut: Write,
    WErr: Write,
{
    let stop_on_error = !options.interactive && !options.keep_going;
    let (mut state, cfg_warn) = DispatchState::load(
        options.color,
        options.interactive,
        stop_on_error,
        options.timeout,
    );
    state.diagnostics = options.diagnostics;
    if let Some(warning) = cfg_warn {
        writeln!(stderr, "{warning}")?;
    }
    state.sync_engine(engine);
    if let Some((startup_err, fatal)) = engine.take_startup_error() {
        writeln!(stderr, "{startup_err}")?;
        stderr.flush()?;
        if fatal {
            let _ = engine.shutdown();
            return Ok(RunSummary { had_error: true });
        }
    }

    let mut buffer = String::new();
    let mut consecutive_ctrl_c: u8 = 0;
    let mut pending_line: Option<String> = None;

    while let Some(raw_line) = read_next_line(
        engine,
        &mut reader,
        &mut buffer,
        &mut pending_line,
        &mut consecutive_ctrl_c,
        &mut state,
        stdout,
        stderr,
        options.interactive,
        interrupt,
    )? {
        if interrupt.swap(false, Ordering::AcqRel)
            && buffer.is_empty()
            && raw_line.trim().is_empty()
        {
            consecutive_ctrl_c = consecutive_ctrl_c.saturating_add(1);
            if consecutive_ctrl_c >= 2 {
                break;
            }
            writeln!(stderr, "press Ctrl-C again or `:quit` to exit")?;
            continue;
        }

        if buffer.is_empty() && raw_line.trim() == ":paste" {
            consecutive_ctrl_c = 0;
            if let Some(block) =
                editor::read_paste_lines(&mut reader, stderr, interrupt, options.interactive)?
                && !block.trim().is_empty()
                && matches!(
                    dispatch_input(
                        engine,
                        &block,
                        Some(&mut reader),
                        &mut state,
                        stdout,
                        stderr,
                        interrupt,
                    )?,
                    DispatchOutcome::Quit
                )
            {
                break;
            }
            continue;
        }

        if !process_line(
            engine,
            raw_line,
            &mut buffer,
            &mut pending_line,
            &mut consecutive_ctrl_c,
            &mut reader,
            &mut state,
            stdout,
            stderr,
            interrupt,
        )? {
            break;
        }
    }

    if let Err(err) = engine.shutdown() {
        writeln!(stderr, "error: shutdown failed: {err}")?;
        state.had_error = true;
    }
    Ok(RunSummary {
        had_error: state.had_error,
    })
}

#[expect(clippy::too_many_arguments, reason = "REPL line reader loop state")]
fn read_next_line<E, R, WOut, WErr>(
    engine: &mut E,
    reader: &mut R,
    buffer: &mut String,
    pending_line: &mut Option<String>,
    consecutive_ctrl_c: &mut u8,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
    interactive: bool,
    interrupt: &InterruptHandle,
) -> io::Result<Option<String>>
where
    E: ReplEngine,
    R: BufRead,
    WOut: Write,
    WErr: Write,
{
    if let Some(line) = pending_line.take() {
        return Ok(Some(line));
    }
    loop {
        if interactive {
            let prompt = if buffer.is_empty() { "flick> " } else { ".. " };
            write!(stdout, "{prompt}")?;
            stdout.flush()?;
        }
        let mut line = String::new();
        match reader.read_line(&mut line) {
            Ok(0) => {
                if !buffer.trim().is_empty() {
                    let phrase = mem::take(buffer);
                    let _ = dispatch_input(
                        engine,
                        &phrase,
                        Some(reader),
                        state,
                        stdout,
                        stderr,
                        interrupt,
                    )?;
                }
                return Ok(None);
            }
            Ok(_) => return Ok(Some(line)),
            Err(err) if err.kind() == io::ErrorKind::Interrupted => {
                interrupt.store(false, Ordering::Release);
                if !buffer.is_empty() {
                    buffer.clear();
                    *consecutive_ctrl_c = 0;
                    writeln!(stderr, "^C")?;
                    continue;
                }
                *consecutive_ctrl_c = consecutive_ctrl_c.saturating_add(1);
                if *consecutive_ctrl_c >= 2 {
                    return Ok(None);
                }
                writeln!(stderr, "press Ctrl-C again or `:quit` to exit")?;
            }
            Err(err) => return Err(err),
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "REPL loop line handler state")]
fn process_line<E, R, WOut, WErr>(
    engine: &mut E,
    raw_line: String,
    buffer: &mut String,
    pending_line: &mut Option<String>,
    consecutive_ctrl_c: &mut u8,
    reader: &mut R,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
    interrupt: &InterruptHandle,
) -> io::Result<bool>
where
    E: ReplEngine,
    R: BufRead,
    WOut: Write,
    WErr: Write,
{
    let trimmed = raw_line.trim();
    if buffer.is_empty() {
        if trimmed.is_empty() {
            return Ok(true);
        }
        *consecutive_ctrl_c = 0;
        if matches!(
            validator::validate_phrase(&raw_line),
            ValidationResult::Complete
        ) {
            return Ok(!matches!(
                dispatch_input(
                    engine,
                    &raw_line,
                    Some(reader),
                    state,
                    stdout,
                    stderr,
                    interrupt,
                )?,
                DispatchOutcome::Quit
            ));
        }
        buffer.push_str(&raw_line);
        return Ok(true);
    }

    let already_complete = matches!(
        validator::validate_phrase(buffer),
        ValidationResult::Complete
    );
    if already_complete {
        if trimmed.is_empty() {
            let phrase = mem::take(buffer);
            return Ok(!matches!(
                dispatch_input(
                    engine,
                    &phrase,
                    Some(reader),
                    state,
                    stdout,
                    stderr,
                    interrupt,
                )?,
                DispatchOutcome::Quit
            ));
        }
        if !line_continues_indented_block(&raw_line) {
            let phrase = mem::take(buffer);
            if matches!(
                dispatch_input(
                    engine,
                    &phrase,
                    Some(reader),
                    state,
                    stdout,
                    stderr,
                    interrupt,
                )?,
                DispatchOutcome::Quit
            ) {
                return Ok(false);
            }
            *pending_line = Some(raw_line);
            return Ok(true);
        }
    }

    buffer.push_str(&raw_line);
    if matches!(
        validator::validate_phrase(buffer),
        ValidationResult::Complete
    ) && !buffer_ends_indented(buffer)
    {
        let phrase = mem::take(buffer);
        return Ok(!matches!(
            dispatch_input(
                engine,
                &phrase,
                Some(reader),
                state,
                stdout,
                stderr,
                interrupt,
            )?,
            DispatchOutcome::Quit
        ));
    }
    Ok(true)
}

fn line_continues_indented_block(raw_line: &str) -> bool {
    raw_line.starts_with(' ')
        || raw_line.starts_with('\t')
        || raw_line.trim_start().starts_with('|')
}

fn buffer_ends_indented(buffer: &str) -> bool {
    buffer
        .lines()
        .rev()
        .find(|l| !l.trim().is_empty())
        .is_some_and(|l| l.starts_with(' ') || l.starts_with('\t'))
}
