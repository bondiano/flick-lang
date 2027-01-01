//! Interactive TTY line editor for `flick repl` powered by `reedline`.
//!
//! Wires semantic-token syntax highlighting, `flick-syntax` multi-line
//! validation with auto-indentation on Enter, Alt-Enter forced submission,
//! per-project deduplicated history with Ctrl-R search and inline hints,
//! live-switchable Emacs/Vi edit modes, and raw `:paste` mode.

mod prompt;

pub use prompt::FlickPrompt;
use std::io::{self, BufRead, Write};
use std::mem;
use std::ops::Range;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

use reedline::{
    Color, DefaultHinter, EditCommand, EditMode, Emacs, EventStatus, ExternalPrinter, KeyCode,
    KeyModifiers, Keybindings, PromptEditMode, Reedline, ReedlineEvent, ReedlineRawEvent, Signal,
    ValidationResult, Vi, default_emacs_keybindings, default_vi_insert_keybindings,
    default_vi_normal_keybindings, default_vi_visual_keybindings,
};

use super::completer::{COMPLETION_MENU_NAME, FlickCompleter, build_completion_menu};
use super::config::{EditModeKind, RedefMode};
use super::dispatch::dispatch_terminal_input;
use super::engine::{CompletionHandle, ReplEngine, SignatureHandle};
use super::hangup::or_hangup;
use super::highlighter::{EditorSnapshot, FailedInput, FailureSlot, FlickHighlighter};
use super::history::{self, DEFAULT_HISTORY_CAPACITY, ReplHistory};
use super::measure::format_seconds;
use super::signature::Signatures;
use super::validator::{FlickValidator, continuation_indent, validate_interactive_phrase};
use super::watch::{PRINTER_POLL, ReplWatcher, build_watch_roots, external_printer_sink};
use super::{DispatchOutcome, DispatchState, InterruptHandle};

use crate::args::DiagnosticsFormat;

/// Runtime options for an interactive reedline REPL session.
#[derive(Debug, Clone)]
pub struct InteractiveOptions {
    pub project_root: Option<PathBuf>,
    pub color: bool,
    pub watch: bool,
    pub diagnostics: DiagnosticsFormat,
}

/// Runs the interactive TTY REPL loop using `reedline`.
pub fn run_interactive_loop<E, WOut, WErr>(
    engine: &mut E,
    stdout: &mut WOut,
    stderr: &mut WErr,
    interrupt: &InterruptHandle,
    options: &InteractiveOptions,
) -> io::Result<()>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    let (mut state, cfg_warn) = DispatchState::load(options.color, true, false, None);
    state.diagnostics = options.diagnostics;
    if let Some(warning) = cfg_warn {
        writeln!(stderr, "{warning}")?;
    }
    state.sync_engine(engine);

    if let Some(notice) = engine.take_startup_notice() {
        writeln!(stderr, "{notice}")?;
        stderr.flush()?;
    }
    if super::terminal::available() {
        super::terminal::write_welcome(stdout, engine, options.color)?;
    }

    let epoch = Arc::new(AtomicU64::new(0));
    let printer = options.watch.then(ExternalPrinter::<String>::default);
    let watch_roots = |engine: &E| {
        build_watch_roots(
            options.project_root.as_deref(),
            engine.tracked_watch_paths(),
        )
    };
    let watcher =
        if let (Some(printer), Some(reload)) = (printer.as_ref(), engine.watch_reload_handle()) {
            Some(ReplWatcher::spawn(
                watch_roots(engine),
                reload,
                Arc::clone(&epoch),
                external_printer_sink(printer),
            ))
        } else {
            None
        };
    let mut editor = TerminalEditor::open(
        &state,
        options.project_root.clone(),
        epoch,
        Arc::default(),
        engine.completion_handle(),
        engine.signature_handle(),
        stderr,
    )?;
    if let Some(printer) = printer {
        editor.line = editor.line.with_external_printer(printer);
    }
    editor.update_prompt(engine.active_module(), state.settings.redef_mode);

    while let Some(mut line) = editor.read(stderr)? {
        let started = Instant::now();
        let outcome = if line.trim() == ":paste" {
            let Some(block) = read_paste_block_tty(stderr, interrupt)? else {
                continue;
            };
            line = block;
            dispatch_tty_paste_block(engine, &line, &mut state, stdout, stderr, interrupt)?
        } else {
            dispatch_terminal_input(engine, &line, &mut state, stdout, stderr, interrupt)?
        };
        if state.last_failed
            && !line.trim_start().starts_with(':')
            && let Some(diag) = engine
                .last_diagnostics()
                .iter()
                .find(|d| d.severity == "error")
        {
            let span = diag.start as usize..diag.end as usize;
            if state.diagnostics == DiagnosticsFormat::Json {
                editor.note_error(&line, span, &mut io::sink())?;
            } else {
                editor.note_error(&line, span, stderr)?;
            }
        }
        editor.finished(&line, engine.backend_name(), started);
        editor.update_prompt(
            engine.debug_location().or_else(|| engine.active_module()),
            state.settings.redef_mode,
        );
        if let Some(watcher) = watcher.as_ref() {
            watcher.set_paths(watch_roots(engine));
        }
        if !editor.apply(outcome) {
            break;
        }
    }

    if let Err(err) = engine.shutdown() {
        writeln!(stderr, "error: shutdown failed: {err}")?;
    }
    Ok(())
}

/// Both terminal transports use this editor. Only the query handles and the
/// destination of a submitted phrase differ. Pipes never enter raw mode.
pub(super) struct TerminalEditor {
    pub line: Reedline,
    snapshot: EditorSnapshot,
    failure: FailureSlot,
    prompt: FlickPrompt,
    epoch: Arc<AtomicU64>,
    consecutive_ctrl_c: u8,
}

impl TerminalEditor {
    pub fn open(
        state: &DispatchState,
        project_root: Option<PathBuf>,
        epoch: Arc<AtomicU64>,
        module: Arc<Mutex<Option<String>>>,
        complete: Option<CompletionHandle>,
        signature: Option<SignatureHandle>,
        stderr: &mut impl Write,
    ) -> io::Result<Self> {
        let (hist, warning) = match history::history_path(project_root.as_deref()) {
            Some(path) => ReplHistory::open(&path, DEFAULT_HISTORY_CAPACITY),
            None => (ReplHistory::in_memory(DEFAULT_HISTORY_CAPACITY), None),
        };
        if let Some(warning) = warning {
            writeln!(stderr, "{warning}")?;
        }
        let color = state.color;
        let snapshot: EditorSnapshot = Arc::default();
        let highlighter = FlickHighlighter::new(color, Arc::clone(&snapshot));
        let failure = Arc::clone(&highlighter.failure);
        let mode = build_edit_mode(state.settings.config.edit_mode, Arc::clone(&snapshot));
        let completer = FlickCompleter::new(complete, project_root, Arc::clone(&epoch));
        let hinter = if color {
            DefaultHinter::default().with_style(Color::DarkGray.italic())
        } else {
            DefaultHinter::default()
        };
        let mut line = Reedline::create()
            .with_ansi_colors(color)
            .use_bracketed_paste(cfg!(not(windows)) && super::terminal::available())
            .with_highlighter(Box::new(highlighter))
            .with_validator(Box::new(FlickValidator))
            .with_completer(Box::new(completer))
            .with_menu(build_completion_menu(color))
            .with_partial_completions(true)
            .with_quick_completions(false)
            .with_history(Box::new(hist))
            .with_hinter(Box::new(hinter))
            .with_edit_mode(Box::new(mode))
            .with_poll_interval(PRINTER_POLL);
        if let Some(signature) = signature {
            let status = Signatures::new(signature, Arc::clone(&epoch), line.repaint_signal())?;
            line = line.with_status_line(Box::new(status));
        }
        Ok(Self {
            line,
            snapshot,
            failure,
            epoch,
            prompt: FlickPrompt::with_slots(color, module, Arc::default()),
            consecutive_ctrl_c: 0,
        })
    }

    pub fn read(&mut self, stderr: &mut impl Write) -> io::Result<Option<String>> {
        loop {
            match or_hangup(|| self.line.read_line(&self.prompt))? {
                Signal::Success(line) => {
                    self.consecutive_ctrl_c = 0;
                    let _ = self.line.sync_history();
                    if !line.trim().is_empty() {
                        return Ok(Some(line));
                    }
                }
                Signal::HostCommand(command) if command == "edit-error" => {
                    if let Ok(guard) = self.failure.lock()
                        && let Some(failed) = guard.as_ref()
                    {
                        restore_error(&mut self.line, failed);
                    }
                }
                Signal::CtrlC(buffer) => {
                    if !buffer.is_empty() {
                        self.consecutive_ctrl_c = 0;
                        continue;
                    }
                    self.consecutive_ctrl_c += 1;
                    if self.consecutive_ctrl_c >= 2 {
                        return Ok(None);
                    }
                    writeln!(stderr, "press Ctrl-C again or `:quit` to exit")?;
                    stderr.flush()?;
                }
                Signal::CtrlD | Signal::ExternalBreak(_) => return Ok(None),
                _ => {}
            }
        }
    }

    pub fn apply(&mut self, outcome: DispatchOutcome) -> bool {
        apply_dispatch_outcome(&mut self.line, &self.snapshot, outcome)
    }

    pub fn note_error(
        &self,
        source: &str,
        span: Range<usize>,
        stderr: &mut impl Write,
    ) -> io::Result<()> {
        if let Ok(mut slot) = self.failure.lock() {
            *slot = Some(FailedInput::new(source, span));
            writeln!(
                stderr,
                "Alt-E at an empty prompt edits this phrase at the error"
            )?;
        }
        Ok(())
    }

    pub fn finished(&mut self, source: &str, backend: &str, started: Instant) {
        if !source.trim_start().starts_with(':') {
            let took = format_seconds(started.elapsed().as_secs_f64());
            self.prompt.last_run = Some(format!("{backend} · {took}"));
        }
        self.epoch.fetch_add(1, Ordering::Release);
    }

    pub fn update_prompt(&self, module: Option<String>, redef: RedefMode) {
        if let Ok(mut slot) = self.prompt.active_module.lock() {
            *slot = module;
        }
        self.prompt
            .redef_active
            .store(redef == RedefMode::Hotswap, Ordering::Release);
    }
}

fn restore_error(editor: &mut Reedline, failed: &FailedInput) {
    // Never discard an in-progress edit, even if Alt-E is hit accidentally.
    if editor.current_buffer_contents().is_empty() {
        editor.run_edit_commands(&[
            EditCommand::InsertString(failed.text.clone()),
            EditCommand::MoveToPosition {
                position: failed.range.start,
                select: false,
            },
        ]);
    }
}

fn dispatch_tty_paste_block<E, WOut, WErr>(
    engine: &mut E,
    block: &str,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
    interrupt: &InterruptHandle,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    if block.trim().is_empty() {
        return Ok(DispatchOutcome::Continue);
    }
    dispatch_terminal_input(engine, block, state, stdout, stderr, interrupt)
}

fn apply_dispatch_outcome(
    editor: &mut Reedline,
    snapshot: &EditorSnapshot,
    outcome: DispatchOutcome,
) -> bool {
    match outcome {
        DispatchOutcome::Continue => true,
        DispatchOutcome::Quit => false,
        DispatchOutcome::EditInput(source) => {
            editor.run_edit_commands(&[EditCommand::InsertString(source)]);
            true
        }
        DispatchOutcome::SwitchEditMode(mode) => {
            let prev = mem::replace(editor, Reedline::create());
            *editor = prev.with_edit_mode(Box::new(build_edit_mode(mode, Arc::clone(snapshot))));
            true
        }
    }
}

/// Reads raw lines from stdin in `:paste` mode until EOF (`Ctrl-D`) or `:end`.
/// Returns `Ok(None)` if cancelled by `Ctrl-C`.
pub(super) fn read_paste_block_tty<WErr: Write>(
    stderr: &mut WErr,
    interrupt: &InterruptHandle,
) -> io::Result<Option<String>> {
    writeln!(
        stderr,
        "// Entering paste mode (Ctrl-D or `:end` to finish, Ctrl-C to cancel)"
    )?;
    stderr.flush()?;
    let stdin = io::stdin();
    let mut locked = stdin.lock();
    read_paste_lines(&mut locked, stderr, interrupt, true)
}

/// Reads raw lines from `reader` until EOF (`Ok(0)`) or a line equal to `:end`.
/// Returns `Ok(None)` when interrupted by `SIGINT`.
pub(crate) fn read_paste_lines<R: BufRead, WErr: Write>(
    reader: &mut R,
    stderr: &mut WErr,
    interrupt: &InterruptHandle,
    interactive: bool,
) -> io::Result<Option<String>> {
    use std::sync::atomic::Ordering;

    let mut block = String::new();
    let mut line = String::new();
    loop {
        line.clear();
        match reader.read_line(&mut line) {
            Ok(0) => break,
            Ok(_) => {
                if interrupt.swap(false, Ordering::AcqRel) {
                    if interactive {
                        writeln!(stderr, "^C (paste cancelled)")?;
                        stderr.flush()?;
                    }
                    return Ok(None);
                }
                if line.trim() == ":end" {
                    break;
                }
                block.push_str(&line);
            }
            Err(err) if err.kind() == io::ErrorKind::Interrupted => {
                interrupt.store(false, Ordering::Release);
                if interactive {
                    writeln!(stderr, "^C (paste cancelled)")?;
                    stderr.flush()?;
                }
                return Ok(None);
            }
            Err(err) => return Err(err),
        }
    }
    if interactive {
        writeln!(stderr, "// Exiting paste mode")?;
        stderr.flush()?;
    }
    Ok(Some(block))
}

/// Builds a [`FlickEditMode`] configured for `kind` with Flick keybindings:
/// - `Enter`: submits complete single-line phrases or complete multi-line
///   phrases on a blank continuation line. Otherwise, adds an indented newline.
/// - `Alt+Enter`: forces submission regardless of validation.
/// - `Shift+Enter`: inserts a raw newline.
/// - `Up`/`Down`: navigate inside a multi-line buffer first, then history.
/// - `Home`/`End`: move to the start/end of the current line.
/// - `Tab`/`Shift+Tab`: adjust leading indentation or navigate completions.
/// - `Alt+Q`: reindent the current phrase. `Alt+E`: edit the failed phrase.
pub fn build_edit_mode(kind: EditModeKind, snapshot: EditorSnapshot) -> FlickEditMode {
    let inner: Box<dyn EditMode> = match kind {
        EditModeKind::Emacs => {
            let mut kb = default_emacs_keybindings();
            configure_submit_bindings(&mut kb);
            configure_completion_bindings(&mut kb);
            Box::new(Emacs::new(kb))
        }
        EditModeKind::Vi => {
            let mut insert = default_vi_insert_keybindings();
            let mut normal = default_vi_normal_keybindings();
            let visual = default_vi_visual_keybindings();
            configure_submit_bindings(&mut insert);
            configure_completion_bindings(&mut insert);
            configure_submit_bindings(&mut normal);
            Box::new(Vi::new(insert, normal, visual))
        }
    };
    FlickEditMode {
        inner,
        snapshot,
        in_history_search: false,
    }
}

fn configure_submit_bindings(kb: &mut Keybindings) {
    kb.add_binding(
        KeyModifiers::ALT,
        KeyCode::Char('e'),
        ReedlineEvent::ExecuteHostCommand("edit-error".to_owned()),
    );
    kb.add_binding(
        KeyModifiers::ALT,
        KeyCode::Char('q'),
        ReedlineEvent::ExecuteHostCommand("reindent".to_owned()),
    );
    kb.add_binding(KeyModifiers::ALT, KeyCode::Enter, ReedlineEvent::Submit);
    kb.add_binding(
        KeyModifiers::SHIFT,
        KeyCode::Enter,
        ReedlineEvent::Edit(vec![EditCommand::InsertNewline]),
    );
}

pub(super) fn configure_completion_bindings(kb: &mut Keybindings) {
    kb.add_binding(
        KeyModifiers::NONE,
        KeyCode::Tab,
        ReedlineEvent::UntilFound(vec![
            ReedlineEvent::Menu(COMPLETION_MENU_NAME.to_owned()),
            ReedlineEvent::MenuNext,
        ]),
    );
    for key in [KeyCode::Tab, KeyCode::BackTab] {
        kb.add_binding(KeyModifiers::SHIFT, key, ReedlineEvent::MenuPrevious);
    }
    kb.add_binding(
        KeyModifiers::NONE,
        KeyCode::BackTab,
        ReedlineEvent::MenuPrevious,
    );
}

/// Wrapper [`EditMode`] adding auto-indented continuation newlines on `Enter`.
pub struct FlickEditMode {
    inner: Box<dyn EditMode>,
    snapshot: EditorSnapshot,
    in_history_search: bool,
}

impl EditMode for FlickEditMode {
    fn parse_event(&mut self, event: ReedlineRawEvent) -> ReedlineEvent {
        let translated = self.inner.parse_event(event);
        if !self.in_history_search
            && let Some(edit) = super::editing::layout_event(&translated, &self.snapshot)
        {
            return edit;
        }
        match &translated {
            ReedlineEvent::SearchHistory => {
                self.in_history_search = true;
                return translated;
            }
            ReedlineEvent::Esc
            | ReedlineEvent::CtrlC
            | ReedlineEvent::CtrlD
            | ReedlineEvent::Submit => {
                self.in_history_search = false;
                return translated;
            }
            ReedlineEvent::Enter => {
                if self.in_history_search {
                    self.in_history_search = false;
                    return translated;
                }
                let (buf, cursor) = self.snapshot.lock().map_or_default(|g| g.clone());
                if matches!(
                    validate_interactive_phrase(&buf),
                    ValidationResult::Incomplete
                ) {
                    let indent = continuation_indent(&buf, cursor);
                    if !indent.is_empty() {
                        return ReedlineEvent::UntilFound(vec![
                            ReedlineEvent::MenuAccept,
                            ReedlineEvent::Edit(vec![
                                EditCommand::InsertNewline,
                                EditCommand::InsertString(indent),
                            ]),
                        ]);
                    }
                }
                return translated;
            }
            _ => {}
        }
        translated
    }

    fn edit_mode(&self) -> PromptEditMode {
        self.inner.edit_mode()
    }

    fn handle_mode_specific_event(&mut self, event: ReedlineEvent) -> EventStatus {
        self.inner.handle_mode_specific_event(event)
    }
}

#[cfg(test)]
#[path = "editor_tests.rs"]
mod tests;
