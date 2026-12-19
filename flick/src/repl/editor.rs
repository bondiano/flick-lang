//! Interactive TTY line editor for `flick repl` powered by `reedline`.
//!
//! Wires semantic-token syntax highlighting, `flick-syntax` multi-line
//! validation with auto-indentation on Enter, Alt-Enter forced submission,
//! per-project deduplicated history with Ctrl-R search and inline hints,
//! live-switchable Emacs/Vi edit modes, and raw `:paste` mode.

use std::borrow::Cow;
use std::io::{self, BufRead, Write};
use std::mem;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

use reedline::{
    Color, DefaultHinter, EditCommand, EditMode, Emacs, EventStatus, ExternalPrinter, KeyCode,
    KeyModifiers, Keybindings, Prompt, PromptEditMode, PromptHistorySearch,
    PromptHistorySearchStatus, PromptViMode, Reedline, ReedlineEvent, ReedlineRawEvent, Signal,
    ValidationResult, Vi, default_emacs_keybindings, default_vi_insert_keybindings,
    default_vi_normal_keybindings, default_vi_visual_keybindings,
};

use super::completer::{COMPLETION_MENU_NAME, FlickCompleter, build_completion_menu};
use super::config::{EditModeKind, RedefMode};
use super::dispatch::dispatch_terminal_input;
use super::engine::{CompletionHandle, ReplEngine};
use super::highlighter::{EditorSnapshot, FlickHighlighter};
use super::history::{self, DEFAULT_HISTORY_CAPACITY, ReplHistory};
use super::measure::format_seconds;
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
#[expect(
    clippy::too_many_lines,
    reason = "interactive editor setup and event loop"
)]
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

    let (hist, hist_warn) = match history::history_path(options.project_root.as_deref()) {
        Some(path) => ReplHistory::open(&path, DEFAULT_HISTORY_CAPACITY),
        None => (ReplHistory::in_memory(DEFAULT_HISTORY_CAPACITY), None),
    };
    if let Some(warning) = hist_warn {
        writeln!(stderr, "{warning}")?;
    }

    if let Some(notice) = engine.take_startup_notice() {
        writeln!(stderr, "{notice}")?;
        stderr.flush()?;
    }
    if super::terminal::available() {
        super::terminal::write_welcome(stdout, engine, options.color)?;
    }

    let snapshot: EditorSnapshot = Arc::new(Mutex::new((String::new(), 0)));
    let session_epoch = Arc::new(AtomicU64::new(0));
    let active_module = Arc::new(Mutex::new(engine.active_module()));
    let redef_active = Arc::new(AtomicBool::new(
        state.settings.redef_mode == RedefMode::Hotswap,
    ));
    let external_printer = options.watch.then(ExternalPrinter::<String>::default);
    let watcher = if let (Some(printer), Some(reload_handle)) =
        (external_printer.as_ref(), engine.watch_reload_handle())
    {
        let roots = build_watch_roots(
            options.project_root.as_deref(),
            engine.tracked_watch_paths(),
        );
        Some(ReplWatcher::spawn(
            roots,
            reload_handle,
            Arc::clone(&session_epoch),
            external_printer_sink(printer),
        ))
    } else {
        None
    };

    let mut editor = build_reedline(
        options.color,
        state.settings.config.edit_mode,
        hist,
        Arc::clone(&snapshot),
        engine.completion_handle(),
        options.project_root.clone(),
        Arc::clone(&session_epoch),
        external_printer,
    );
    let mut prompt = FlickPrompt::with_slots(
        options.color,
        Arc::clone(&active_module),
        Arc::clone(&redef_active),
    );
    let mut consecutive_ctrl_c: u8 = 0;

    loop {
        if let Ok(mut snap) = snapshot.lock() {
            snap.0.clear();
            snap.1 = 0;
        }
        match editor.read_line(&prompt) {
            Ok(Signal::Success(line)) => {
                consecutive_ctrl_c = 0;
                let started = Instant::now();
                let keep_running = handle_line(
                    engine,
                    &line,
                    &mut editor,
                    &mut state,
                    &snapshot,
                    stdout,
                    stderr,
                    interrupt,
                )?;
                let phrase = line.trim();
                if !phrase.is_empty() && !phrase.starts_with(':') {
                    let took = format_seconds(started.elapsed().as_secs_f64());
                    prompt.last_run = Some(format!("{} · {took}", engine.backend_name()));
                }
                if let Ok(mut slot) = active_module.lock() {
                    *slot = engine.debug_location().or_else(|| engine.active_module());
                }
                redef_active.store(
                    state.settings.redef_mode == RedefMode::Hotswap,
                    Ordering::Release,
                );
                if let Some(watcher) = watcher.as_ref() {
                    watcher.set_paths(build_watch_roots(
                        options.project_root.as_deref(),
                        engine.tracked_watch_paths(),
                    ));
                }
                session_epoch.fetch_add(1, Ordering::Release);
                if !keep_running {
                    break;
                }
            }
            Ok(Signal::CtrlC(buffer)) => {
                if !buffer.is_empty() {
                    consecutive_ctrl_c = 0;
                    continue;
                }
                consecutive_ctrl_c = consecutive_ctrl_c.saturating_add(1);
                if consecutive_ctrl_c >= 2 {
                    break;
                }
                writeln!(stderr, "press Ctrl-C again or `:quit` to exit")?;
                stderr.flush()?;
            }
            Ok(Signal::CtrlD) => break,
            Ok(_) => {}
            Err(err) => return Err(err),
        }
    }

    let _ = editor.sync_history();
    if let Err(err) = engine.shutdown() {
        writeln!(stderr, "error: shutdown failed: {err}")?;
    }
    Ok(())
}

#[expect(clippy::too_many_arguments, reason = "reedline editor wiring")]
fn build_reedline(
    color: bool,
    mode: EditModeKind,
    hist: ReplHistory,
    snapshot: EditorSnapshot,
    completion_handle: Option<CompletionHandle>,
    project_root: Option<PathBuf>,
    session_epoch: Arc<AtomicU64>,
    external_printer: Option<ExternalPrinter<String>>,
) -> Reedline {
    let highlighter = FlickHighlighter::new(color, Arc::clone(&snapshot));
    let edit_mode = build_edit_mode(mode, snapshot);
    let completer = FlickCompleter::new(completion_handle, project_root, session_epoch);
    let completion_menu = build_completion_menu(color);
    let hinter = if color {
        DefaultHinter::default().with_style(Color::DarkGray.italic())
    } else {
        DefaultHinter::default()
    };
    let mut line_editor = Reedline::create()
        .with_ansi_colors(color)
        .use_bracketed_paste(cfg!(not(windows)) && super::terminal::available())
        .with_highlighter(Box::new(highlighter))
        .with_validator(Box::new(FlickValidator))
        .with_completer(Box::new(completer))
        .with_menu(completion_menu)
        .with_partial_completions(true)
        .with_quick_completions(false)
        .with_history(Box::new(hist))
        .with_hinter(Box::new(hinter))
        .with_edit_mode(Box::new(edit_mode))
        .with_poll_interval(PRINTER_POLL);
    if let Some(printer) = external_printer {
        line_editor = line_editor.with_external_printer(printer);
    }
    line_editor
}

#[expect(
    clippy::too_many_arguments,
    reason = "interactive REPL command dispatch state"
)]
fn handle_line<E, WOut, WErr>(
    engine: &mut E,
    line: &str,
    editor: &mut Reedline,
    state: &mut DispatchState,
    snapshot: &EditorSnapshot,
    stdout: &mut WOut,
    stderr: &mut WErr,
    interrupt: &InterruptHandle,
) -> io::Result<bool>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    let trimmed = line.trim();
    if trimmed.is_empty() {
        return Ok(true);
    }
    let outcome = if trimmed == ":paste" {
        if let Some(block) = read_paste_block_tty(stderr, interrupt)? {
            dispatch_tty_paste_block(engine, &block, state, stdout, stderr, interrupt)?
        } else {
            DispatchOutcome::Continue
        }
    } else {
        dispatch_terminal_input(engine, line, state, stdout, stderr, interrupt)?
    };
    let _ = editor.sync_history();
    Ok(apply_dispatch_outcome(editor, snapshot, outcome))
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
fn read_paste_block_tty<WErr: Write>(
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

/// Prompt rendering `flick> ` (or `flick[Mod]> `, `flick[redef]> `), continuation `.. `, and Vi indicators.
pub struct FlickPrompt {
    color: bool,
    active_module: Arc<Mutex<Option<String>>>,
    redef_active: Arc<AtomicBool>,
    /// The backend and how long the last phrase took, shown on the right.
    pub last_run: Option<String>,
}

impl FlickPrompt {
    #[cfg(test)]
    pub fn with_module_slot(color: bool, active_module: Arc<Mutex<Option<String>>>) -> Self {
        Self::with_slots(color, active_module, Arc::new(AtomicBool::new(false)))
    }

    pub fn with_slots(
        color: bool,
        active_module: Arc<Mutex<Option<String>>>,
        redef_active: Arc<AtomicBool>,
    ) -> Self {
        Self {
            color,
            active_module,
            redef_active,
            last_run: None,
        }
    }
}

impl Prompt for FlickPrompt {
    fn render_prompt_left(&self) -> Cow<'_, str> {
        let redef = self.redef_active.load(Ordering::Acquire);
        let module = self.active_module.lock().ok().and_then(|g| g.clone());
        match (module, redef) {
            (Some(m), true) => Cow::Owned(format!("flick[{m}|redef]")),
            (Some(m), false) => Cow::Owned(format!("flick[{m}]")),
            (None, true) => Cow::Borrowed("flick[redef]"),
            (None, false) => Cow::Borrowed("flick"),
        }
    }

    fn render_prompt_right(&self) -> Cow<'_, str> {
        Cow::Borrowed(self.last_run.as_deref().unwrap_or(""))
    }

    fn render_prompt_indicator(&self, edit_mode: PromptEditMode) -> Cow<'_, str> {
        match edit_mode {
            PromptEditMode::Vi(PromptViMode::Normal) => Cow::Borrowed("[N]> "),
            PromptEditMode::Vi(PromptViMode::Visual) => Cow::Borrowed("[V]> "),
            PromptEditMode::Vi(PromptViMode::Insert) => Cow::Borrowed("[I]> "),
            PromptEditMode::Default
            | PromptEditMode::Emacs
            | PromptEditMode::Helix(_)
            | PromptEditMode::Custom(_) => Cow::Borrowed("> "),
        }
    }

    fn render_prompt_multiline_indicator(&self) -> Cow<'_, str> {
        Cow::Borrowed(".. ")
    }

    fn render_prompt_history_search_indicator(
        &self,
        history_search: PromptHistorySearch,
    ) -> Cow<'_, str> {
        let prefix = match history_search.status {
            PromptHistorySearchStatus::Passing => "reverse-i-search",
            PromptHistorySearchStatus::Failing => "failed reverse-i-search",
        };
        Cow::Owned(format!("({prefix}: {}) ", history_search.term))
    }

    fn get_prompt_color(&self) -> Color {
        if self.color {
            Color::Cyan
        } else {
            Color::Default
        }
    }

    fn get_prompt_multiline_color(&self) -> Color {
        if self.color {
            Color::DarkGray
        } else {
            Color::Default
        }
    }

    fn get_indicator_color(&self) -> Color {
        if self.color {
            Color::LightCyan
        } else {
            Color::Default
        }
    }

    fn get_prompt_right_color(&self) -> Color {
        if self.color {
            Color::DarkGray
        } else {
            Color::Default
        }
    }
}

/// Builds a [`FlickEditMode`] configured for `kind` with Flick keybindings:
/// - `Enter`: submits complete single-line phrases or complete multi-line
///   phrases on a blank continuation line. Otherwise, adds an indented newline.
/// - `Alt+Enter`: forces submission regardless of validation.
/// - `Shift+Enter`: inserts a raw newline.
/// - `Up`/`Down`: navigate inside a multi-line buffer first, then history.
/// - `Home`/`End`: move to the start/end of the current line.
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
    kb.add_binding(
        KeyModifiers::SHIFT,
        KeyCode::BackTab,
        ReedlineEvent::MenuPrevious,
    );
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
