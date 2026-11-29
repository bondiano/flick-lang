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
use std::sync::{Arc, Mutex};

use reedline::{
    Color, DefaultHinter, EditCommand, EditMode, Emacs, EventStatus, KeyCode, KeyModifiers,
    Keybindings, Prompt, PromptEditMode, PromptHistorySearch, PromptHistorySearchStatus,
    PromptViMode, Reedline, ReedlineEvent, ReedlineRawEvent, Signal, ValidationResult, Vi,
    default_emacs_keybindings, default_vi_insert_keybindings, default_vi_normal_keybindings,
    default_vi_visual_keybindings,
};

use super::config::EditModeKind;
use super::engine::ReplEngine;
use super::highlighter::{EditorSnapshot, FlickHighlighter};
use super::history::{self, DEFAULT_HISTORY_CAPACITY, ReplHistory};
use super::validator::{FlickValidator, continuation_indent, validate_phrase};
use super::{DispatchOutcome, DispatchState, InterruptHandle, dispatch_input};

/// Runtime options for an interactive reedline REPL session.
#[derive(Debug, Clone)]
pub struct InteractiveOptions {
    pub project_root: Option<PathBuf>,
    pub color: bool,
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

    let snapshot: EditorSnapshot = Arc::new(Mutex::new((String::new(), 0)));
    let mut editor = build_reedline(
        options.color,
        state.settings.config.edit_mode,
        hist,
        Arc::clone(&snapshot),
    );
    let prompt = FlickPrompt::new(options.color);
    let mut consecutive_ctrl_c: u8 = 0;

    loop {
        if let Ok(mut snap) = snapshot.lock() {
            snap.0.clear();
            snap.1 = 0;
        }
        match editor.read_line(&prompt) {
            Ok(Signal::Success(line)) => {
                consecutive_ctrl_c = 0;
                if !handle_line(
                    engine,
                    &line,
                    &mut editor,
                    &mut state,
                    &snapshot,
                    stdout,
                    stderr,
                    interrupt,
                )? {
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

fn build_reedline(
    color: bool,
    mode: EditModeKind,
    hist: ReplHistory,
    snapshot: EditorSnapshot,
) -> Reedline {
    let highlighter = FlickHighlighter::new(color, Arc::clone(&snapshot));
    let edit_mode = build_edit_mode(mode, snapshot);
    let hinter = if color {
        DefaultHinter::default().with_style(Color::DarkGray.italic())
    } else {
        DefaultHinter::default()
    };
    Reedline::create()
        .with_ansi_colors(color)
        .with_highlighter(Box::new(highlighter))
        .with_validator(Box::new(FlickValidator))
        .with_history(Box::new(hist))
        .with_hinter(Box::new(hinter))
        .with_edit_mode(Box::new(edit_mode))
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
        if let Some(block) = read_paste_block_tty(stderr, interrupt)?
            && !block.trim().is_empty()
        {
            dispatch_input(engine, &block, None, state, stdout, stderr, interrupt)?
        } else {
            DispatchOutcome::Continue
        }
    } else {
        dispatch_input(engine, line, None, state, stdout, stderr, interrupt)?
    };
    let _ = editor.sync_history();
    match outcome {
        DispatchOutcome::Continue => Ok(true),
        DispatchOutcome::Quit => Ok(false),
        DispatchOutcome::SwitchEditMode(mode) => {
            let prev = mem::replace(editor, Reedline::create());
            *editor = prev.with_edit_mode(Box::new(build_edit_mode(mode, Arc::clone(snapshot))));
            Ok(true)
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

/// Prompt rendering `flick> `, continuation `.. `, and Vi mode indicators.
pub struct FlickPrompt {
    color: bool,
}

impl FlickPrompt {
    pub const fn new(color: bool) -> Self {
        Self { color }
    }
}

impl Prompt for FlickPrompt {
    fn render_prompt_left(&self) -> Cow<'_, str> {
        Cow::Borrowed("flick")
    }

    fn render_prompt_right(&self) -> Cow<'_, str> {
        Cow::Borrowed("")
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
}

/// Builds a [`FlickEditMode`] configured for `kind` with Flick keybindings:
/// - `Enter`: submits complete phrases, or inserts a newline with indentation
///   when incomplete.
/// - `Alt+Enter`: forces submission regardless of validation.
/// - `Shift+Enter`: inserts a raw newline.
/// - `Up`/`Down`: navigate inside a multi-line buffer first, then history.
/// - `Home`/`End`: move to the start/end of the current line.
pub fn build_edit_mode(kind: EditModeKind, snapshot: EditorSnapshot) -> FlickEditMode {
    let inner: Box<dyn EditMode> = match kind {
        EditModeKind::Emacs => {
            let mut kb = default_emacs_keybindings();
            configure_submit_bindings(&mut kb);
            Box::new(Emacs::new(kb))
        }
        EditModeKind::Vi => {
            let mut insert = default_vi_insert_keybindings();
            let mut normal = default_vi_normal_keybindings();
            let visual = default_vi_visual_keybindings();
            configure_submit_bindings(&mut insert);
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
                if matches!(validate_phrase(&buf), ValidationResult::Incomplete) {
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
mod tests {
    use std::io::Cursor;
    use std::sync::atomic::AtomicBool;
    use std::sync::{Arc, Mutex};

    use reedline::{
        EditCommand, EditMode, KeyCode, KeyModifiers, Prompt, PromptEditMode, PromptViMode,
        ReedlineEvent, default_emacs_keybindings, default_vi_insert_keybindings,
        default_vi_normal_keybindings,
    };

    use super::{FlickPrompt, build_edit_mode, configure_submit_bindings, read_paste_lines};
    use crate::repl::config::EditModeKind;

    #[test]
    fn prompt_renders_emacs_and_vi_indicators() {
        let prompt = FlickPrompt::new(false);
        assert_eq!(prompt.render_prompt_left(), "flick");
        assert_eq!(prompt.render_prompt_indicator(PromptEditMode::Emacs), "> ");
        assert_eq!(
            prompt.render_prompt_indicator(PromptEditMode::Vi(PromptViMode::Insert)),
            "[I]> "
        );
        assert_eq!(
            prompt.render_prompt_indicator(PromptEditMode::Vi(PromptViMode::Normal)),
            "[N]> "
        );
        assert_eq!(prompt.render_prompt_multiline_indicator(), ".. ");
    }

    #[test]
    fn keybindings_bind_alt_enter_submit_and_multiline_navigation() {
        for mut kb in [
            default_emacs_keybindings(),
            default_vi_insert_keybindings(),
            default_vi_normal_keybindings(),
        ] {
            configure_submit_bindings(&mut kb);
            assert_eq!(
                kb.find_binding(KeyModifiers::ALT, KeyCode::Enter),
                Some(ReedlineEvent::Submit)
            );
            assert_eq!(
                kb.find_binding(KeyModifiers::SHIFT, KeyCode::Enter),
                Some(ReedlineEvent::Edit(vec![EditCommand::InsertNewline]))
            );
            assert_eq!(
                kb.find_binding(KeyModifiers::CONTROL, KeyCode::Char('r')),
                Some(ReedlineEvent::SearchHistory)
            );
            assert_eq!(
                kb.find_binding(KeyModifiers::NONE, KeyCode::Home),
                Some(ReedlineEvent::Edit(vec![EditCommand::MoveToLineStart {
                    select: false
                }]))
            );
        }
    }

    #[test]
    fn edit_mode_reports_emacs_and_vi_and_handles_paste_lines() {
        let snap = Arc::new(Mutex::new((String::new(), 0)));
        let emacs = build_edit_mode(EditModeKind::Emacs, Arc::clone(&snap));
        assert_eq!(emacs.edit_mode(), PromptEditMode::Emacs);

        let vi = build_edit_mode(EditModeKind::Vi, Arc::clone(&snap));
        assert_eq!(vi.edit_mode(), PromptEditMode::Vi(PromptViMode::Insert));

        let input = "type T = A | B\nlet x = 1\n:end\nignored\n";
        let mut reader = Cursor::new(input.as_bytes());
        let mut stderr = Vec::new();
        let interrupt = Arc::new(AtomicBool::new(false));
        let pasted = read_paste_lines(&mut reader, &mut stderr, &interrupt, false)
            .expect("read paste")
            .expect("not cancelled");
        assert_eq!(pasted, "type T = A | B\nlet x = 1\n");
        assert!(stderr.is_empty());
    }
}
