use std::io::Cursor;
use std::sync::atomic::AtomicBool;
use std::sync::{Arc, Mutex};

use reedline::{
    EditCommand, EditMode, HistoryItem, KeyCode, KeyModifiers, Prompt, PromptEditMode,
    PromptViMode, Reedline, ReedlineEvent, default_emacs_keybindings,
    default_vi_insert_keybindings, default_vi_normal_keybindings,
};

use super::{
    FlickPrompt, apply_dispatch_outcome, build_edit_mode, configure_submit_bindings,
    dispatch_tty_paste_block, read_paste_lines,
};
use crate::repl::config::EditModeKind;
use crate::repl::history::ReplHistory;
#[cfg(feature = "vm")]
use crate::repl::vm_engine::VmReplEngine;
use crate::repl::{DispatchOutcome, DispatchState, dispatch_input};

#[test]
fn prompt_renders_emacs_vi_and_focused_module_markers() {
    let slot = Arc::new(Mutex::new(None));
    let mut prompt = FlickPrompt::with_module_slot(false, Arc::clone(&slot));
    assert_eq!(prompt.render_prompt_left(), "flick");
    assert_eq!(prompt.render_prompt_right(), "");
    prompt.last_run = Some("vm · 14.20 ms".to_owned());
    assert_eq!(prompt.render_prompt_right(), "vm · 14.20 ms");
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

    *slot.lock().expect("lock module slot") = Some("App.Plan".to_owned());
    assert_eq!(prompt.render_prompt_left(), "flick[App.Plan]");

    *slot.lock().expect("lock module slot") = None;
    assert_eq!(prompt.render_prompt_left(), "flick");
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

#[test]
fn explorer_source_prefills_an_editable_buffer_without_saving_it() {
    let source = ":bc --all --debug let answer =\n  40 + 2";
    let snap = Arc::new(Mutex::new((String::new(), 0)));
    let mut editor = Reedline::create().with_history(Box::new(ReplHistory::in_memory(8)));
    editor
        .history_mut()
        .save(HistoryItem::from_command_line(":bc"))
        .expect("record the submitted command");

    assert!(apply_dispatch_outcome(
        &mut editor,
        &snap,
        DispatchOutcome::EditInput(source.to_owned()),
    ));
    assert_eq!(editor.current_buffer_contents(), source);
    assert_eq!(editor.current_insertion_point(), source.len());
    editor.run_edit_commands(&[EditCommand::InsertString(" + 1".to_owned())]);
    assert_eq!(editor.current_buffer_contents(), format!("{source} + 1"));
    assert_eq!(editor.history().count_all().expect("count history"), 1);
}

#[cfg(feature = "vm")]
#[test]
fn paste_command_reports_clear_error_in_eval_dispatch_and_tty_paste_runs_phrases() {
    let mut engine = VmReplEngine::new();
    let (mut state, _) = DispatchState::load(false, false, false, None);
    let interrupt = Arc::new(AtomicBool::new(false));
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();

    let _ = dispatch_input(
        &mut engine,
        ":paste",
        None,
        &mut state,
        &mut stdout,
        &mut stderr,
        &interrupt,
    )
    .expect("dispatch :paste");
    let err = String::from_utf8(stderr.clone()).expect("utf8");
    assert!(
        err.contains("only available in interactive terminal or piped sessions"),
        "expected clear :paste message, got: {err}"
    );
    assert!(
        !err.contains("unknown command"),
        ":paste must not report unknown command: {err}"
    );

    stderr.clear();
    let _ = dispatch_input(
        &mut engine,
        ":paste extra",
        None,
        &mut state,
        &mut stdout,
        &mut stderr,
        &interrupt,
    )
    .expect("dispatch :paste extra");
    let err = String::from_utf8(stderr.clone()).expect("utf8");
    assert!(err.contains("usage: :paste"), "got: {err}");

    stdout.clear();
    stderr.clear();
    let outcome = dispatch_tty_paste_block(
        &mut engine,
        "let x = 21\n",
        &mut state,
        &mut stdout,
        &mut stderr,
        &interrupt,
    )
    .expect("tty paste block");
    assert_eq!(outcome, DispatchOutcome::Continue);
    assert!(stderr.is_empty());
    let _ = dispatch_tty_paste_block(
        &mut engine,
        "x * 2",
        &mut state,
        &mut stdout,
        &mut stderr,
        &interrupt,
    )
    .expect("tty paste expr");
    assert_eq!(String::from_utf8(stdout).expect("utf8").trim(), "42 : Int");
}
