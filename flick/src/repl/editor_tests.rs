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

fn edit_key(
    kind: EditModeKind,
    input: &str,
    at: usize,
    code: KeyCode,
    modifiers: KeyModifiers,
) -> ReedlineEvent {
    use crossterm::event::{Event, KeyEvent};
    let snap = Arc::new(Mutex::new((input.to_owned(), at)));
    let mut mode = build_edit_mode(kind, snap);
    mode.parse_event(
        Event::Key(KeyEvent::new(code, modifiers))
            .try_into()
            .expect("pressed key"),
    )
}

fn edited(input: &str, at: usize, event: ReedlineEvent) -> (String, usize) {
    let ReedlineEvent::Edit(commands) = event else {
        panic!("expected an edit, got {event:?}")
    };
    let mut editor = Reedline::create();
    editor.run_edit_commands(&[
        EditCommand::InsertString(input.to_owned()),
        EditCommand::MoveToPosition {
            position: at,
            select: false,
        },
    ]);
    editor.run_edit_commands(&commands);
    (
        editor.current_buffer_contents().to_owned(),
        editor.current_insertion_point(),
    )
}

#[test]
fn leading_tabs_yield_to_an_open_menu_and_otherwise_indent() {
    for mode in [EditModeKind::Emacs, EditModeKind::Vi] {
        for (src, code, mods, menu, expected) in [
            (
                "",
                KeyCode::Tab,
                KeyModifiers::NONE,
                ReedlineEvent::MenuNext,
                "  ",
            ),
            (
                "f\n  ",
                KeyCode::Tab,
                KeyModifiers::NONE,
                ReedlineEvent::MenuNext,
                "f\n    ",
            ),
            (
                "f\n  ",
                KeyCode::BackTab,
                KeyModifiers::SHIFT,
                ReedlineEvent::MenuPrevious,
                "f\n",
            ),
            (
                "f\n ",
                KeyCode::BackTab,
                KeyModifiers::NONE,
                ReedlineEvent::MenuPrevious,
                "f\n",
            ),
        ] {
            let ReedlineEvent::UntilFound(mut events) = edit_key(mode, src, src.len(), code, mods)
            else {
                panic!("expected menu fallback")
            };
            assert_eq!(events[0], menu);
            assert_eq!(
                edited(src, src.len(), events.pop().expect("indent")),
                (expected.to_owned(), expected.len())
            );
        }
        let event = edit_key(mode, "  List.", 7, KeyCode::Tab, KeyModifiers::NONE);
        assert!(
            matches!(event, ReedlineEvent::UntilFound(ref options) if matches!(options.first(), Some(ReedlineEvent::Menu(_))))
        );
    }
}

#[test]
fn typing_a_closer_moves_only_leading_space() {
    for mode in [EditModeKind::Emacs, EditModeKind::Vi] {
        for (before, key, expected) in [
            ("if ok then\n  1\n  els", 'e', "if ok then\n  1\nelse"),
            (
                "if ok then\n  if x then\n    1\n    els",
                'e',
                "if ok then\n  if x then\n    1\n  else",
            ),
            ("  match x with\n    ", '|', "  match x with\n  |"),
            (
                "match x with\n| A ->\n  42\n  ",
                '|',
                "match x with\n| A ->\n  42\n|",
            ),
            (
                "task {\n  let r = {\n    x = 1\n    ",
                '}',
                "task {\n  let r = {\n    x = 1\n  }",
            ),
            ("task {\n  /*\n  ", '}', "task {\n  /*\n  }"),
            ("if ok then\n  let els", 'e', "if ok then\n  let else"),
        ] {
            let input = format!("{before} tail");
            let event = edit_key(
                mode,
                &input,
                before.len(),
                KeyCode::Char(key),
                KeyModifiers::NONE,
            );
            assert_eq!(
                edited(&input, before.len(), event),
                (format!("{expected} tail"), expected.len()),
                "{before:?}"
            );
        }
    }
}

#[test]
fn alt_q_reindents_whole_input_and_tracks_the_multibyte_cursor() {
    let input = " let f x =\nif x then\n\"ёж\"\n   else\n   match x with\n | _ ->\n0";
    let expected =
        "let f x =\n  if x then\n    \"ёж\"\n  else\n    match x with\n    | _ ->\n      0";
    for mode in [EditModeKind::Emacs, EditModeKind::Vi] {
        let at = input.find('ж').expect("cursor");
        let event = edit_key(mode, input, at, KeyCode::Char('q'), KeyModifiers::ALT);
        assert_eq!(
            edited(input, at, event),
            (
                expected.to_owned(),
                expected.find('ж').expect("mapped cursor")
            )
        );
        assert_eq!(
            edit_key(mode, "", 0, KeyCode::Char('e'), KeyModifiers::ALT),
            ReedlineEvent::ExecuteHostCommand("edit-error".to_owned())
        );
    }
}

#[test]
fn bracketed_paste_is_verbatim_until_reindent_is_requested() {
    use crossterm::event::Event;
    let input = "if ok then\n x\n       else\n y";
    let snap = Arc::new(Mutex::new((String::new(), 0)));
    let mut mode = build_edit_mode(EditModeKind::Emacs, snap);
    let pasted = mode.parse_event(Event::Paste(input.to_owned()).try_into().expect("paste"));
    assert_eq!(edited("", 0, pasted), (input.to_owned(), input.len()));
}

#[test]
fn batched_input_is_visible_to_layout_edits_before_a_repaint() {
    use crossterm::event::{Event, KeyEvent};
    let snap = Arc::new(Mutex::new((String::new(), 0)));
    let mut mode = build_edit_mode(EditModeKind::Emacs, snap);
    let mut editor = Reedline::create();
    let mut send = |event: Event| {
        if let ReedlineEvent::Edit(commands) =
            mode.parse_event(event.try_into().expect("pressed key"))
        {
            editor.run_edit_commands(&commands);
        }
    };
    send(Event::Paste("if ok then\n  1\n  ".to_owned()));
    for ch in "else".chars() {
        send(Event::Key(KeyEvent::new(
            KeyCode::Char(ch),
            KeyModifiers::NONE,
        )));
    }
    send(Event::Paste("\n2".to_owned()));
    send(Event::Key(KeyEvent::new(
        KeyCode::Char('q'),
        KeyModifiers::ALT,
    )));
    assert_eq!(
        editor.current_buffer_contents(),
        "if ok then\n  1\nelse\n  2"
    );
}

#[test]
fn edit_error_preserves_indentation_and_never_replaces_new_input() {
    use crate::repl::highlighter::FailedInput;
    let input = "  let f () =\n    \"😀\" ++ 1\n";
    let at = input.trim().find('1').expect("failing literal");
    let failed = FailedInput::new(input, at..at + 1);
    let mut editor = Reedline::create();
    super::restore_error(&mut editor, &failed);
    assert_eq!(editor.current_buffer_contents(), input.trim_end());
    assert_eq!(
        editor.current_insertion_point(),
        input.find('1').expect("failing literal")
    );
    editor.run_edit_commands(&[EditCommand::InsertString("show ".to_owned())]);
    super::restore_error(&mut editor, &failed);
    assert_eq!(
        editor.current_buffer_contents(),
        input.trim_end().replace('1', "show 1")
    );
}
