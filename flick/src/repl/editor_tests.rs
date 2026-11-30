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
fn prompt_renders_emacs_vi_and_focused_module_markers() {
    let slot = Arc::new(Mutex::new(None));
    let prompt = FlickPrompt::with_module_slot(false, Arc::clone(&slot));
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
