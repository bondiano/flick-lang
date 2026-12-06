//! Terminal events as inspector messages.

use crossterm::event::{Event, KeyCode, KeyEvent, KeyEventKind, KeyModifiers};

use super::model::{Mode, Model};
use super::mouse::MouseMap;
use super::update::Msg;

/// The message of `event`, if it means one: keys, clicks and wheel turns
/// on the regions of the last frame, and resizes.
pub(super) fn message(event: &Event, model: &Model<'_>, mouse: &MouseMap) -> Option<Msg> {
    match event {
        Event::Key(key) if key.kind != KeyEventKind::Release => Some(key_message(*key, model)),
        Event::Mouse(event) => mouse.message(*event),
        Event::Resize(_, _) => Some(Msg::Resize),
        _ => None,
    }
}

pub(super) fn key_message(key: KeyEvent, model: &Model<'_>) -> Msg {
    let chord = key
        .modifiers
        .intersects(KeyModifiers::CONTROL | KeyModifiers::ALT);
    // the find prompt takes every plain key, Esc and Enter included
    if model.find.is_some() && !chord {
        return Msg::FindKey(key.code);
    }
    match key.code {
        KeyCode::Esc | KeyCode::Char('q') => Msg::Quit,
        KeyCode::Char('c') if key.modifiers.contains(KeyModifiers::CONTROL) => Msg::Quit,
        KeyCode::Char('e') => Msg::Edit,
        KeyCode::Char('r') => Msg::ToggleProfile,
        KeyCode::Char('a') => Msg::ToggleScope,
        KeyCode::Char('t') => Msg::ToggleMode(Mode::Text),
        KeyCode::Char('m') => Msg::ToggleMode(Mode::Metrics),
        KeyCode::Char('p') => Msg::ToggleMode(Mode::Pools),
        KeyCode::Char('/') => Msg::StartFind,
        KeyCode::Char('n') => Msg::FindNext,
        KeyCode::Tab => Msg::Tab { back: false },
        KeyCode::BackTab => Msg::Tab { back: true },
        KeyCode::Enter => Msg::Follow,
        KeyCode::Backspace => Msg::Back,
        KeyCode::Char('[') => Msg::CycleReference { back: true },
        KeyCode::Char(']') => Msg::CycleReference { back: false },
        code => Msg::Move(code),
    }
}
