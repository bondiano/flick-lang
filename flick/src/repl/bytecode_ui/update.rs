//! Messages, and the one function that changes the inspector's model.

use crossterm::event::KeyCode;

use super::Exit;
use super::model::{Cursor, Focus, Mode, Model, Place, Pool, Target};
use super::mouse::{Action, Pane};
use crate::repl::view::{ViewProfile, ViewScope};

/// What happened, in the inspector's terms.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Msg {
    /// A cursor key of the current pane: arrows, `j`/`k`, pages, Home/End
    /// and panning.
    Move(KeyCode),
    ToggleScope,
    ToggleMode(Mode),
    /// The next pane or pool, or the one before with `back`.
    Tab {
        back: bool,
    },
    Follow,
    Back,
    CycleReference {
        back: bool,
    },
    StartFind,
    FindKey(KeyCode),
    FindNext,
    Click(Action),
    Scroll(Pane, isize),
    ToggleProfile,
    Edit,
    Quit,
    Resize,
}

/// What the runtime does after an update.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Command {
    Exit(Exit),
    /// Compile the phrase again for the other profile.
    Recompile(ViewProfile),
}

pub(super) fn update(model: &mut Model<'_>, msg: Msg) -> Option<Command> {
    // the notice answers the last action; typing a query or scrolling keeps it
    if !matches!(
        msg,
        Msg::FindKey(_) | Msg::Scroll(..) | Msg::Resize | Msg::ToggleProfile
    ) {
        model.notice = None;
    }
    match msg {
        Msg::Quit => return Some(Command::Exit(Exit::Closed)),
        Msg::Edit => return Some(Command::Exit(Exit::Edit(model.scope))),
        Msg::ToggleProfile => {
            let profile = if model.view.release {
                ViewProfile::Debug
            } else {
                ViewProfile::Release
            };
            return Some(Command::Recompile(profile));
        }
        Msg::Resize => {}
        Msg::Move(key) => move_cursor(model, key),
        Msg::ToggleScope => toggle_scope(model),
        Msg::ToggleMode(mode) => {
            model.mode = if model.mode == mode { Mode::Code } else { mode };
        }
        Msg::Tab { back } => tab(model, back),
        Msg::Follow => follow(model),
        Msg::Back => go_back(model),
        Msg::CycleReference { back } => {
            let count = model.targets().len();
            if model.mode == Mode::Code && count > 0 {
                let step = if back { count - 1 } else { 1 };
                model.reference = (model.reference + step) % count;
            }
        }
        Msg::StartFind => {
            model.mode = Mode::Code;
            model.focus = Focus::Functions;
            model.find = Some(String::new());
        }
        Msg::FindKey(key) => find_key(model, key),
        Msg::FindNext => find_function(model, true),
        Msg::Click(action) => click(model, action),
        Msg::Scroll(pane, rows) => scroll(model, pane, rows),
    }
    None
}

fn click(model: &mut Model<'_>, action: Action) {
    model.find = None;
    match action {
        Action::Scope => toggle_scope(model),
        Action::Mode(mode) => model.mode = mode,
        Action::Focus(focus) => model.focus = focus,
        Action::Function(row) => {
            if model.functions.row != row {
                model.instruction = Cursor::default();
                model.reference = 0;
            }
            model.functions.select(row);
            model.focus = Focus::Instructions;
        }
        Action::Instruction { row, reference } => {
            model.instruction.select(row);
            model.focus = Focus::Instructions;
            model.reference = reference.unwrap_or_default();
            if reference.is_some() {
                follow(model);
            }
        }
    }
}

fn scroll(model: &mut Model<'_>, pane: Pane, rows: isize) {
    let (cursor, len) = match pane {
        Pane::Code(Focus::Functions) => (&mut model.functions, model.visible.len()),
        Pane::Code(Focus::Instructions) => {
            let len = model.function().map_or(0, |f| f.instructions.len());
            (&mut model.instruction, len)
        }
        Pane::Pools => {
            let len = model.pool().len(&model.report().pools);
            (&mut model.pool_items, len)
        }
        Pane::Text => {
            let len = model.raw_text().lines().count();
            (&mut model.text, len)
        }
        Pane::Metrics => (&mut model.metrics, usize::MAX),
    };
    cursor.scroll(rows, len);
}

fn find_key(model: &mut Model<'_>, key: KeyCode) {
    let Some(query) = model.find.as_mut() else {
        return;
    };
    match key {
        KeyCode::Esc => model.find = None,
        KeyCode::Enter => {
            model.last_find = model.find.take().unwrap_or_default();
            find_function(model, false);
        }
        KeyCode::Backspace => {
            query.pop();
        }
        KeyCode::Char(ch) if !ch.is_control() => query.push(ch),
        _ => {}
    }
}

fn find_function(model: &mut Model<'_>, next: bool) {
    if model.last_find.is_empty() {
        return;
    }
    let query = model.last_find.to_lowercase();
    let start = if next {
        model.functions.row.saturating_add(1)
    } else {
        0
    };
    let row = (start..model.visible.len())
        .chain(0..start.min(model.visible.len()))
        .find(|&row| {
            let function = &model.report().functions[model.visible[row]];
            format!("f{}", function.index) == query
                || function
                    .symbol
                    .as_deref()
                    .is_some_and(|symbol| symbol.to_lowercase().contains(&query))
        });
    if let Some(row) = row {
        model.focus = Focus::Functions;
        model.mode = Mode::Code;
        model.functions.select(row);
        model.instruction = Cursor::default();
        model.reference = 0;
        model.find_hits = model.find_hits.wrapping_add(1);
    } else {
        model.notice = Some(format!("No function matching \"{}\"", model.last_find));
    }
}

fn toggle_scope(model: &mut Model<'_>) {
    let current = model.function().map(|f| f.index);
    model.scope = match model.scope {
        ViewScope::PhraseOnly => ViewScope::All,
        ViewScope::All => ViewScope::PhraseOnly,
    };
    model.update_scope(current);
    if model.function().map(|f| f.index) != current {
        model.instruction = Cursor::default();
        model.reference = 0;
    }
    model.text = Cursor::default();
}

fn tab(model: &mut Model<'_>, back: bool) {
    match model.mode {
        Mode::Code => {
            model.focus = match model.focus {
                Focus::Functions => Focus::Instructions,
                Focus::Instructions => Focus::Functions,
            };
        }
        Mode::Pools => {
            let tabs = Pool::ALL.len();
            let step = if back { tabs - 1 } else { 1 };
            model.pool_tab = (model.pool_tab + step) % tabs;
            model.pool_items = Cursor::default();
        }
        Mode::Metrics | Mode::Text => model.mode = Mode::Code,
    }
}

fn move_cursor(model: &mut Model<'_>, key: KeyCode) {
    match model.mode {
        Mode::Code if model.focus == Focus::Functions => {
            let current = model.functions.row;
            model.functions.input(key, model.visible.len(), true);
            if model.functions.row != current {
                model.instruction = Cursor::default();
                model.reference = 0;
            }
        }
        Mode::Code => {
            let current = model.instruction.row;
            let len = model.function().map_or(0, |f| f.instructions.len());
            model.instruction.input(key, len, true);
            if model.instruction.row != current {
                model.reference = 0;
            }
        }
        Mode::Pools => {
            let len = model.pool().len(&model.report().pools);
            model.pool_items.input(key, len, true);
        }
        Mode::Text => {
            let len = model.raw_text().lines().count();
            model.text.input(key, len, false);
        }
        Mode::Metrics => model.metrics.input(key, usize::MAX, false),
    }
}

fn follow(model: &mut Model<'_>) {
    if model.mode == Mode::Code && model.focus == Focus::Functions {
        model.focus = Focus::Instructions;
        return;
    }
    let targets = model.targets();
    let Some(&target) = targets.get(model.reference.min(targets.len().saturating_sub(1))) else {
        return;
    };
    let Some(current) = model.function() else {
        return;
    };
    let previous = Place {
        function: current.index,
        scope: model.scope,
        mode: model.mode,
        focus: model.focus,
        instruction: model.instruction,
        reference: model.reference,
    };
    match target {
        Target::Function(id) => {
            let Some(function) = model.report().functions.iter().find(|f| f.index == id) else {
                return;
            };
            if !function.in_phrase && model.scope == ViewScope::PhraseOnly {
                model.scope = ViewScope::All;
                model.update_scope(Some(id));
            } else if let Some(row) = model.function_row(id) {
                model.functions.select(row);
            }
            model.instruction = Cursor::default();
        }
        Target::Instruction(pc) => {
            let Some(row) = current.instructions.iter().position(|instr| instr.pc == pc) else {
                return;
            };
            model.instruction.select(row);
        }
    }
    model.history.push(previous);
    model.reference = 0;
    model.mode = Mode::Code;
    model.focus = Focus::Instructions;
}

fn go_back(model: &mut Model<'_>) {
    if let Some(place) = model.history.pop() {
        model.scope = place.scope;
        model.mode = place.mode;
        model.focus = place.focus;
        model.update_scope(Some(place.function));
        model.instruction = place.instruction;
        model.reference = place.reference;
    } else if model.mode != Mode::Code {
        model.mode = Mode::Code;
    } else {
        model.focus = Focus::Functions;
    }
}
