//! Interactive inspector for a prepared tier-1 bytecode image.

use std::io;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use crossterm::event::{self, Event, KeyCode, KeyEvent, KeyEventKind, KeyModifiers};

use super::bytecode::BytecodeView;
use super::pager;
use super::terminal::Screen;
use super::view::{CodeViewOptions, ViewProfile, ViewScope};

mod instruction;
mod mouse;
mod render;
mod render_code;
mod state;
#[cfg(test)]
mod tests;

use state::Explorer;

/// Carries actions that need the REPL editor or compiler out of the viewer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Exit {
    Closed,
    Edit(ViewScope),
}

pub(super) fn run_on_screen(
    screen: &mut Screen,
    view: &mut BytecodeView,
    color: bool,
    interrupt: &AtomicBool,
    recompile: impl FnMut(&str, CodeViewOptions) -> Result<BytecodeView, String>,
) -> io::Result<Exit> {
    mouse::with_capture(|| event_loop(screen, view, color, interrupt, recompile))
}

fn event_loop(
    screen: &mut Screen,
    view: &mut BytecodeView,
    color: bool,
    interrupt: &AtomicBool,
    mut recompile: impl FnMut(&str, CodeViewOptions) -> Result<BytecodeView, String>,
) -> io::Result<Exit> {
    let mut explorer = Explorer::new(view);
    let mut mouse = mouse::MouseMap::default();
    let mut redraw = true;
    loop {
        if interrupt.swap(false, Ordering::AcqRel) {
            view.options.scope = explorer.scope;
            return Ok(Exit::Closed);
        }
        if redraw {
            screen.draw(|frame| mouse = render::draw(frame, &mut explorer, color))?;
            redraw = false;
        }
        if !event::poll(Duration::from_millis(100))? {
            continue;
        }
        match event::read()? {
            Event::Key(key) if key.kind != KeyEventKind::Release => {
                if explorer.find.is_some()
                    && !key
                        .modifiers
                        .intersects(KeyModifiers::CONTROL | KeyModifiers::ALT)
                {
                    explorer.find_input(key.code);
                    redraw = true;
                    continue;
                }
                if let Some(exit) = exit_action(key, explorer.scope) {
                    view.options.scope = explorer.scope;
                    return Ok(exit);
                }
                if key.code == KeyCode::Char('r') {
                    if let Some(updated) =
                        switch_profile(screen, &mut explorer, color, &mut recompile)?
                    {
                        let prefs = explorer.preferences();
                        *view = updated;
                        explorer = Explorer::with_preferences(view, &prefs);
                    }
                } else {
                    explorer.input(key.code);
                }
                redraw = true;
            }
            Event::Mouse(event) => redraw = mouse.input(event, &mut explorer),
            Event::Resize(_, _) => redraw = true,
            _ => {}
        }
    }
}

fn switch_profile(
    screen: &mut Screen,
    explorer: &mut Explorer<'_>,
    color: bool,
    recompile: &mut impl FnMut(&str, CodeViewOptions) -> Result<BytecodeView, String>,
) -> io::Result<Option<BytecodeView>> {
    let profile = if explorer.view.release {
        ViewProfile::Debug
    } else {
        ViewProfile::Release
    };
    explorer.notice = Some(format!("Compiling {profile:?} profile…"));
    screen.draw(|frame| {
        render::draw(frame, explorer, color);
    })?;
    let options = CodeViewOptions {
        profile,
        scope: explorer.scope,
        ..explorer.view.options
    };
    Ok(match recompile(&explorer.view.phrase, options) {
        Ok(view) => Some(view),
        Err(error) => {
            let error = pager::plain_text(&error);
            let first_line = error.lines().find(|line| !line.trim().is_empty());
            explorer.notice = Some(format!(
                "Compilation failed · {}",
                first_line.unwrap_or("No diagnostic")
            ));
            None
        }
    })
}

fn exit_action(key: KeyEvent, scope: ViewScope) -> Option<Exit> {
    match key.code {
        KeyCode::Esc | KeyCode::Char('q') => Some(Exit::Closed),
        KeyCode::Char('c') if key.modifiers.contains(KeyModifiers::CONTROL) => Some(Exit::Closed),
        KeyCode::Char('e') => Some(Exit::Edit(scope)),
        _ => None,
    }
}
