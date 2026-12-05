//! Interactive inspector for a prepared tier-1 bytecode image, in the Elm
//! architecture: [`input::message`] turns a terminal event into a message,
//! [`update::update`] alone changes the [`model::Model`] and names what the
//! runtime does next, and [`view::draw`] makes the frame from the model,
//! over which [`motion`] plays short transitions.

use std::io;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use crossterm::event;

use super::bytecode::BytecodeView;
use super::pager;
use super::terminal::Screen;
use super::tui::kit::with_mouse;
use super::view::{CodeViewOptions, ViewProfile, ViewScope};

mod input;
mod instruction;
mod model;
mod motion;
mod mouse;
#[cfg(test)]
mod tests;
mod update;
mod view;
mod view_code;
mod view_detail;
mod view_metrics;

use model::Model;
use motion::Motion;
use update::{Command, update};

/// How often a frame is drawn while a transition plays, and how long the
/// inspector waits for input when nothing moves.
const FRAME: Duration = Duration::from_millis(16);
const IDLE: Duration = Duration::from_millis(100);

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
    with_mouse(|| event_loop(screen, view, color, interrupt, recompile))
}

fn event_loop(
    screen: &mut Screen,
    view: &mut BytecodeView,
    color: bool,
    interrupt: &AtomicBool,
    mut recompile: impl FnMut(&str, CodeViewOptions) -> Result<BytecodeView, String>,
) -> io::Result<Exit> {
    let mut model = Model::new(view);
    let mut motion = Motion::new(color);
    let mut mouse = mouse::MouseMap::default();
    let mut redraw = true;
    loop {
        if interrupt.swap(false, Ordering::AcqRel) {
            view.options.scope = model.scope;
            return Ok(Exit::Closed);
        }
        if redraw || motion.running() {
            screen.draw(|frame| {
                let drawn = view::draw(frame, &mut model, color);
                motion.render(frame, &model, &drawn.areas, Instant::now());
                mouse = drawn.mouse;
            })?;
            redraw = false;
        }
        let wait = if motion.running() { FRAME } else { IDLE };
        if !event::poll(wait)? {
            continue;
        }
        let Some(msg) = input::message(&event::read()?, &model, &mouse) else {
            continue;
        };
        motion.before(&model);
        redraw = true;
        match update(&mut model, msg) {
            None => {}
            Some(Command::Exit(exit)) => {
                view.options.scope = model.scope;
                return Ok(exit);
            }
            Some(Command::Recompile(profile)) => {
                let compiled = compile(screen, &mut model, profile, color, &mut recompile)?;
                if let Some(updated) = compiled {
                    let prefs = model.preferences();
                    *view = updated;
                    model = Model::with_preferences(view, &prefs);
                }
            }
        }
    }
}

/// Compiles the phrase again for `profile`, saying so while it works and
/// why when it fails.
fn compile(
    screen: &mut Screen,
    model: &mut Model<'_>,
    profile: ViewProfile,
    color: bool,
    recompile: &mut impl FnMut(&str, CodeViewOptions) -> Result<BytecodeView, String>,
) -> io::Result<Option<BytecodeView>> {
    model.notice = Some(format!("Compiling {profile:?} profile…"));
    screen.draw(|frame| {
        view::draw(frame, model, color);
    })?;
    let options = CodeViewOptions {
        profile,
        scope: model.scope,
        ..model.view.options
    };
    Ok(match recompile(&model.view.phrase, options) {
        Ok(view) => Some(view),
        Err(error) => {
            let error = pager::plain_text(&error);
            let first_line = error.lines().find(|line| !line.trim().is_empty());
            model.notice = Some(format!(
                "Compilation failed · {}",
                first_line.unwrap_or("No diagnostic")
            ));
            None
        }
    })
}
