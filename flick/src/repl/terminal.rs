//! Native terminal presentation shared by the REPL pager and inspector.

use std::env;
use std::io::{self, IsTerminal as _, Stdout, Write};

use crossterm::cursor::Show;
use crossterm::execute;
use crossterm::terminal::{
    EnterAlternateScreen, LeaveAlternateScreen, disable_raw_mode, enable_raw_mode,
};
use ratatui::Terminal;
use ratatui::backend::CrosstermBackend;

use super::engine::ReplEngine;

pub(super) fn available() -> bool {
    io::stdin().is_terminal()
        && io::stdout().is_terminal()
        && env::var("TERM").ok().as_deref() != Some("dumb")
}

pub(super) type Screen = Terminal<CrosstermBackend<Stdout>>;

/// Run a full-screen view and restore the REPL terminal on every exit path.
pub(super) fn with_terminal<T>(run: impl FnOnce(&mut Screen) -> io::Result<T>) -> io::Result<T> {
    enable_raw_mode()?;
    let mut guard = AlternateScreen { active: true };
    let result = execute!(io::stdout(), EnterAlternateScreen)
        .and_then(|()| Terminal::new(CrosstermBackend::new(io::stdout())))
        .and_then(|mut terminal| run(&mut terminal));
    let restored = guard.restore();
    result.and_then(|value| restored.map(|()| value))
}

struct AlternateScreen {
    active: bool,
}

impl AlternateScreen {
    fn restore(&mut self) -> io::Result<()> {
        let raw = disable_raw_mode();
        let screen = execute!(io::stdout(), LeaveAlternateScreen);
        let cursor = execute!(io::stdout(), Show);
        let result = raw.and(screen).and(cursor);
        if result.is_ok() {
            self.active = false;
        }
        result
    }
}

impl Drop for AlternateScreen {
    fn drop(&mut self) {
        if self.active {
            let _ = self.restore();
        }
    }
}

pub(super) fn write_welcome(
    stdout: &mut impl Write,
    engine: &impl ReplEngine,
    color: bool,
) -> io::Result<()> {
    let (violet, amber, cobalt, reset) = if color {
        (
            "\x1b[38;2;183;165;255m",
            "\x1b[38;2;255;194;14m",
            "\x1b[38;2;91;157;255m",
            "\x1b[0m",
        )
    } else {
        ("", "", "", "")
    };
    let version = env!("CARGO_PKG_VERSION");
    let backend = engine.backend_name();
    writeln!(
        stdout,
        "\n  {violet}FLICK{reset}  {version} · {backend}\n\n\
         \x20    {violet}╭────●{reset}  Explore  :ls  :doc\n\
         \x20 {amber}●───┼────●{reset}  Run      Enter\n\
         \x20    {cobalt}╰────●{reset}  Inspect  :bc  :tui\n\n\
         \x20 :?  help   ·   :q  quit\n"
    )?;
    stdout.flush()
}
