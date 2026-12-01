//! Native terminal presentation shared by the REPL pager and inspector.

use std::env;
use std::io::{self, IsTerminal as _, Stdout, Write};

use crossterm::cursor::Show;
use crossterm::execute;
use crossterm::terminal::{
    EnterAlternateScreen, LeaveAlternateScreen, disable_raw_mode, enable_raw_mode, size,
};
use ratatui::Terminal;
use ratatui::backend::CrosstermBackend;

use super::engine::ReplEngine;
use super::output::current_terminal_width;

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
    let width = size()
        .ok()
        .filter(|&(columns, _)| columns > 0)
        .map_or_else(current_terminal_width, |(columns, _)| usize::from(columns));
    render_welcome(stdout, engine.backend_name(), color, width)?;
    stdout.flush()
}

fn render_welcome(
    stdout: &mut impl Write,
    backend: &str,
    color: bool,
    width: usize,
) -> io::Result<()> {
    const RAIL_WIDTH: usize = 32;
    const COMPACT_WIDTH: usize = 23;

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
    let title = format!("  FLICK  {version} · {backend}");
    if title.chars().count() > width {
        writeln!(stdout, "\n  {violet}FLICK{reset}  {version}\n  {backend}\n")?;
    } else {
        writeln!(stdout, "\n  {violet}FLICK{reset}  {version} · {backend}\n")?;
    }

    for (track, accent, label, keys) in [
        ("    ╭────●", violet, "Explore", ":ls  :doc"),
        ("●───┼────●", amber, "Run", "Enter"),
        ("    ╰────●", cobalt, "Inspect", ":bc  :tui"),
    ] {
        match width {
            RAIL_WIDTH.. => {
                writeln!(stdout, "  {accent}{track}{reset}  {label:<7}  {keys}")?;
            }
            COMPACT_WIDTH.. => {
                writeln!(stdout, "  {accent}●{reset}  {label:<7}  {keys}")?;
            }
            _ => writeln!(stdout, "  {accent}●{reset}  {label}\n     {keys}")?,
        }
    }
    writeln!(stdout, "\n  :? help · :q quit\n")
}

#[cfg(test)]
mod tests {
    use super::render_welcome;

    fn welcome(width: usize) -> String {
        let mut output = Vec::new();
        render_welcome(&mut output, "vm", false, width).expect("render welcome");
        String::from_utf8(output).expect("UTF-8 welcome")
    }

    #[test]
    fn welcome_aligns_the_junction_stations_labels_and_keys() {
        let output = welcome(80);
        for (junction, label, key) in [
            ('╭', "Explore", ":ls"),
            ('┼', "Run", "Enter"),
            ('╰', "Inspect", ":bc"),
        ] {
            let row = output
                .lines()
                .find(|line| line.contains(label))
                .expect(label);
            assert_eq!(row.chars().position(|ch| ch == junction), Some(6));
            let station = row.rfind('●').expect("destination station");
            assert_eq!(row[..station].chars().count(), 11);
            let column = |text| row[..row.find(text).expect(text)].chars().count();
            assert_eq!(column(label), 14);
            assert_eq!(column(key), 23);
        }
    }

    #[test]
    fn welcome_keeps_shortcut_rows_inside_narrow_terminals() {
        for width in [20, 23, 31, 32] {
            let output = welcome(width);
            assert!(output.lines().all(|line| line.chars().count() <= width));
            for shortcut in [":ls", ":doc", "Enter", ":bc", ":tui", ":?", ":q"] {
                assert!(output.contains(shortcut));
            }
        }
    }
}
