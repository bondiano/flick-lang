//! Native terminal presentation shared by the REPL pager and inspector.

use std::env;
use std::io::{self, IsTerminal as _, Stdout, Write};
use std::thread;
use std::time::{Duration, Instant};

use crossterm::cursor::Show;
use crossterm::execute;
use crossterm::terminal::{
    EnterAlternateScreen, LeaveAlternateScreen, disable_raw_mode, enable_raw_mode, size,
};
use ratatui::backend::CrosstermBackend;
use ratatui::style::{Color, Modifier, Style};
use ratatui::text::{Line, Span, Text};
use ratatui::{Terminal, TerminalOptions, Viewport};
use tachyonfx::{EffectRenderer as _, Interpolation, fx};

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
    let lines = welcome_lines(engine.backend_name(), color, width);
    // the banner settles in while the standard library loads behind it
    if color && animate_welcome(&lines).is_ok() {
        return Ok(());
    }
    write_lines(stdout, &lines)?;
    stdout.flush()
}

const VIOLET: (u8, u8, u8) = (183, 165, 255);
const AMBER: Color = Color::Rgb(255, 194, 14);
const COBALT: (u8, u8, u8) = (91, 157, 255);
/// How long the banner takes to settle, and the pause between its frames.
const SETTLE_MS: u32 = 200;
const FRAME: Duration = Duration::from_millis(16);

/// The welcome banner: the wordmark, the session's backend, and a rail of
/// what to try first. Without color it is plain text.
fn welcome_lines(backend: &str, color: bool, width: usize) -> Vec<Line<'static>> {
    const RAIL_WIDTH: usize = 32;
    const COMPACT_WIDTH: usize = 23;

    let paint = |style: Style| if color { style } else { Style::default() };
    let rgb = |(r, g, b): (u8, u8, u8)| Color::Rgb(r, g, b);
    let dim = paint(Style::default().add_modifier(Modifier::DIM));
    let key = paint(Style::default().fg(AMBER));
    let version = env!("CARGO_PKG_VERSION");
    let mut wordmark = vec![Span::raw("  ")];
    for (idx, letter) in "FLICK".chars().enumerate() {
        let shade = gradient(VIOLET, COBALT, idx, 4);
        let style = Style::default().add_modifier(Modifier::BOLD).fg(rgb(shade));
        wordmark.push(Span::styled(letter.to_string(), paint(style)));
    }
    let title = format!("  FLICK  {version} · {backend}");
    let mut lines = vec![Line::default()];
    if title.chars().count() > width {
        wordmark.extend([Span::raw("  "), Span::styled(version, dim)]);
        lines.extend([
            Line::from(wordmark),
            Line::from(vec![Span::raw("  "), Span::styled(backend.to_owned(), key)]),
        ]);
    } else {
        wordmark.extend([
            Span::raw("  "),
            Span::styled(version, dim),
            Span::styled(" · ", dim),
            Span::styled(backend.to_owned(), key),
        ]);
        lines.push(Line::from(wordmark));
    }
    lines.push(Line::default());

    for (track, accent, label, keys) in [
        ("    ╭────●", rgb(VIOLET), "Explore", ":ls  :doc"),
        ("●───┼────●", AMBER, "Run", "Enter"),
        ("    ╰────●", rgb(COBALT), "Inspect", ":bc  :tui"),
    ] {
        let accent = paint(Style::default().fg(accent));
        let keys = Span::styled(keys, key);
        match width {
            RAIL_WIDTH.. => lines.push(Line::from(vec![
                Span::raw("  "),
                Span::styled(track, accent),
                Span::raw(format!("  {label:<7}  ")),
                keys,
            ])),
            COMPACT_WIDTH.. => lines.push(Line::from(vec![
                Span::raw("  "),
                Span::styled("●", accent),
                Span::raw(format!("  {label:<7}  ")),
                keys,
            ])),
            _ => lines.extend([
                Line::from(vec![
                    Span::raw("  "),
                    Span::styled("●", accent),
                    Span::raw(format!("  {label}")),
                ]),
                Line::from(vec![Span::raw("     "), keys]),
            ]),
        }
    }
    lines.extend([
        Line::default(),
        Line::from(vec![
            Span::raw("  "),
            Span::styled(":?", key),
            Span::styled(" help · ", dim),
            Span::styled(":q", key),
            Span::styled(" quit", dim),
        ]),
        Line::default(),
    ]);
    lines
}

/// Step `step` of `steps` between two colors.
fn gradient(from: (u8, u8, u8), to: (u8, u8, u8), step: usize, steps: usize) -> (u8, u8, u8) {
    let mix = |a: u8, b: u8| {
        let (a, b) = (i64::from(a), i64::from(b));
        let step = i64::try_from(step).unwrap_or(0);
        let steps = i64::try_from(steps.max(1)).unwrap_or(1);
        u8::try_from(a + (b - a) * step / steps).unwrap_or(u8::MAX)
    };
    (mix(from.0, to.0), mix(from.1, to.1), mix(from.2, to.2))
}

fn write_lines(stdout: &mut impl Write, lines: &[Line<'_>]) -> io::Result<()> {
    for line in lines {
        for span in &line.spans {
            stdout.write_all(span.content.as_bytes())?;
        }
        writeln!(stdout)?;
    }
    Ok(())
}

/// Draws the banner below the cursor as it settles, then leaves it in the
/// scrollback with the cursor on the line after it. Keys typed meanwhile
/// stay unread for the prompt; raw mode keeps them from echoing.
fn animate_welcome(lines: &[Line<'static>]) -> io::Result<()> {
    let height = u16::try_from(lines.len()).unwrap_or(u16::MAX);
    let options = TerminalOptions {
        viewport: Viewport::Inline(height),
    };
    enable_raw_mode()?;
    let shown = Terminal::with_options(CrosstermBackend::new(io::stdout()), options)
        .and_then(|mut terminal| settle(&mut terminal, lines));
    let raw = disable_raw_mode();
    shown.and(raw)
}

fn settle(
    terminal: &mut Terminal<CrosstermBackend<Stdout>>,
    lines: &[Line<'static>],
) -> io::Result<()> {
    let text = Text::from(lines.to_vec());
    let mut effect = fx::coalesce((SETTLE_MS, Interpolation::QuadOut));
    let mut last = Instant::now();
    loop {
        let now = Instant::now();
        let elapsed = now.saturating_duration_since(last);
        last = now;
        terminal.draw(|frame| {
            let area = frame.area();
            frame.render_widget(&text, area);
            frame.render_effect(&mut effect, area, elapsed);
        })?;
        if effect.done() {
            break;
        }
        thread::sleep(FRAME);
    }
    let bottom = terminal.get_frame().area().bottom();
    terminal.set_cursor_position((0, bottom.saturating_sub(1)))?;
    terminal.show_cursor()?;
    let mut out = io::stdout();
    write!(out, "\r\n")?;
    out.flush()
}

#[cfg(test)]
mod tests {
    use super::{welcome_lines, write_lines};

    fn welcome(width: usize) -> String {
        let mut output = Vec::new();
        write_lines(&mut output, &welcome_lines("vm", false, width)).expect("render welcome");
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
