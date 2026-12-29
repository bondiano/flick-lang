//! Scrollable, searchable presentation of read-only REPL output.

use std::io;
use std::mem;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use crossterm::event::{self, Event, KeyCode, KeyEvent, KeyEventKind, KeyModifiers};
use ratatui::Frame;
use ratatui::layout::{Constraint, Layout, Rect};
use ratatui::style::{Color, Style};
use ratatui::text::{Line, Span};
use ratatui::widgets::Paragraph;

use super::terminal;
use super::tui::kit::{Palette, Transitions, flash, highlight, select, sweep};

const FRAME: Duration = Duration::from_millis(16);
const IDLE: Duration = Duration::from_millis(100);

pub(super) fn show(title: &str, text: &str, color: bool, interrupt: &AtomicBool) -> io::Result<()> {
    let lines: Vec<_> = text.lines().map(|line| styled_line(line, color)).collect();
    let width = lines.iter().map(Line::width).max().unwrap_or_default();
    let mut pager = Pager::default();
    let mut motion = Motion::new(color);
    let mut redraw = true;
    terminal::with_terminal(|screen| {
        let mut height = 1;
        loop {
            if interrupt.swap(false, Ordering::AcqRel) {
                break;
            }
            if redraw || motion.running() {
                screen.draw(|frame| {
                    let drawn = draw(frame, title, &lines, width, &mut pager, color);
                    height = drawn.height;
                    motion.render(frame, &pager, &drawn, Instant::now());
                })?;
                redraw = false;
            }
            let wait = if motion.running() { FRAME } else { IDLE };
            if !event::poll(wait)? {
                continue;
            }
            match event::read()? {
                Event::Key(key) if key.kind != KeyEventKind::Release => {
                    motion.before(&pager);
                    redraw = true;
                    if !pager.handle(key, &lines, height) {
                        break;
                    }
                }
                Event::Resize(_, _) => redraw = true,
                _ => {}
            }
        }
        Ok(())
    })
}

#[derive(Default)]
struct Drawn {
    height: usize,
    found_row: Option<Rect>,
    no_match: Option<Rect>,
}

fn draw(
    frame: &mut Frame<'_>,
    title: &str,
    lines: &[Line<'_>],
    width: usize,
    pager: &mut Pager,
    color: bool,
) -> Drawn {
    let palette = Palette::new(color);
    let accent = if color {
        Style::default().fg(Color::Rgb(183, 165, 255))
    } else {
        Style::default()
    };
    let [header, body, footer] = Layout::vertical([
        Constraint::Length(1),
        Constraint::Fill(1),
        Constraint::Length(1),
    ])
    .areas(frame.area());
    let height = usize::from(body.height).max(1);
    pager.top = pager.top.min(lines.len().saturating_sub(height));
    let columns = width.saturating_sub(usize::from(body.width));
    pager.column = pager.column.min(u16::try_from(columns).unwrap_or(u16::MAX));
    let end = (pager.top + height).min(lines.len());
    frame.render_widget(
        Paragraph::new(format!("●──── {title}")).style(accent.bold()),
        header,
    );
    let mut visible = lines[pager.top..end].to_vec();
    let mut found_row = None;
    if let Some(selected) = pager.found.and_then(|index| index.checked_sub(pager.top))
        && let Some(line) = visible.get_mut(selected)
    {
        *line = select(mem::take(line), true, palette);
        if let Ok(dy) = u16::try_from(selected)
            && let Some(y) = body.y.checked_add(dy)
            && y < body.bottom()
        {
            found_row = Some(Rect::new(body.x, y, body.width, 1));
        }
    }
    frame.render_widget(Paragraph::new(visible).scroll((0, pager.column)), body);
    highlight(frame, found_row, palette);

    let mut no_match = None;
    if let Some(input) = &pager.input {
        frame.render_widget(Paragraph::new(format!("/{input}")).style(accent), footer);
    } else {
        let first = if lines.is_empty() { 0 } else { pager.top + 1 };
        let base = format!(
            "q Quit  / Find  ↑↓ Scroll  ←→ Pan  Space Next  {first}–{end}/{}",
            lines.len()
        );
        if pager.no_match {
            let prefix = "  ·  ";
            let label = "No match";
            let start = base.chars().count() + prefix.chars().count();
            let miss_style = if color {
                palette.amber
            } else {
                Style::default()
            };
            frame.render_widget(
                Line::from(vec![
                    Span::styled(base, accent),
                    Span::styled(prefix, accent),
                    Span::styled(label, miss_style),
                ]),
                footer,
            );
            if let Some(x) = u16::try_from(start)
                .ok()
                .and_then(|dx| footer.x.checked_add(dx))
                && x < footer.right()
            {
                let span_width = u16::try_from(label.len())
                    .unwrap_or(u16::MAX)
                    .min(footer.right().saturating_sub(x));
                no_match = Some(Rect::new(x, footer.y, span_width, 1));
            }
        } else {
            frame.render_widget(Paragraph::new(base).style(accent), footer);
        }
    }

    Drawn {
        height,
        found_row,
        no_match,
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
enum Slot {
    #[default]
    Match,
    NoMatch,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Glance {
    search_hits: u64,
    search_misses: u64,
}

impl Glance {
    const fn of(pager: &Pager) -> Self {
        Self {
            search_hits: pager.search_hits,
            search_misses: pager.search_misses,
        }
    }
}

struct Motion {
    transitions: Transitions<Slot>,
    before: Option<Glance>,
}

impl Motion {
    fn new(enabled: bool) -> Self {
        Self {
            transitions: Transitions::new(enabled),
            before: None,
        }
    }

    fn running(&self) -> bool {
        self.transitions.running() || self.before.is_some()
    }

    fn before(&mut self, pager: &Pager) {
        if self.transitions.enabled() && self.before.is_none() {
            self.before = Some(Glance::of(pager));
        }
    }

    fn render(&mut self, frame: &mut Frame<'_>, pager: &Pager, drawn: &Drawn, now: Instant) {
        if let Some(before) = self.before.take() {
            let after = Glance::of(pager);
            if after.search_hits != before.search_hits
                && let Some(row) = drawn.found_row
            {
                self.transitions.play(Slot::Match, sweep(240), row);
            }
            if after.search_misses != before.search_misses
                && let Some(area) = drawn.no_match
            {
                self.transitions.play(Slot::NoMatch, flash(320), area);
            }
        }
        self.transitions.render(frame, now);
    }
}

#[derive(Default)]
struct Pager {
    top: usize,
    column: u16,
    input: Option<String>,
    query: String,
    found: Option<usize>,
    no_match: bool,
    search_hits: u64,
    search_misses: u64,
}

impl Pager {
    fn handle(&mut self, key: KeyEvent, lines: &[Line<'_>], height: usize) -> bool {
        if key.code == KeyCode::Char('c') && key.modifiers.contains(KeyModifiers::CONTROL) {
            return false;
        }
        if let Some(input) = self.input.as_mut() {
            match key.code {
                KeyCode::Enter => {
                    self.query = mem::take(input);
                    self.input = None;
                    self.found = None;
                    self.find(lines, SearchDirection::Forward);
                }
                KeyCode::Esc => self.input = None,
                KeyCode::Backspace => {
                    input.pop();
                }
                KeyCode::Char(ch) if !key.modifiers.contains(KeyModifiers::CONTROL) => {
                    input.push(ch);
                }
                _ => {}
            }
            return true;
        }

        let page = height.saturating_sub(1).max(1);
        match key.code {
            KeyCode::Char('q') | KeyCode::Esc => return false,
            KeyCode::Down | KeyCode::Char('j') => self.top = self.top.saturating_add(1),
            KeyCode::Up | KeyCode::Char('k') => self.top = self.top.saturating_sub(1),
            KeyCode::PageDown | KeyCode::Char(' ') => self.top = self.top.saturating_add(page),
            KeyCode::PageUp | KeyCode::Char('b') => {
                self.top = self.top.saturating_sub(page);
            }
            KeyCode::Home | KeyCode::Char('g') => self.top = 0,
            KeyCode::End | KeyCode::Char('G') => self.top = lines.len().saturating_sub(height),
            KeyCode::Left => self.column = self.column.saturating_sub(4),
            KeyCode::Right => self.column = self.column.saturating_add(4),
            KeyCode::Char('/') => {
                self.input = Some(String::new());
                self.no_match = false;
            }
            KeyCode::Char('n') => self.find(lines, SearchDirection::Forward),
            KeyCode::Char('N') => self.find(lines, SearchDirection::Backward),
            _ => {}
        }
        true
    }

    fn find(&mut self, lines: &[Line<'_>], direction: SearchDirection) {
        if self.query.is_empty() || lines.is_empty() {
            self.no_match = false;
            return;
        }
        let start = self.found.map_or(self.top, |index| match direction {
            SearchDirection::Forward => index + 1,
            SearchDirection::Backward => index + lines.len() - 1,
        }) % lines.len();
        let matches = |index: &usize| match lines[*index].spans.as_slice() {
            [span] => span.content.contains(&self.query),
            spans => spans
                .iter()
                .map(|span| span.content.as_ref())
                .collect::<String>()
                .contains(&self.query),
        };
        let found = match direction {
            SearchDirection::Forward => (start..lines.len()).chain(0..start).find(matches),
            SearchDirection::Backward => (0..=start)
                .rev()
                .chain((start + 1..lines.len()).rev())
                .find(matches),
        };
        self.no_match = found.is_none();
        if let Some(index) = found {
            self.found = found;
            self.top = index;
            self.column = 0;
            self.search_hits = self.search_hits.wrapping_add(1);
        } else {
            self.search_misses = self.search_misses.wrapping_add(1);
        }
    }
}

#[derive(Clone, Copy)]
enum SearchDirection {
    Forward,
    Backward,
}

/// Converts the SGR sequences produced by code views into widget styles.
fn styled_line(line: &str, color: bool) -> Line<'_> {
    let mut style = Style::default();
    let mut parts = line.split('\x1b');
    let mut spans = Vec::new();
    if let Some(prefix) = parts.next() {
        push_span(&mut spans, prefix, style);
    }
    for part in parts {
        let text = if let Some((code, text)) = part
            .strip_prefix('[')
            .and_then(|part| part.split_once('m'))
            .filter(|(code, _)| code.bytes().all(|b| b.is_ascii_digit() || b == b';'))
        {
            if color {
                style = match code {
                    "2" | "2;37" => Style::default().dim(),
                    "1;34" => Style::default().fg(Color::Blue).bold(),
                    "32" => Style::default().fg(Color::Green),
                    "33" => Style::default().fg(Color::Yellow),
                    "36" => Style::default().fg(Color::Cyan),
                    "1;35" => Style::default().fg(Color::Magenta).bold(),
                    _ => Style::default(),
                };
            }
            text
        } else {
            part
        };
        push_span(&mut spans, text, style);
    }
    Line::from(spans)
}

fn push_span<'a>(spans: &mut Vec<Span<'a>>, text: &'a str, style: Style) {
    if text.chars().any(char::is_control) {
        let clean: String = text
            .chars()
            .filter(|&ch| ch == '\t' || !ch.is_control())
            .collect();
        spans.push(Span::styled(clean.replace('\t', "    "), style));
    } else if !text.is_empty() {
        spans.push(Span::styled(text, style));
    }
}

#[cfg(feature = "vm")]
pub(super) fn plain_text(text: &str) -> String {
    text.lines()
        .map(|line| {
            styled_line(line, false)
                .spans
                .into_iter()
                .map(|span| span.content)
                .collect::<String>()
        })
        .collect::<Vec<_>>()
        .join("\n")
}

#[cfg(test)]
mod tests {
    use std::time::{Duration, Instant};

    use crossterm::event::{KeyCode, KeyEvent, KeyModifiers};
    use ratatui::Terminal;
    use ratatui::backend::TestBackend;
    use ratatui::buffer::Buffer;
    use ratatui::text::Line;

    use super::{Motion, Pager, draw, styled_line};

    fn key(code: KeyCode) -> KeyEvent {
        KeyEvent::new(code, KeyModifiers::NONE)
    }

    fn render(
        terminal: &mut Terminal<TestBackend>,
        lines: &[Line<'_>],
        width: usize,
        pager: &mut Pager,
        motion: Option<(&mut Motion, Instant)>,
    ) -> Buffer {
        terminal
            .draw(|frame| {
                let drawn = draw(frame, "REPL guide", lines, width, pager, true);
                if let Some((motion, now)) = motion {
                    motion.render(frame, pager, &drawn, now);
                }
            })
            .expect("draw pager frame");
        terminal.backend().buffer().clone()
    }

    #[test]
    fn search_hit_sweeps_match_and_miss_flashes_no_match() {
        let source = "alpha\nbeta\ngamma\nbeta again";
        let lines: Vec<_> = source.lines().map(|line| styled_line(line, true)).collect();
        let width = lines.iter().map(Line::width).max().unwrap_or(0);
        let mut pager = Pager::default();
        let mut motion = Motion::new(true);
        let mut terminal = Terminal::new(TestBackend::new(100, 8)).expect("test terminal");
        let start = Instant::now();

        // opening and scrolling do not trigger any transition
        let still = render(&mut terminal, &lines, width, &mut pager, None);
        let opening = render(
            &mut terminal,
            &lines,
            width,
            &mut pager,
            Some((&mut motion, start)),
        );
        assert_eq!(opening, still);
        assert!(!motion.running());

        // search hit sweeps the matched line then settles
        pager.handle(key(KeyCode::Char('/')), &lines, 6);
        for ch in "beta".chars() {
            pager.handle(key(KeyCode::Char(ch)), &lines, 6);
        }
        motion.before(&pager);
        pager.handle(key(KeyCode::Enter), &lines, 6);
        let still_hit = render(&mut terminal, &lines, width, &mut pager, None);
        let swept = render(
            &mut terminal,
            &lines,
            width,
            &mut pager,
            Some((&mut motion, start)),
        );
        assert_ne!(swept, still_hit, "search match sweeps its row");
        let t1 = start + Duration::from_secs(1);
        assert_eq!(
            render(
                &mut terminal,
                &lines,
                width,
                &mut pager,
                Some((&mut motion, t1))
            ),
            still_hit
        );
        assert!(!motion.running());

        // search miss flashes `No match` in the status line then settles
        pager.handle(key(KeyCode::Char('/')), &lines, 6);
        for ch in "missing".chars() {
            pager.handle(key(KeyCode::Char(ch)), &lines, 6);
        }
        motion.before(&pager);
        pager.handle(key(KeyCode::Enter), &lines, 6);
        let still_miss = render(&mut terminal, &lines, width, &mut pager, None);
        let flashed = render(
            &mut terminal,
            &lines,
            width,
            &mut pager,
            Some((&mut motion, t1)),
        );
        assert_ne!(flashed, still_miss, "search miss flashes No match");
        let t2 = t1 + Duration::from_secs(1);
        assert_eq!(
            render(
                &mut terminal,
                &lines,
                width,
                &mut pager,
                Some((&mut motion, t2))
            ),
            still_miss
        );
        assert!(!motion.running());

        // without color nothing animates
        let mut plain = Motion::new(false);
        plain.before(&pager);
        assert!(!plain.running());
    }
}
