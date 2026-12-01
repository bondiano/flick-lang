//! Scrollable, searchable presentation of read-only REPL output.

use std::io;
use std::mem;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use crossterm::event::{self, Event, KeyCode, KeyEvent, KeyEventKind, KeyModifiers};
use ratatui::layout::{Constraint, Layout};
use ratatui::style::{Color, Modifier, Style};
use ratatui::text::{Line, Span};
use ratatui::widgets::Paragraph;

use super::terminal;

pub(super) fn show(title: &str, text: &str, color: bool, interrupt: &AtomicBool) -> io::Result<()> {
    let lines: Vec<_> = text.lines().map(|line| styled_line(line, color)).collect();
    let width = lines.iter().map(Line::width).max().unwrap_or_default();
    let mut pager = Pager::default();
    let accent = if color {
        Style::default().fg(Color::Rgb(183, 165, 255))
    } else {
        Style::default()
    };
    terminal::with_terminal(|screen| {
        loop {
            let mut height = 1;
            screen.draw(|frame| {
                let [header, body, footer] = Layout::vertical([
                    Constraint::Length(1),
                    Constraint::Fill(1),
                    Constraint::Length(1),
                ])
                .areas(frame.area());
                height = usize::from(body.height).max(1);
                pager.top = pager.top.min(lines.len().saturating_sub(height));
                let columns = width.saturating_sub(usize::from(body.width));
                pager.column = pager.column.min(u16::try_from(columns).unwrap_or(u16::MAX));
                let end = (pager.top + height).min(lines.len());
                frame.render_widget(
                    Paragraph::new(format!("●──── {title}")).style(accent.bold()),
                    header,
                );
                let mut visible = lines[pager.top..end].to_vec();
                if let Some(selected) = pager.found.and_then(|index| index.checked_sub(pager.top))
                    && let Some(line) = visible.get_mut(selected)
                {
                    line.style = line.style.add_modifier(Modifier::REVERSED);
                }
                frame.render_widget(Paragraph::new(visible).scroll((0, pager.column)), body);
                let status = if let Some(input) = &pager.input {
                    format!("/{input}")
                } else {
                    let first = if lines.is_empty() { 0 } else { pager.top + 1 };
                    format!(
                        "q Quit  / Find  ↑↓ Scroll  ←→ Pan  Space Next  {first}–{end}/{}{}",
                        lines.len(),
                        if pager.no_match { "  ·  No match" } else { "" },
                    )
                };
                frame.render_widget(Paragraph::new(status).style(accent), footer);
            })?;
            let Some(event) = wait_event(interrupt)? else {
                break;
            };
            if let Event::Key(key) = event
                && key.kind != KeyEventKind::Release
                && !pager.handle(key, &lines, height)
            {
                break;
            }
        }
        Ok(())
    })
}

fn wait_event(interrupt: &AtomicBool) -> io::Result<Option<Event>> {
    while !interrupt.swap(false, Ordering::AcqRel) {
        if event::poll(Duration::from_millis(100))? {
            return event::read().map(Some);
        }
    }
    Ok(None)
}

#[derive(Default)]
struct Pager {
    top: usize,
    column: u16,
    input: Option<String>,
    query: String,
    found: Option<usize>,
    no_match: bool,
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
