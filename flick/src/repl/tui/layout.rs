//! Shared terminal visual primitives for the inspector and debugger.

use ratatui::Frame;
use ratatui::layout::{Constraint, Layout, Rect};
use ratatui::style::{Color, Modifier, Style};
use ratatui::text::{Line, Span, Text};
use ratatui::widgets::{Block, BorderType, Paragraph};

const VIOLET: Color = Color::Rgb(183, 165, 255);
const AMBER: Color = Color::Rgb(255, 194, 14);

#[derive(Clone, Copy)]
pub(super) struct Palette {
    violet: Style,
    amber: Style,
}

impl Palette {
    pub(super) fn new(color: bool) -> Self {
        let bold = Style::default().add_modifier(Modifier::BOLD);
        let selected = Style::default().add_modifier(Modifier::REVERSED);
        Self {
            violet: if color { bold.fg(VIOLET) } else { bold },
            amber: if color { bold.fg(AMBER) } else { selected },
        }
    }

    pub(super) const fn accent(self) -> Style {
        self.amber
    }
}

pub(super) fn screen(
    frame: &mut Frame<'_>,
    title: &str,
    status: &str,
    controls: &str,
    palette: Palette,
) -> Rect {
    let [header, body, footer] = Layout::vertical([
        Constraint::Length(1),
        Constraint::Min(0),
        Constraint::Length(1),
    ])
    .areas(frame.area());
    frame.render_widget(
        Line::from(vec![
            Span::styled(format!("●━━ Flick {title} "), palette.violet),
            Span::raw(" ━╾  "),
            Span::raw(terminal_text(status)),
        ]),
        header,
    );
    frame.render_widget(Line::raw(controls), footer);
    body
}

pub(super) fn panel(
    frame: &mut Frame<'_>,
    area: Rect,
    title: &str,
    text: impl Into<Text<'static>>,
    scroll: (u16, u16),
    selected: bool,
    palette: Palette,
) {
    let border = if selected {
        palette.violet
    } else {
        Style::default()
    };
    let block = Block::bordered()
        .border_type(BorderType::Rounded)
        .border_style(border)
        .title(format!(" {title} "));
    frame.render_widget(Paragraph::new(text).block(block).scroll(scroll), area);
}

pub(super) fn draw_inspector(
    frame: &mut Frame<'_>,
    backend: &str,
    tabs: &[&str],
    selected: usize,
    contents: &str,
    scroll: (u16, u16),
    color: bool,
) {
    let palette = Palette::new(color);
    let area = screen(
        frame,
        "Inspector",
        backend,
        "Tab switch view  ↑↓ scroll  ←→ pan  PgUp/PgDn  q return to REPL",
        palette,
    );
    let [tab_bar, body] = Layout::vertical([Constraint::Length(1), Constraint::Min(0)]).areas(area);
    let tabs_line = tabs
        .iter()
        .enumerate()
        .flat_map(|(idx, tab)| {
            let style = if idx == selected {
                palette.accent()
            } else {
                Style::default()
            };
            [Span::styled(format!(" {tab} "), style), Span::raw("  ")]
        })
        .collect::<Vec<_>>();
    frame.render_widget(Line::from(tabs_line), tab_bar);
    panel(
        frame,
        body,
        tabs[selected],
        contents.to_owned(),
        scroll,
        true,
        palette,
    );
}

pub(super) fn terminal_text(text: &str) -> String {
    text.chars()
        .filter_map(|ch| match ch {
            '\n' => Some(ch),
            '\t' => Some(' '),
            '\r' => None,
            ch if ch.is_control() => Some('�'),
            _ => Some(ch),
        })
        .collect()
}
