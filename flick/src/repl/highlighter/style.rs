//! Map lexical and semantic roles to terminal styles.

use anstyle::{AnsiColor, Color as AnColor, Effects, Style as AnStyle};
use reedline::{Color, StyledText};

/// Semantic/lexical highlight category mapped to distinct terminal styles.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HighlightRole {
    Keyword,
    Constructor,
    Type,
    String,
    Comment,
    Number,
    Function,
    Operator,
    Command,
    Namespace,
    Property,
    Parameter,
    Plain,
}

impl HighlightRole {
    /// Returns the canonical [`anstyle::Style`] for this role.
    pub fn anstyle(self) -> AnStyle {
        match self {
            Self::Keyword => AnStyle::new()
                .fg_color(Some(AnsiColor::Magenta.into()))
                .bold(),
            Self::Constructor => AnStyle::new()
                .fg_color(Some(AnsiColor::Yellow.into()))
                .bold(),
            Self::Type => AnStyle::new().fg_color(Some(AnsiColor::Cyan.into())),
            Self::String => AnStyle::new().fg_color(Some(AnsiColor::Green.into())),
            Self::Comment => AnStyle::new()
                .fg_color(Some(AnsiColor::BrightBlack.into()))
                .italic(),
            Self::Number => AnStyle::new().fg_color(Some(AnsiColor::BrightYellow.into())),
            Self::Function => AnStyle::new().fg_color(Some(AnsiColor::Blue.into())),
            Self::Operator => AnStyle::new().fg_color(Some(AnsiColor::BrightMagenta.into())),
            Self::Command => AnStyle::new()
                .fg_color(Some(AnsiColor::BrightCyan.into()))
                .bold(),
            Self::Namespace => AnStyle::new()
                .fg_color(Some(AnsiColor::Cyan.into()))
                .dimmed(),
            Self::Property => AnStyle::new().fg_color(Some(AnsiColor::BrightBlue.into())),
            Self::Parameter => AnStyle::new()
                .fg_color(Some(AnsiColor::White.into()))
                .italic(),
            Self::Plain => AnStyle::new(),
        }
    }

    pub(super) fn push_to_styled_text(self, out: &mut StyledText, text: &str) {
        if text.is_empty() {
            return;
        }
        let an = self.anstyle();
        let fg = match an.get_fg_color() {
            Some(AnColor::Ansi(AnsiColor::Magenta)) => Some(Color::Magenta),
            Some(AnColor::Ansi(AnsiColor::Yellow)) => Some(Color::Yellow),
            Some(AnColor::Ansi(AnsiColor::Cyan)) => Some(Color::Cyan),
            Some(AnColor::Ansi(AnsiColor::Green)) => Some(Color::Green),
            Some(AnColor::Ansi(AnsiColor::BrightBlack)) => Some(Color::DarkGray),
            Some(AnColor::Ansi(AnsiColor::BrightYellow)) => Some(Color::LightYellow),
            Some(AnColor::Ansi(AnsiColor::Blue)) => Some(Color::Blue),
            Some(AnColor::Ansi(AnsiColor::BrightMagenta)) => Some(Color::LightMagenta),
            Some(AnColor::Ansi(AnsiColor::BrightCyan)) => Some(Color::LightCyan),
            Some(AnColor::Ansi(AnsiColor::BrightBlue)) => Some(Color::LightBlue),
            Some(AnColor::Ansi(AnsiColor::White)) => Some(Color::White),
            _ => None,
        };
        let effects = an.get_effects();
        let style = match fg {
            Some(color) if effects.contains(Effects::BOLD) => color.bold(),
            Some(color) if effects.contains(Effects::ITALIC) => color.italic(),
            Some(color) if effects.contains(Effects::DIMMED) => color.dimmed(),
            Some(color) => color.normal(),
            #[expect(
                clippy::default_trait_access,
                reason = "reedline does not re-export nu_ansi_term::Style"
            )]
            None => Default::default(),
        };
        out.push((style, text.to_owned()));
    }
}
