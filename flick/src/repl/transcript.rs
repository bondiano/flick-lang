//! The REPL transcript format shared by `:stash`, `:load` and
//! `flick repl --replay` (`#1022`, `#1533`).
//!
//! A transcript starts with a header line. Version 1 has `-- phrase N`,
//! `-- command:` and `-- failed:` sections. Version 2, which `:stash` writes,
//! adds `-- file: <path>` (a file of the temporary project), `-- edit: <path>`
//! (replace a file between steps) and `-- expect` lines checked after the
//! phrase or command they follow. Before the first step, `-- store: <dir>`,
//! `-- code: <group>:<member>` and `-- capabilities: <preset>` pin the code
//! and sandbox the session runs on (`#1538`); older readers skip them as
//! comments.

use std::mem;
use std::path::{Component, Path, PathBuf};

use flick_core::ir::identity::parse_code;

pub(crate) const STASH_HEADER: &str = "-- flick-repl-stash v2";
const STASH_HEADER_V1: &str = "-- flick-repl-stash v1";

/// A parsed transcript: the files of its temporary project, then its steps.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Transcript {
    pub files: Vec<ProjectFile>,
    pub steps: Vec<Step>,
    pub pins: Pins,
}

/// The pinned code and sandbox a transcript's session runs on.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct Pins {
    /// The `-- store:` directory as written, relative to the transcript.
    pub store: Option<PathBuf>,
    /// Each `-- code:` reference with its line.
    pub codes: Vec<(usize, String)>,
    /// The `-- capabilities:` preset: `all`, `pure` or `untrusted`.
    pub capabilities: Option<String>,
}

/// The sandbox presets of `--capabilities`.
pub(crate) const CAPABILITY_PRESETS: [&str; 3] = ["all", "pure", "untrusted"];

/// One `-- file:` or `-- edit:` section; `line` is its 1-based header line.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct ProjectFile {
    pub line: usize,
    pub path: PathBuf,
    pub content: String,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Step {
    Input(Input),
    Edit(ProjectFile),
}

/// A phrase or command with the expectations that follow it.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Input {
    pub line: usize,
    pub text: String,
    pub expects: Vec<Expect>,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Expect {
    pub line: usize,
    pub kind: ExpectKind,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum ExpectKind {
    Value(String),
    Type(String),
    /// A full code spelling such as `FLICK-T003` or `std/L001`.
    Diagnostic(String),
    Failure,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct ParseError {
    pub line: usize,
    pub message: String,
}

impl ParseError {
    pub(crate) fn describe(&self, path: &Path) -> String {
        format!("{}:{}: {}", path.display(), self.line, self.message)
    }
}

impl Transcript {
    /// Whether replaying it writes project files, which only `--replay` does.
    pub(crate) fn writes_files(&self) -> bool {
        !self.files.is_empty() || self.steps.iter().any(|s| matches!(s, Step::Edit(_)))
    }

    /// The phrases and commands in order.
    pub(crate) fn inputs(&self) -> impl Iterator<Item = &str> {
        self.steps.iter().filter_map(|step| match step {
            Step::Input(input) => Some(input.text.as_str()),
            Step::Edit(_) => None,
        })
    }
}

#[derive(Clone, Copy)]
enum Section {
    None,
    Phrase(usize),
    Command(usize),
    Failed,
    File { line: usize, edit: bool },
}

/// Parses a transcript, or returns `None` when `text` does not start with a
/// transcript header. Failed entries and meta-commands that do not replay
/// (`:stash`, `:save`, `:load`, `:edit`, `:image`, `:help`, `:quit`) are dropped.
pub(crate) fn parse_transcript(text: &str) -> Option<Result<Transcript, ParseError>> {
    let mut lines = text.lines().enumerate().map(|(i, line)| (i + 1, line));
    let (_, header) = lines.by_ref().find(|(_, line)| !line.trim().is_empty())?;
    let header = header.trim();
    if header != STASH_HEADER && header != STASH_HEADER_V1 {
        return None;
    }
    let mut parser = Parser {
        v2: header == STASH_HEADER,
        header,
        out: Transcript::default(),
        section: Section::None,
        path: PathBuf::new(),
        body: String::new(),
        verbatim: 0,
        in_triple_string: false,
        expect_target: None,
    };
    let parsed = lines.try_for_each(|(number, line)| parser.line(number, line));
    Some(parsed.map(|()| {
        parser.flush();
        parser.out
    }))
}

struct Parser<'a> {
    v2: bool,
    header: &'a str,
    out: Transcript,
    section: Section,
    path: PathBuf,
    body: String,
    /// Lines of a `(lines: N)` section still to take as text.
    verbatim: usize,
    /// Tracks `""" ... """` strings in uncounted phrase sections so legacy `v1`
    /// transcripts never split on stash markers inside multiline string literals.
    in_triple_string: bool,
    /// The step that `-- expect` lines attach to.
    expect_target: Option<usize>,
}

/// Reads `-- phrase N`, `-- command:` or `-- failed:`, with the
/// `(lines: N)` count `:stash` adds when the entry's own lines could read as
/// sections: those lines are then taken as text.
fn section_header(number: usize, trimmed: &str) -> Option<(Section, Option<usize>)> {
    let (section, rest) = if let Some(rest) = trimmed.strip_prefix("-- phrase ") {
        // The phrase number is only a label.
        let rest = rest.trim_start();
        let after_number = rest.find(char::is_whitespace).map_or("", |i| &rest[i..]);
        (Section::Phrase(number), after_number)
    } else if let Some(rest) = trimmed.strip_prefix("-- command:") {
        (Section::Command(number), rest)
    } else {
        (Section::Failed, trimmed.strip_prefix("-- failed:")?)
    };
    let rest = rest.trim();
    if rest.is_empty() {
        return Some((section, None));
    }
    let count = rest.strip_prefix("(lines:")?.strip_suffix(')')?.trim();
    Some((section, Some(count.parse().ok()?)))
}

/// Whether `line` would read as a header or directive rather than as text.
pub(crate) fn is_directive(line: &str) -> bool {
    let trimmed = line.trim();
    trimmed == STASH_HEADER
        || trimmed == STASH_HEADER_V1
        || section_header(0, trimmed).is_some()
        || trimmed.starts_with("-- file:")
        || trimmed.starts_with("-- edit:")
        || trimmed.starts_with("-- store:")
        || trimmed.starts_with("-- code:")
        || trimmed.starts_with("-- capabilities:")
        || trimmed == "-- expect"
        || trimmed.starts_with("-- expect ")
}

/// Updates triple-quoted string state across one Flick source line so legacy
/// `v1` transcripts without `(lines: N)` never split inside `""" ... """`.
fn scan_triple_quote_state(line: &str, in_triple: &mut bool) {
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if *in_triple {
            if bytes[i] == b'\\' {
                i += 2;
                continue;
            }
            if i + 2 < bytes.len()
                && bytes[i] == b'"'
                && bytes[i + 1] == b'"'
                && bytes[i + 2] == b'"'
            {
                *in_triple = false;
                i += 3;
                continue;
            }
            i += 1;
        } else {
            if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
                break;
            }
            if i + 2 < bytes.len()
                && bytes[i] == b'"'
                && bytes[i + 1] == b'"'
                && bytes[i + 2] == b'"'
            {
                *in_triple = true;
                i += 3;
                continue;
            }
            if bytes[i] == b'"' {
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' {
                        i += 2;
                    } else if bytes[i] == b'"' {
                        i += 1;
                        break;
                    } else {
                        i += 1;
                    }
                }
                continue;
            }
            if bytes[i] == b'\'' {
                if i + 3 < bytes.len() && bytes[i + 1] == b'\\' && bytes[i + 3] == b'\'' {
                    i += 4;
                    continue;
                }
                if i + 2 < bytes.len() && bytes[i + 1] != b'\'' && bytes[i + 2] == b'\'' {
                    i += 3;
                    continue;
                }
            }
            i += 1;
        }
    }
}

impl Parser<'_> {
    fn line(&mut self, number: usize, line: &str) -> Result<(), ParseError> {
        if self.verbatim > 0 {
            self.verbatim -= 1;
            self.body.push_str(line);
            self.body.push('\n');
            if self.verbatim == 0 {
                self.flush();
            }
            return Ok(());
        }
        let trimmed = line.trim();
        if !self.in_triple_string {
            if trimmed == self.header {
                return Ok(());
            }
            if let Some((section, count)) = section_header(number, trimmed) {
                self.start(section);
                match count {
                    Some(0) => self.flush(),
                    Some(count) => self.verbatim = count,
                    None => {}
                }
                return Ok(());
            }
            if self.v2 {
                for key in ["store", "code", "capabilities"] {
                    if let Some(rest) = trimmed.strip_prefix(&format!("-- {key}:")) {
                        return self.pin(number, key, rest.trim());
                    }
                }
                if let Some(rest) = trimmed.strip_prefix("-- file:") {
                    return self.start_file(number, rest, false);
                }
                if let Some(rest) = trimmed.strip_prefix("-- edit:") {
                    return self.start_file(number, rest, true);
                }
                if trimmed == "-- expect" || trimmed.starts_with("-- expect ") {
                    self.flush();
                    let kind = parse_expect(number, &trimmed["-- expect".len()..])?;
                    let Some(Step::Input(input)) =
                        self.expect_target.map(|i| &mut self.out.steps[i])
                    else {
                        return Err(error(number, "`-- expect` must follow a phrase or command"));
                    };
                    input.expects.push(Expect { line: number, kind });
                    return Ok(());
                }
            }
        }
        match self.section {
            Section::Failed => {}
            Section::None => {
                if self.v2 && !trimmed.is_empty() && !trimmed.starts_with("--") {
                    return Err(error(
                        number,
                        "text outside a section; start it with `-- phrase N` or `-- command:`",
                    ));
                }
            }
            Section::Phrase(_) | Section::Command(_) | Section::File { .. } => {
                if !self.body.is_empty() {
                    self.body.push('\n');
                }
                if !self.body.is_empty() || !trimmed.is_empty() {
                    self.body.push_str(line);
                }
                if matches!(self.section, Section::Phrase(_)) {
                    scan_triple_quote_state(line, &mut self.in_triple_string);
                }
            }
        }
        Ok(())
    }

    fn start(&mut self, section: Section) {
        self.flush();
        self.expect_target = None;
        self.section = section;
    }

    fn pin(&mut self, line: usize, key: &str, value: &str) -> Result<(), ParseError> {
        self.start(Section::None);
        if !self.out.steps.is_empty() {
            return Err(error(
                line,
                format!("`-- {key}:` after the first step; it applies to the whole session"),
            ));
        }
        if value.is_empty() {
            return Err(error(line, format!("`-- {key}:` needs a value")));
        }
        let pins = &mut self.out.pins;
        let twice = match key {
            "store" => pins.store.replace(PathBuf::from(value)).is_some(),
            "capabilities" if !CAPABILITY_PRESETS.contains(&value) => {
                return Err(error(
                    line,
                    format!("unknown capabilities `{value}`; use `all`, `pure` or `untrusted`"),
                ));
            }
            "capabilities" => pins.capabilities.replace(value.to_owned()).is_some(),
            _ if parse_code(value).is_none() => {
                return Err(error(
                    line,
                    format!(
                        "`{value}` is no code reference: a group's 72 hexadecimal digits, `:` and a member"
                    ),
                ));
            }
            _ if pins.codes.iter().any(|(_, code)| code == value) => true,
            _ => {
                pins.codes.push((line, value.to_owned()));
                false
            }
        };
        if twice {
            return Err(error(line, format!("`-- {key}:` is given twice")));
        }
        Ok(())
    }

    fn start_file(&mut self, line: usize, raw: &str, edit: bool) -> Result<(), ParseError> {
        let path = Path::new(raw.trim());
        if raw.trim().is_empty() || !path.components().all(|c| matches!(c, Component::Normal(_))) {
            return Err(error(
                line,
                format!("`{}` is not a relative path inside the project", raw.trim()),
            ));
        }
        self.start(Section::File { line, edit });
        if !edit && !self.out.steps.is_empty() {
            return Err(error(
                line,
                "`-- file:` after the first step; use `-- edit:` to change a file",
            ));
        }
        if !edit && self.out.files.iter().any(|f| f.path == path) {
            return Err(error(line, format!("`{}` is given twice", path.display())));
        }
        self.path = path.to_path_buf();
        Ok(())
    }

    fn flush(&mut self) {
        let body = mem::take(&mut self.body);
        self.in_triple_string = false;
        match self.section {
            Section::None | Section::Failed => {}
            Section::Phrase(line) | Section::Command(line) => {
                let text = body.trim();
                if !text.is_empty() && !is_non_replayable_command(text) {
                    self.expect_target = Some(self.out.steps.len());
                    self.out.steps.push(Step::Input(Input {
                        line,
                        text: text.to_owned(),
                        expects: Vec::new(),
                    }));
                }
            }
            Section::File { line, edit } => {
                let trimmed = body.trim_end();
                let content = if trimmed.is_empty() {
                    String::new()
                } else {
                    format!("{trimmed}\n")
                };
                let path = mem::take(&mut self.path);
                let file = ProjectFile {
                    line,
                    path,
                    content,
                };
                if edit {
                    self.out.steps.push(Step::Edit(file));
                } else {
                    self.out.files.push(file);
                }
            }
        }
        self.section = Section::None;
    }
}

fn parse_expect(line: usize, rest: &str) -> Result<ExpectKind, ParseError> {
    let rest = rest.trim();
    if rest == "failure" {
        return Ok(ExpectKind::Failure);
    }
    let unknown = || {
        error(
            line,
            format!(
                "unknown expectation `-- expect {rest}`; use `value:`, `type:`, `diagnostic:` or `failure`"
            ),
        )
    };
    let (kind, expected) = rest.split_once(':').ok_or_else(unknown)?;
    let expected = expected.trim();
    if expected.is_empty() {
        return Err(error(
            line,
            format!("`-- expect {}:` needs a text to compare", kind.trim()),
        ));
    }
    match kind.trim() {
        "value" => Ok(ExpectKind::Value(expected.to_owned())),
        "type" => Ok(ExpectKind::Type(expected.to_owned())),
        "diagnostic" if expected.contains(['-', '/']) => {
            Ok(ExpectKind::Diagnostic(expected.to_owned()))
        }
        "diagnostic" => Ok(ExpectKind::Diagnostic(format!("FLICK-{expected}"))),
        _ => Err(unknown()),
    }
}

fn error(line: usize, message: impl Into<String>) -> ParseError {
    ParseError {
        line,
        message: message.into(),
    }
}

fn is_non_replayable_command(input: &str) -> bool {
    let cmd = input.split_whitespace().next().unwrap_or("");
    matches!(
        cmd,
        ":stash"
            | ":save"
            | ":load"
            | ":edit"
            | ":quit"
            | ":q"
            | ":help"
            | ":h"
            | ":image"
            | ":promote"
    )
}
