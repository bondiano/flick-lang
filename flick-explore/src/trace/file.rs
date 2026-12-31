//! The file of a recorded run: its first line, the lines after it, and how it
//! is read.

use serde::Deserialize;

use super::Verdict;
use crate::record::Tool;

pub const FORMAT: &str = "flick-machine-trace";
pub const VERSION: u32 = 1;

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Start {
    /// Always [`FORMAT`].
    pub format: String,
    /// Always [`VERSION`]: a reader of another one refuses the file.
    pub version: u32,
    /// The machine that the program was written against.
    pub machine: Model,
    /// The code that wrote the file.
    pub adapter: Tool,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Model {
    /// The module with the block.
    pub name: String,
    /// What `flick inspect --emit machine` gave as its digest.
    pub digest: String,
}

/// A value, or why the adapter left it out.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(tag = "_tag", content = "_0", deny_unknown_fields)]
pub enum Said {
    Shown(String),
    Redacted(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(tag = "_tag", content = "_0", deny_unknown_fields)]
pub enum Line {
    /// An input that the program decided on, by a number that grows by one. One
    /// that stores its state writes the line when it is stored.
    Turn {
        turn: usize,
        input: Input,
        decided: Decided,
    },
    /// The program began to run a command of an earlier turn.
    Sent {
        turn: usize,
        /// Its place in what the turn asked for, from 1.
        command: usize,
        /// The name of this try, which no other has.
        attempt: String,
    },
    /// An outcome came for an attempt that has one, and went no further.
    Late { attempt: String, outcome: Said },
    /// The program decided this on what turn `after` left, or on the start
    /// when it is 0, and did not keep it. So it is as if the input had not come.
    Undone {
        after: usize,
        input: Input,
        decided: Decided,
        why: String,
    },
    /// Something happened here that the file does not say, for this reason.
    Gap(String),
    /// The program stopped recording after so many turns and lines, without
    /// the first line and this one. Without it, the file was cut off.
    End { turns: usize, lines: usize },
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(tag = "_tag", content = "_0", deny_unknown_fields)]
pub enum Input {
    Event(Said),
    Outcome { attempt: String, was: Said },
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(tag = "_tag", content = "_0", deny_unknown_fields)]
pub enum Decided {
    Took { view: Said, commands: Vec<Said> },
    Refused(Said),
}

/// A file, with the number of each line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Trace {
    pub start: Start,
    pub lines: Vec<(usize, Line)>,
}

/// Why a file without a last line does not say all.
pub(super) const NO_END: &str = "the file has no end, so the run may have gone on";

/// Nor one without so many of the values.
pub(super) fn left_out(values: usize) -> String {
    format!("the adapter left out {values} of the values")
}

impl Line {
    /// What is not in the file right before this line, after so many turns and
    /// lines.
    pub(super) fn missing(&self, turns: usize, before: usize) -> Option<String> {
        match self {
            Line::Turn { turn, .. } if *turn != turns + 1 => {
                Some(format!("turn {turn} comes after turn {turns}"))
            }
            Line::Gap(why) => Some(why.clone()),
            Line::End { lines, .. } if *lines != before => Some(format!(
                "the program wrote {lines} lines before it, and the file has {before}"
            )),
            _ => None,
        }
    }

    /// How many of its values the adapter left out.
    fn redacted(&self) -> usize {
        let (first, others) = match self {
            Line::Turn { input, decided, .. } | Line::Undone { input, decided, .. } => {
                let (Input::Event(input) | Input::Outcome { was: input, .. }) = input;
                match decided {
                    Decided::Took { view, commands } => ([Some(input), Some(view)], &commands[..]),
                    Decided::Refused(why) => ([Some(input), Some(why)], &[][..]),
                }
            }
            Line::Late { outcome, .. } => ([Some(outcome), None], &[][..]),
            _ => return 0,
        };
        let all = first.into_iter().flatten().chain(others);
        all.filter(|said| matches!(said, Said::Redacted(_))).count()
    }
}

impl Trace {
    /// The turns of one run have numbers that grow, and nothing is after its end.
    pub(super) fn in_order(&self) -> Result<(), Verdict> {
        let mut last = 0;
        let mut ended = false;
        for (before, (line, of)) in self.lines.iter().enumerate() {
            let broken = |why: String| Err(Verdict::Broken { line: *line, why });
            if ended {
                return broken("there is more after the end".into());
            }
            match of {
                Line::Turn { turn, .. } if *turn <= last => {
                    return broken(format!("turn {turn} comes after turn {last}"));
                }
                Line::Turn { turn, .. } => last = *turn,
                Line::End { lines: all, .. } if *all < before => {
                    return broken(format!("the file ends after {all} lines, but has {before}"));
                }
                // the last turns may be among the lines that are not there
                Line::End { turns, lines }
                    if *turns < last || *turns > last && *lines == before =>
                {
                    return broken(format!("the file ends after {turns} turns, but has {last}"));
                }
                Line::End { .. } => ended = true,
                _ => {}
            }
        }
        Ok(())
    }

    /// Whether the file has all of one run, whatever the machine does.
    pub fn whole(&self) -> Result<(), Verdict> {
        self.in_order()?;
        let mut last = 0;
        for (before, (line, of)) in self.lines.iter().enumerate() {
            if let Some(why) = of.missing(last, before) {
                return Err(Verdict::Incomplete { line: *line, why });
            }
            last += usize::from(matches!(of, Line::Turn { .. }));
        }
        let last = self.lines.last();
        let why = match self.lines.iter().map(|(_, line)| line.redacted()).sum() {
            _ if !matches!(last, Some((_, Line::End { .. }))) => NO_END.into(),
            0 => return Ok(()),
            values => left_out(values),
        };
        let line = last.map_or(1, |(line, _)| *line);
        Err(Verdict::Incomplete { line, why })
    }

    /// Reads a file. An error says why it is no trace of this version. A last
    /// line that was cut off is as one that was never written.
    pub fn read(text: &str) -> Result<Trace, String> {
        let mut lines = text
            .split_inclusive('\n')
            .zip(1..)
            .filter(|(line, _)| !line.trim().is_empty());
        let (first, _) = lines.next().ok_or("the file is empty")?;
        let given: serde_json::Value =
            serde_json::from_str(first).map_err(|_| format!("no `{FORMAT}` file"))?;
        if given.get("format").and_then(|it| it.as_str()) != Some(FORMAT) {
            return Err(format!("no `{FORMAT}` file"));
        }
        let version = given.get("version").cloned().unwrap_or_default();
        if version.as_u64() != Some(VERSION.into()) {
            return Err(format!(
                "version {version}; this tool reads version {VERSION}"
            ));
        }
        let start = serde_json::from_str(first).map_err(|e| format!("line 1: {e}"))?;
        let mut read = Vec::new();
        for (line, number) in lines {
            match serde_json::from_str(line) {
                Ok(line) => read.push((number, line)),
                Err(e) if e.is_eof() && !line.ends_with('\n') => {}
                Err(e) => return Err(format!("line {number}: {e}")),
            }
        }
        Ok(Trace { start, lines: read })
    }
}
