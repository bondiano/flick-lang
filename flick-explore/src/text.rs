//! A run as a person reads it.

use std::fmt;

use flick_spec::{Path, Term};

use crate::inside::Inner;
use crate::scenario::{Answer, Occurrence};

impl fmt::Display for Occurrence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.input)?;
        if let Some(command) = &self.command {
            write!(f, " of {command}")?;
        }
        let (before, after) = (Shown(&self.before), Shown(&self.after));
        match &self.answer {
            Answer::Accepted(commands) => {
                write!(f, ": {before} -> {after}")?;
                match &commands[..] {
                    [] => Ok(()),
                    commands => write!(f, ", emits {}", Term::List(commands.to_vec())),
                }
            }
            Answer::Rejected(why) => write!(f, ": refused as {why} in {before}"),
            Answer::Stale => write!(f, ": refused as a late one in {before}"),
        }
    }
}

impl fmt::Display for Inner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.input, Shown(&self.after.shown))?;
        for (word, terms) in [("emits", &self.commands), ("waiting", &self.waiting)] {
            if !terms.is_empty() {
                write!(f, ", {word} {}", Term::List(terms.clone()))?;
            }
        }
        Ok(())
    }
}

/// What a machine shows of a state: the phase, then the rest.
pub struct Shown<'a>(pub &'a Term);

impl fmt::Display for Shown<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Term::Record(fields) = self.0 else {
            return write!(f, "{}", self.0);
        };
        let phase = |(label, _): &&(String, Term)| label == "phase";
        let Some((_, name)) = fields.iter().find(phase) else {
            return write!(f, "{}", self.0);
        };
        let rest: Vec<_> = fields.iter().filter(|f| !phase(f)).cloned().collect();
        if rest.is_empty() {
            write!(f, "{}", Path(name))
        } else {
            write!(f, "{} {}", Path(name), Term::Record(rest))
        }
    }
}
