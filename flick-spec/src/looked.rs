//! Which states a machine asks about an input, from the inside out, and what
//! the rule of each made of it.
//!
//! The marked value of the single rules holds a list of `levels`: for the
//! states of one `depth`, what their rules make of an event (`ask`), a
//! completion (`report`) and an internal event (`tell`).

use std::iter::successors;

use flick_ir::{Lit, Span};
use serde::{Deserialize, Serialize};

use crate::machine::{Channel, declared};
use crate::outline::Outline;
use crate::read::Reader;
use crate::term::Term;

/// What one state made of an input.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Answer {
    /// It has no rule for the input.
    NoRule,
    /// Its rule is for other values than the input holds.
    OtherValue,
    ConditionFailed,
    Taken,
    /// Its rule refuses the input.
    Refused,
    /// A state inside it had answered.
    NotAsked,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct Looked {
    pub state: String,
    /// The rule of the state for the input, as the graph names it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rule: Option<String>,
    pub answer: Answer,
}

/// The rules of the states of each depth, for the reader that read them.
pub struct Levels {
    at: Span,
    /// The depth, and what `ask`, `report` and `tell` are.
    levels: Vec<(usize, [Term; 3])>,
}

impl Levels {
    /// Reads them from the value `name` of `module`.
    pub fn new(reader: &mut Reader<'_>, (module, name): (&str, &str)) -> Option<Levels> {
        let (_, at) = declared(reader, module, name)?;
        reader.refresh();
        let parts = reader.global(module, name, at);
        let Term::List(levels) = parts.part_of_one().part_of_one().field("levels") else {
            return None;
        };
        let level = |level: Term| {
            let Term::Lit(Lit::Int(depth)) = level.clone().field("depth") else {
                return None;
            };
            let rules = ["ask", "report", "tell"].map(|label| level.clone().field(label));
            Some((usize::try_from(depth).ok()?, rules))
        };
        let levels: Option<Vec<_>> = levels.into_iter().map(level).collect();
        Some(Levels {
            at,
            levels: levels?,
        })
    }

    /// The states that are active in `phase`, the innermost first. None when
    /// some code of their rules says no answer.
    pub fn looked(
        &self,
        reader: &mut Reader<'_>,
        outline: &Outline,
        (channel, phase): (Channel, &str),
        (state, input): (&Term, &Term),
    ) -> Option<Vec<Looked>> {
        let Term::Con(con, _) = input else {
            return None;
        };
        let around = successors(Some(phase), |at| {
            at.rsplit_once('.').map(|(around, _)| around)
        });
        let mut over = false;
        let mut looked = Vec::new();
        for name in around {
            let mut rules = outline.rules.iter();
            let rule = rules.find(|rule| rule.state == name && rule.input == con.name);
            let answer = if over {
                Answer::NotAsked
            } else {
                let given = (channel, name.split('.').count());
                self.answer(reader, given, (state, input), rule.is_some())?
            };
            over |= matches!(answer, Answer::Taken | Answer::Refused);
            looked.push(Looked {
                state: name.to_owned(),
                rule: rule.map(|rule| rule.id.clone()),
                answer,
            });
        }
        Some(looked)
    }

    fn answer(
        &self,
        reader: &mut Reader<'_>,
        (channel, depth): (Channel, usize),
        (state, input): (&Term, &Term),
        has_rule: bool,
    ) -> Option<Answer> {
        let Some((_, rules)) = self.levels.iter().find(|(of, _)| *of == depth) else {
            return Some(Answer::NoRule);
        };
        let rule = match channel {
            Channel::Event => &rules[0],
            Channel::Completion => &rules[1],
            Channel::Internal => &rules[2],
        };
        let answer = reader.value(rule, vec![state.clone(), input.clone()], self.at);
        let Term::Con(moved, held) = answer else {
            return None;
        };
        let Some(Term::Con(decision, why)) = held.first() else {
            return None;
        };
        let failed = matches!(why.first(), Some(Term::Con(why, _)) if why.name == "GuardFailed");
        Some(match (&*moved.name, &*decision.name) {
            ("Moved", "Accepted") => Answer::Taken,
            ("Moved", _) if has_rule => Answer::Refused,
            ("Passed", _) if failed => Answer::ConditionFailed,
            ("Passed", _) if has_rule => Answer::OtherValue,
            _ => Answer::NoRule,
        })
    }
}
