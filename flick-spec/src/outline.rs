//! What a block says of its states and its rules, by their names. The code of
//! a machine is one function of the state and the input, so it does not show
//! which rule of the block an answer is of.
//!
//! The marked value of the single rules holds a list of `places` and one of
//! `rules`, each a constructor over a record. A constructor stands in the
//! source where the block has what it names.

use std::iter::successors;

use flick_ir::{Lit, Span};
use serde::{Deserialize, Serialize};

use crate::machine::{Channel, missing};
use crate::term::{Place, Term, Unsupported};

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Outline {
    /// The name of the block. A machine written by hand has none.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    /// Each before those inside it.
    pub states: Vec<State>,
    pub rules: Vec<Rule>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct State {
    /// With those around it, `Open.Dirty`.
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub parent: Option<String>,
    /// Entered with the state around it, or when the machine starts.
    #[serde(default, skip_serializing_if = "is_false")]
    pub initial: bool,
    /// The block says that the machine ends here. In a graph, a state that
    /// takes no input at all is one as well.
    #[serde(default, skip_serializing_if = "is_false")]
    pub terminal: bool,
    /// What entering it asks for.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub entry: Vec<Ask>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub exit: Vec<Ask>,
    /// Where its name is declared.
    #[serde(skip)]
    pub at: Place,
}

/// A command or an internal event, by its name.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Ask {
    Emit(String),
    Raise(String),
}

/// A rule as the block has it. One of a state that holds others is for them
/// as well.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct Rule {
    /// The state and the input, `Open+Close`: the same as long as both have
    /// their names.
    pub id: String,
    pub state: String,
    pub channel: Channel,
    pub input: String,
    /// Whether it has a condition.
    #[serde(default, skip_serializing_if = "is_false")]
    pub when: bool,
    pub target: Target,
    /// What it asks for itself, without the work of the states that it leaves
    /// and enters.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub asks: Vec<Ask>,
    #[serde(skip)]
    pub at: Place,
    /// Where its condition is.
    #[serde(skip)]
    pub when_at: Place,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Target {
    Stay,
    Enter(String),
    /// The state is left and entered also when it is active.
    Reenter(String),
    Reject,
}

#[allow(clippy::trivially_copy_pass_by_ref)]
pub const fn is_false(value: &bool) -> bool {
    !*value
}

impl Outline {
    /// `parts` is the record of the marked value, and `channel` tells how an
    /// input of this name comes.
    pub(crate) fn new(
        parts: &Term,
        channel: impl Fn(&str) -> Channel,
        at: Span,
    ) -> Result<Outline, Unsupported> {
        let read = || {
            let states = all(&parts.clone().field("places"), State::new)?;
            let rules = all(&parts.clone().field("rules"), |rule| {
                Rule::new(rule, &channel)
            })?;
            Some(Outline {
                name: Some(string(parts, "name")?),
                states,
                rules,
            })
        };
        read().ok_or_else(|| missing("states and rules of another shape", Some(at)))
    }

    /// The rules that may take an input in this phase, the innermost first.
    pub fn asked(&self, phase: &str, input: &str) -> impl Iterator<Item = &Rule> {
        let around = successors(Some(phase), |at| {
            at.rsplit_once('.').map(|(around, _)| around)
        });
        around.filter_map(move |state| {
            let mut rules = self.rules.iter();
            rules.find(|rule| rule.state == state && rule.input == input)
        })
    }

    /// Whether other states stand inside this one.
    pub(crate) fn has_others(&self, name: &str) -> bool {
        (self.states.iter()).any(|state| state.parent.as_deref() == Some(name))
    }
}

impl State {
    /// One of a machine that no block says more of.
    pub(crate) fn flat(name: &str) -> State {
        State {
            name: name.to_owned(),
            parent: None,
            initial: false,
            terminal: false,
            entry: Vec::new(),
            exit: Vec::new(),
            at: Place::default(),
        }
    }

    fn new(place: &Term) -> Option<State> {
        let at = place_of(place);
        let parts = place.clone().part_of_one();
        let name = string(&parts, "name")?;
        Some(State {
            parent: name.rsplit_once('.').map(|(around, _)| around.to_owned()),
            initial: truth(&parts, "initial")?,
            terminal: truth(&parts, "terminal")?,
            entry: all(&parts.clone().field("entry"), ask)?,
            exit: all(&parts.field("exit"), ask)?,
            name,
            at,
        })
    }
}

impl Rule {
    fn new(rule: &Term, channel: impl Fn(&str) -> Channel) -> Option<Rule> {
        let at = place_of(rule);
        let parts = rule.clone().part_of_one();
        let (state, input) = (string(&parts, "state")?, string(&parts, "input")?);
        let condition = parts.clone().field("condition");
        let when = made(&condition)?.0 == "When";
        Some(Rule {
            id: format!("{state}+{input}"),
            channel: channel(&input),
            state,
            input,
            when,
            target: target(&parts.clone().field("target"))?,
            asks: all(&parts.field("asks"), ask)?,
            at,
            when_at: Place(place_of(&condition).0.filter(|_| when)),
        })
    }
}

fn target(term: &Term) -> Option<Target> {
    Some(match made(term)? {
        ("Stays", _) => Target::Stay,
        ("Enters", [name]) => Target::Enter(text(name)?),
        ("Reenters", [name]) => Target::Reenter(text(name)?),
        ("Rejects", _) => Target::Reject,
        _ => return None,
    })
}

fn ask(term: &Term) -> Option<Ask> {
    Some(match made(term)? {
        ("Emits", [name]) => Ask::Emit(text(name)?),
        ("Raises", [name]) => Ask::Raise(text(name)?),
        _ => return None,
    })
}

fn all<T>(list: &Term, one: impl Fn(&Term) -> Option<T>) -> Option<Vec<T>> {
    match list {
        Term::List(items) => items.iter().map(one).collect(),
        _ => None,
    }
}

fn made(term: &Term) -> Option<(&str, &[Term])> {
    match term {
        Term::Con(con, fields) => Some((&con.name, fields)),
        _ => None,
    }
}

fn place_of(term: &Term) -> Place {
    match term {
        Term::Con(con, _) => con.at,
        _ => Place::default(),
    }
}

fn text(term: &Term) -> Option<String> {
    match term {
        Term::Lit(Lit::String(text)) => Some(text.clone()),
        _ => None,
    }
}

fn string(parts: &Term, label: &str) -> Option<String> {
    text(&parts.clone().field(label))
}

fn truth(parts: &Term, label: &str) -> Option<bool> {
    match parts.clone().field(label) {
        Term::Lit(Lit::Bool(value)) => Some(value),
        _ => None,
    }
}
