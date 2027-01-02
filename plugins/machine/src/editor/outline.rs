//! What a block says of itself, also one that is not finished: its clauses,
//! those in the braces of a state, the names they declare and the rules.

use std::iter::successors;

use flick_plugin::{Block, Completion, Span, TokenKind};

use crate::part::Part;
use crate::read::{clause, clauses, is_ask};

/// The clauses that name something, and what they name.
const NAMING: [&str; 7] = [
    "state",
    "terminal",
    "event",
    "internal",
    "command",
    "completion",
    "reason",
];

pub struct Clause<'b> {
    pub word: &'static str,
    pub part: Part<'b>,
    /// The state whose braces it is in, by its place in [`Outline::homes`].
    pub home: Option<usize>,
}

/// A state with braces for clauses.
pub struct Home<'b> {
    pub name: &'b str,
    /// From one brace to the other.
    pub braces: Span,
}

/// A constructor that a clause declares.
pub struct Named<'b> {
    pub clause: &'static str,
    pub name: &'b str,
    /// As it is declared, `Publishing Int`.
    pub written: String,
    /// The command a completion is of.
    pub of: Option<&'b str>,
    /// The state that a state is in, by its place in [`Outline::homes`].
    pub home: Option<usize>,
    pub at: Span,
}

/// The names a rule joins.
pub struct Edge<'b> {
    pub from: &'b str,
    pub input: &'b str,
    /// None where the rule refuses.
    pub to: Option<&'b str>,
}

pub struct Outline<'b> {
    /// In the order of the text.
    pub clauses: Vec<Clause<'b>>,
    pub homes: Vec<Home<'b>>,
    pub names: Vec<Named<'b>>,
}

impl<'b> Outline<'b> {
    pub fn new(block: &'b Block) -> Self {
        let mut outline = Self {
            clauses: Vec::new(),
            homes: Vec::new(),
            names: Vec::new(),
        };
        outline.add(clauses(block).1, None);
        outline
    }

    fn add(&mut self, clauses: Vec<(&'static str, Part<'b>)>, home: Option<usize>) {
        for (word, part) in clauses {
            self.clauses.push(Clause { word, part, home });
            if NAMING.contains(&word) {
                self.names_of(word, part, home);
            }
        }
    }

    fn names_of(&mut self, clause: &'static str, part: Part<'b>, home: Option<usize>) {
        let (of, cases) = match clause {
            "completion" => (first_con(part), part.split_at("=").1.after("=")),
            _ => (None, Some(part)),
        };
        let mut rest = cases.map(|part| part.after("|").unwrap_or(part));
        while let Some(part) = rest.filter(|part| !part.tokens.is_empty()) {
            let (case, from) = part.split_at("|");
            let (head, body) = match clause {
                "state" => braces(case),
                _ => (case, None),
            };
            if let Some(first) = head.tokens.first().filter(|t| t.kind == TokenKind::Con) {
                let end = head.tokens.last().map_or(first.span.end, |t| t.span.end);
                let start = first.span.start;
                let name = part.text(*first);
                self.names.push(Named {
                    clause,
                    name,
                    written: one_line(part.block.text_of(Span { start, end })),
                    of,
                    home,
                    at: first.span,
                });
                if let Some((braces, inner)) = body {
                    self.homes.push(Home { name, braces });
                    self.add(inner.clauses(self::clause).1, Some(self.homes.len() - 1));
                }
            }
            rest = from.after("|");
        }
    }

    /// The innermost state whose braces `offset` is in.
    pub fn home(&self, offset: u32) -> Option<usize> {
        let holds = |home: &Home<'_>| home.braces.start < offset && offset < home.braces.end;
        self.homes.iter().rposition(holds)
    }

    /// The names of some clauses, for an editor to insert.
    pub fn of(&self, clauses: &[&str]) -> Vec<Completion> {
        self.names_where(|named| clauses.contains(&named.clause))
    }

    /// The states that stand in the braces of `home`, and with `deep` those in
    /// theirs too.
    pub fn states_in(&self, home: Option<usize>, deep: bool) -> Vec<Completion> {
        self.names_where(|named| {
            let mut around = named.home;
            while deep && around != home && around.is_some() {
                around = around.and_then(|home| self.around(home));
            }
            named.clause == "state" && around == home
        })
    }

    /// The state that `home` is in.
    pub fn around(&self, home: usize) -> Option<usize> {
        let of = self.homes[home].name;
        let named = self
            .names
            .iter()
            .find(|n| n.clause == "state" && n.name == of);
        named?.home
    }

    fn names_where(&self, is: impl Fn(&Named<'_>) -> bool) -> Vec<Completion> {
        (self.names.iter())
            .filter(|named| is(named))
            .map(|named| Completion {
                label: named.name.to_owned(),
                detail: Some(format!("{} {}", named.clause, named.written)),
                ..Completion::default()
            })
            .collect()
    }

    pub fn edges(&self) -> impl Iterator<Item = Edge<'b>> {
        let rules = self.clauses.iter().filter(|clause| clause.word == "on");
        rules.filter_map(|&Clause { part, home, .. }| {
            let (condition, outcome) = part.split_at("->");
            let (source, input) = condition.split_at("+");
            let (from, input) = match (input.after("+"), home) {
                (Some(input), _) => (first_con(source)?, input),
                (None, Some(home)) => (self.homes[home].name, condition),
                (None, None) => return None,
            };
            let outcome = outcome.after("->")?;
            let to = match outcome.tokens.first().map(|t| outcome.text(*t))? {
                "stay" => Some(from),
                "reject" => None,
                "reenter" => Some(first_con(outcome.after("reenter")?)?),
                _ => Some(first_con(outcome)?),
            };
            Some(Edge {
                from,
                input: first_con(input)?,
                to,
            })
        })
    }
}

/// A state and what stands in its last braces, when that is clauses or
/// nothing yet. A record starts with a label and its `:`.
fn braces(state: Part<'_>) -> (Part<'_>, Option<(Span, Part<'_>)>) {
    let mut rest = state;
    while !rest.tokens.is_empty() {
        let (group, more) = rest.atom();
        if let (Some(inner), Some(span)) = (group.braced(), group.span())
            && more.tokens.is_empty()
            && inner.tokens.get(1).is_none_or(|t| state.text(*t) != ":")
        {
            let head = &state.tokens[..state.tokens.len() - group.tokens.len()];
            return (state.with(head), Some((span, inner)));
        }
        rest = more;
    }
    (state, None)
}

fn first_con(part: Part<'_>) -> Option<&str> {
    let first = part.tokens.first()?;
    (first.kind == TokenKind::Con).then(|| part.text(*first))
}

pub fn one_line(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Each `emit` and `raise` of a part, with what comes after it.
pub fn asks(part: Part<'_>) -> impl Iterator<Item = Part<'_>> {
    successors(next_ask(part), |ask| next_ask(ask.with(&ask.tokens[1..])))
}

fn next_ask(part: Part<'_>) -> Option<Part<'_>> {
    let (_, from) = part.split(|i, _| is_ask(part, i, true));
    Some(from).filter(|from| !from.tokens.is_empty())
}
