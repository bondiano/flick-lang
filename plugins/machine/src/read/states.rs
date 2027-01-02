//! The states a `state` clause declares, and those in the braces of a state.

use std::iter::successors;

use flick_plugin::{Block, Compiler, Span, TokenKind};

use super::{Ask, Machine, Names, Next, Rule, asks, clause, rule, spans, unsupported};
use crate::part::{Case, Part, Read, Target, refuse};

/// A state with rules, or one that holds others.
pub struct State {
    pub case: Case,
    /// The state it is in, by its place among all.
    pub parent: Option<usize>,
    /// What stands in its braces.
    pub body: Option<Body>,
}

pub struct Body {
    /// As those of the machine.
    pub clauses: Vec<(&'static str, Span)>,
    /// The state it is entered at.
    pub initial: Option<Target>,
    /// What entering it asks for.
    pub entry: Vec<Ask>,
    pub exit: Vec<Ask>,
}

type Clauses<'b> = Vec<(&'static str, Part<'b>)>;

/// The states of `state A { … } | B T`, each before those in its braces.
pub fn declared<'b>(
    part: Part<'b>,
    parent: Option<usize>,
    compiler: &mut dyn Compiler,
    out: &mut Vec<(State, Option<Clauses<'b>>)>,
) -> Read<()> {
    let mut rest = part.after("|").unwrap_or(part);
    loop {
        let (own, from) = rest.split_at("|");
        let (head, body) = braces(own);
        let cases = head.cases(compiler)?;
        let clauses = body.map(inside).transpose()?;
        let place = out.len();
        for case in cases {
            let body = None;
            out.push((State { case, parent, body }, clauses.clone()));
        }
        for (_, part) in clauses
            .iter()
            .flatten()
            .filter(|(word, _)| *word == "state")
        {
            declared(*part, Some(place), compiler, out)?;
        }
        match from.after("|") {
            Some(next) => rest = next,
            None => return Ok(()),
        }
    }
}

/// A state and the clauses in its braces. `Shipped { code : String }` has
/// none: a record starts with a label and its `:`.
fn braces(state: Part<'_>) -> (Part<'_>, Option<Part<'_>>) {
    let tokens = state.tokens;
    let mut rest = state;
    while !rest.tokens.is_empty() {
        let (group, more) = rest.atom();
        if let Some(inner) = group.braced().filter(|_| more.tokens.is_empty())
            && let [first, others @ ..] = inner.tokens
            && first.kind == TokenKind::Ident
            && others.first().is_none_or(|t| state.text(*t) != ":")
        {
            let head = state.with(&tokens[..tokens.len() - group.tokens.len()]);
            return (head, Some(inner));
        }
        rest = more;
    }
    (state, None)
}

fn inside(body: Part<'_>) -> Read<Clauses<'_>> {
    let (stray, clauses) = body.clauses(clause);
    if !stray.tokens.is_empty() {
        let expected =
            "expected a clause of the state: `initial`, `state`, `on`, `entry` or `exit`";
        return refuse(unsupported(stray).unwrap_or(expected), stray.here());
    }
    let mut given: Vec<&str> = Vec::new();
    for (word, part) in &clauses {
        match *word {
            "state" | "on" => {}
            "initial" | "entry" | "exit" if given.contains(word) => {
                return refuse(format!("the state already has `{word}`"), part.word);
            }
            "initial" | "entry" | "exit" => given.push(word),
            "terminal" => {
                let message = "a state inside another cannot be a last one: declare it with `terminal` of the machine";
                return refuse(message, part.word);
            }
            _ => {
                let message = format!("`{word}` is a clause of the machine, not of a state");
                return refuse(message, part.word);
            }
        }
    }
    Ok(clauses)
}

/// What the clauses in the braces of `state` say; its rules join `rules`.
pub fn body(
    state: &State,
    clauses: &Clauses<'_>,
    names: &Names<'_>,
    rules: &mut Vec<Rule>,
    compiler: &mut dyn Compiler,
) -> Read<Body> {
    let mut body = Body {
        clauses: spans(clauses),
        initial: None,
        entry: Vec::new(),
        exit: Vec::new(),
    };
    for (word, part) in clauses {
        match *word {
            "initial" => body.initial = Some(part.target(&names.states, compiler)?),
            "on" => rules.push(rule(*part, Some(&state.case), names, compiler)?),
            "entry" | "exit" => {
                let asked = asks(*part, names, compiler)?;
                if asked.is_empty() {
                    return refuse(
                        format!("expected `emit` or `raise` after `{word}`"),
                        part.word,
                    );
                }
                let own = if *word == "entry" {
                    &mut body.entry
                } else {
                    &mut body.exit
                };
                *own = asked;
            }
            _ => {}
        }
    }
    Ok(body)
}

/// The states as a tree, each by its place among all.
impl Machine {
    pub fn place(&self, block: &Block, name: &str) -> Option<usize> {
        (self.states.iter()).position(|state| block.text_of(state.case.name.span) == name)
    }

    /// The states directly in `parent`, or those of the machine itself.
    pub fn inside(&self, parent: Option<usize>) -> impl Iterator<Item = usize> {
        (0..self.states.len()).filter(move |i| self.states[*i].parent == parent)
    }

    /// Whether the state holds others.
    pub fn is_group(&self, place: usize) -> bool {
        self.inside(Some(place)).next().is_some()
    }

    /// The states around `place` and itself, the outermost first.
    pub fn path(&self, place: usize) -> Vec<usize> {
        let mut path: Vec<usize> = successors(Some(place), |i| self.states[*i].parent).collect();
        path.reverse();
        path
    }

    /// The state a run is in after it enters `path`: its last one, or the one
    /// that `initial` leads to inside it.
    pub fn entered(&self, block: &Block, mut path: Vec<usize>) -> Vec<usize> {
        while let Some(body) = path.last().and_then(|i| self.states[*i].body.as_ref())
            && let Some(initial) = &body.initial
            && let Some(next) = self.place(block, block.text_of(initial.name.span))
            && !path.contains(&next)
        {
            path.push(next);
        }
        path
    }

    /// The states without others inside, each by its path. A terminal one has
    /// an empty path: nothing is entered or left there.
    pub fn leaves(&self) -> impl Iterator<Item = Vec<usize>> {
        let leaves = (0..self.states.len()).filter(|i| !self.is_group(*i));
        leaves.map(|i| self.path(i))
    }

    /// Where a rule leads a run that is in `from`: the path it is in then,
    /// and how many states of both paths stay active.
    pub fn moved(&self, block: &Block, from: &[usize], next: &Next) -> (Vec<usize>, usize) {
        let (target, again) = match next {
            Next::Stay(_) => return (from.to_vec(), from.len()),
            Next::Phase(target) => (target, false),
            Next::Again(target) => (target, true),
        };
        let Some(place) = self.place(block, block.text_of(target.name.span)) else {
            return (Vec::new(), 0);
        };
        let path = self.path(place);
        let most = if again { path.len() - 1 } else { usize::MAX };
        let to = self.entered(block, path);
        let same = from.iter().zip(&to).take_while(|(a, b)| a == b).count();
        (to, same.min(most))
    }

    /// Whether anything in the block is more than a flat machine has.
    pub fn is_chart(&self) -> bool {
        !self.internal.is_empty()
            || (self.states.iter()).any(|state| {
                state.parent.is_some()
                    || (state.body.iter()).any(|b| !b.entry.is_empty() || !b.exit.is_empty())
            })
    }
}
