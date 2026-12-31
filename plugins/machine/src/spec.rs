//! The clauses of a `spec Name for Machine { … }` block, at spans of the
//! block: scenarios, the conditions that hold always, and how far to search.

use std::collections::BTreeSet;

use flick_plugin::{Block, Compiler, Span, Token, TokenKind};

use crate::part::{Part, Read, refuse};

pub mod code;
pub mod editor;
pub mod layout;
pub mod temporal;

use temporal::Formula;

/// The words that start a clause.
const CLAUSES: [&str; 6] = [
    "adapter",
    "scenario",
    "invariant",
    "temporal",
    "fairness",
    "explore",
];
/// The words that start a line of a scenario.
const STEPS: [&str; 4] = ["start", "send", "complete", "expect"];
const LIMITS: [&str; 3] = ["max_depth", "max_states", "event_domain"];

pub struct Spec {
    pub name: Token,
    /// The module of the machine, as the file names it.
    pub machine: Span,
    /// The clauses in order, all of each with it.
    pub clauses: Vec<(Span, Clause)>,
}

pub enum Clause {
    /// The system that the machine is checked in: `Client.volatile`.
    Adapter(Span),
    Scenario {
        name: Span,
        steps: Vec<(Span, Step)>,
    },
    Invariant {
        name: Span,
        params: Vec<Span>,
        holds: Span,
    },
    Temporal {
        name: Span,
        formula: Formula,
    },
    /// An action that no run puts off for ever, with patterns for its values.
    Fairness {
        strong: bool,
        action: Value,
    },
    Explore(Vec<(Span, Limit)>),
}

pub enum Step {
    Start,
    Send(Value, Option<Refused>),
    /// The name of a command, and what became of it.
    Complete(Token, Value, Option<Refused>),
    /// The commands, each with the name the scenario gives it.
    Commands(Vec<(Value, Option<Token>)>),
    Phase(Phase),
    /// A condition on what the machine shows, with the first `state` in it.
    Holds(Span, Option<Span>),
}

/// A constructor of the machine with its arguments, written without the name
/// of its module, or another expression.
pub struct Value {
    pub whole: Span,
    pub con: Option<Token>,
    pub arguments: Vec<Span>,
}

/// A state of the machine, `Sealed`, or `Active.Sealed` when it is inside
/// another one. The module of the machine may stand before it.
pub struct Phase {
    pub path: Vec<Token>,
    pub arguments: Vec<Span>,
}

/// `expect rejected`, and the reason that is asked for.
pub struct Refused {
    pub reason: Option<Reason>,
}

pub enum Reason {
    /// `Unhandled`, `GuardFailed` or `Terminal`.
    Machine(Token),
    /// `(Denied reason)`.
    Denied(Value),
}

pub enum Limit {
    Depth(Span),
    States(Span),
    Domain {
        input: Token,
        field: Token,
        values: Span,
    },
}

fn found(words: &[&'static str], word: &str) -> Option<&'static str> {
    words.iter().find(|w| **w == word).copied()
}

/// `Name for Machine` and the rest, the braces with what they hold.
fn head(block: &Block) -> Option<(Token, Span, Part<'_>)> {
    let [name, word, rest @ ..] = &block.tokens[..] else {
        return None;
    };
    let path = (rest.iter()).take_while(|t| block.text_of(t.span) != "{");
    let (path, body) = rest.split_at(path.count());
    let (first, last) = (path.first()?, path.last()?);
    let named = name.kind == TokenKind::Con && first.kind == TokenKind::Con;
    if !named || block.text_of(word.span) != "for" {
        return None;
    }
    let machine = Span {
        start: first.span.start,
        end: last.span.end,
    };
    let body = Part {
        block,
        tokens: body,
        word: last.span,
    };
    Some((*name, machine, body))
}

/// The spec of `block`, or what is wrong with its declaration.
pub fn read(block: &Block, compiler: &mut dyn Compiler) -> Read<Spec> {
    let usage = "expected `spec Name for Machine { … }`, a declaration";
    let Some((name, machine, body)) = head(block) else {
        return refuse(usage, block.whole());
    };
    let Some(body) = body.braced() else {
        return refuse(usage, body.here());
    };
    let (stray, parts) = body.clauses(|word, _| found(&CLAUSES, word));
    if !stray.tokens.is_empty() {
        let clauses = "expected a clause of the spec: `adapter`, `scenario`, `invariant`, `temporal`, `fairness` or `explore`";
        return refuse(clauses, stray.here());
    }
    let mut clauses = Vec::new();
    let mut names = BTreeSet::new();
    let mut explored = false;
    let adapted = parts.iter().any(|(word, _)| *word == "adapter");
    for (i, (word, part)) in parts.into_iter().enumerate() {
        let clause = match word {
            "adapter" if i > 0 => {
                return refuse(
                    "the one `adapter` stands before the other clauses",
                    part.word,
                );
            }
            "adapter" => adapter(part, compiler)?,
            "scenario" => scenario(part, compiler)?,
            "invariant" => invariant(part, compiler)?,
            "temporal" => temporal::temporal(part, compiler)?,
            "fairness" => temporal::fairness(part, compiler)?,
            _ if explored => return refuse("the spec already has `explore`", part.word),
            _ => {
                explored = true;
                explore(part, compiler)?
            }
        };
        let title = match &clause {
            Clause::Scenario { name, .. } => Some(("a scenario", *name)),
            Clause::Invariant { name, .. } | Clause::Temporal { name, .. } => {
                Some(("a condition", *name))
            }
            _ => None,
        };
        if let Some((what, name)) = title
            && !names.insert((what, block.text_of(name)))
        {
            let message = format!("the spec already has {what} {}", block.text_of(name));
            return refuse(message, name);
        }
        if let Clause::Scenario { steps, .. } = &clause
            && adapted
            && let Some((at, _)) = (steps.iter()).find(|(_, s)| matches!(s, Step::Complete(..)))
        {
            let message = "a system has no `complete`: what becomes of a command is one of its actions, which `send` gives";
            return refuse(message, *at);
        }
        clauses.push((part.whole(), clause));
    }
    Ok(Spec {
        name,
        machine,
        clauses,
    })
}

/// The name of a system, `Client.volatile`.
fn adapter(part: Part<'_>, compiler: &mut dyn Compiler) -> Read<Clause> {
    let named = |(i, token): (usize, &Token)| match token.kind {
        TokenKind::Con => i % 2 == 0 && i + 1 < part.tokens.len(),
        TokenKind::Ident => i % 2 == 0 && i + 1 == part.tokens.len(),
        _ => i % 2 == 1 && part.text(*token) == ".",
    };
    if part.tokens.is_empty() || !part.tokens.iter().enumerate().all(named) {
        let message = "expected the name of a system, as `adapter Client.volatile`";
        return refuse(message, part.here());
    }
    let system = part.expr("the name of a system", compiler)?;
    Ok(Clause::Adapter(system))
}

/// The name of a scenario or an invariant, a string without code in it.
fn named<'b>(part: Part<'b>, compiler: &mut dyn Compiler) -> Read<(Span, Part<'b>)> {
    match part.tokens.split_first() {
        Some((name, rest))
            if name.kind == TokenKind::String && !part.text(*name).ends_with("\\{") =>
        {
            let name = part.with(&part.tokens[..1]).expr("a name", compiler)?;
            Ok((name, part.with(rest)))
        }
        _ => refuse("expected a name in quotes", part.here()),
    }
}

fn scenario(part: Part<'_>, compiler: &mut dyn Compiler) -> Read<Clause> {
    let (name, rest) = named(part, compiler)?;
    let Some(inner) = rest.braced() else {
        return refuse("expected `{` and the steps of the scenario", rest.here());
    };
    let (stray, lines) = inner.clauses(|word, _| found(&STEPS, word));
    let unknown = "expected a step of the scenario: `start`, `send`, `complete` or `expect`";
    if !stray.tokens.is_empty() {
        return refuse(unknown, stray.here());
    }
    let mut steps = Vec::new();
    let mut commands: Vec<&str> = Vec::new();
    for (i, (word, line)) in lines.into_iter().enumerate() {
        if (i == 0) != (word == "start") {
            return refuse("a scenario begins with one `start`", line.word);
        }
        let step = match word {
            "start" if line.tokens.is_empty() => Step::Start,
            "start" => return refuse(unknown, line.here()),
            "expect" => expected(line, compiler)?,
            _ => {
                let (given, from) = line.split_at("expect");
                let refused = match from.after("expect") {
                    Some(from) => Some(refused(from, compiler)?),
                    None => None,
                };
                if word == "send" {
                    Step::Send(value(given, "an event after `send`", compiler)?, refused)
                } else {
                    let Some((command, given)) =
                        (given.tokens.split_first()).filter(|(t, _)| t.kind == TokenKind::Ident)
                    else {
                        let what =
                            "expected the name of a command, as `first` in `Commit 2 as first`";
                        return refuse(what, given.here());
                    };
                    if !commands.contains(&line.text(*command)) {
                        let name = line.text(*command);
                        let message = format!(
                            "no command is named `{name}` before this: write `as {name}` after one in `expect commands`"
                        );
                        return refuse(message, command.span);
                    }
                    let given = value(line.with(given), "what became of the command", compiler)?;
                    Step::Complete(*command, given, refused)
                }
            }
        };
        if let Step::Commands(asked) = &step {
            for name in asked.iter().filter_map(|(_, name)| *name) {
                if commands.contains(&line.text(name)) {
                    let message = format!("another command is named `{}`", line.text(name));
                    return refuse(message, name.span);
                }
                commands.push(line.text(name));
            }
        }
        steps.push((line.whole(), step));
    }
    if steps.is_empty() {
        return refuse("a scenario begins with `start`", part.word);
    }
    Ok(Clause::Scenario { name, steps })
}

/// A line that starts with `expect`.
fn expected(line: Part<'_>, compiler: &mut dyn Compiler) -> Read<Step> {
    if line.after("rejected").is_some() {
        let message = "`expect rejected` stands on the line of its `send` or `complete`";
        return refuse(message, line.whole());
    }
    if let Some(place) = line.after("phase") {
        return Ok(Step::Phase(phase(
            place,
            "a state after `phase`",
            compiler,
        )?));
    }
    if let Some(commands) = line.after("commands") {
        return asked(commands, compiler);
    }
    let (holds, state) = condition(line, "a condition after `expect`", compiler)?;
    Ok(Step::Holds(holds, state))
}

/// A condition that calls what the machine shows `state`, and the first place
/// where it does.
fn condition(
    part: Part<'_>,
    what: &str,
    compiler: &mut dyn Compiler,
) -> Read<(Span, Option<Span>)> {
    let holds = part.expr(what, compiler)?;
    let state = the_word(part, "state");
    if let Some(state) = state {
        (compiler.parse_pat(state.start, state.end)).map_err(|d| vec![d])?;
    }
    Ok((holds, state))
}

/// The first name `word` of the part that is no field of another.
fn the_word(part: Part<'_>, word: &str) -> Option<Span> {
    let after = |i: usize| i.checked_sub(1).map(|i| part.text(part.tokens[i]));
    (part.tokens.iter().enumerate())
        .find(|&(i, token)| part.text(*token) == word && after(i) != Some("."))
        .map(|(_, token)| token.span)
}

/// `[Audit, Commit 2 as first]`.
fn asked(part: Part<'_>, compiler: &mut dyn Compiler) -> Read<Step> {
    let inner = match part.tokens {
        [first, inner @ .., last] if part.text(*first) == "[" && part.text(*last) == "]" => inner,
        _ => return refuse("expected the commands in `[ … ]`", part.here()),
    };
    let mut commands = Vec::new();
    let mut rest = part.with(inner);
    while !rest.tokens.is_empty() {
        let (item, from) = rest.split_at(",");
        let (command, name) = item.split_at("as");
        let name = match name.after("as") {
            None => None,
            Some(name) => match name.tokens {
                [name] if name.kind == TokenKind::Ident => Some(*name),
                _ => return refuse("expected one name after `as`", name.here()),
            },
        };
        commands.push((value(command, "a command", compiler)?, name));
        rest = from.after(",").unwrap_or(from);
    }
    Ok(Step::Commands(commands))
}

/// What follows `expect` on the line of an input.
fn refused(part: Part<'_>, compiler: &mut dyn Compiler) -> Read<Refused> {
    let Some(rest) = part.after("rejected") else {
        let message = "expected `rejected`: an input is accepted unless the line says so";
        return refuse(message, part.here());
    };
    let inner = match rest.tokens {
        [first, inner @ .., last] if rest.text(*first) == "(" && rest.text(*last) == ")" => {
            rest.with(inner)
        }
        _ => rest,
    };
    let reason = match inner.tokens {
        [] => None,
        [one] if matches!(inner.text(*one), "Unhandled" | "GuardFailed" | "Terminal") => {
            Some(Reason::Machine(*one))
        }
        _ => {
            let Some(reason) = inner.after("Denied") else {
                let message =
                    "expected `Unhandled`, `GuardFailed`, `Terminal` or `(Denied reason)`";
                return refuse(message, inner.here());
            };
            let what = "a reason after `Denied`";
            Some(Reason::Denied(value(reason, what, compiler)?))
        }
    };
    Ok(Refused { reason })
}

fn value(part: Part<'_>, what: &str, compiler: &mut dyn Compiler) -> Read<Value> {
    let Some(whole) = part.span() else {
        return refuse(format!("expected {what}"), part.word);
    };
    let (first, rest) = (part.tokens[0], part.with(&part.tokens[1..]));
    let next = rest.tokens.first().map(|t| rest.text(*t));
    // `Upload.Commit 2` names its module itself
    if first.kind != TokenKind::Con || next == Some(".") {
        return Ok(Value {
            whole: part.expr(what, compiler)?,
            con: None,
            arguments: Vec::new(),
        });
    }
    Ok(Value {
        whole,
        con: Some(first),
        arguments: arguments(rest, compiler)?,
    })
}

fn arguments(mut rest: Part<'_>, compiler: &mut dyn Compiler) -> Read<Vec<Span>> {
    let mut arguments = Vec::new();
    while !rest.tokens.is_empty() {
        let (argument, more) = rest.atom();
        arguments.push(argument.expr("a value", compiler)?);
        rest = more;
    }
    Ok(arguments)
}

fn phase(part: Part<'_>, what: &str, compiler: &mut dyn Compiler) -> Read<Phase> {
    let (first, mut rest) = part.con(what)?;
    let mut path = vec![first];
    while let Some(inner) = rest.after(".") {
        let (next, more) = inner.con("a state after `.`")?;
        path.push(next);
        rest = more;
    }
    let arguments = arguments(rest, compiler)?;
    Ok(Phase { path, arguments })
}

fn invariant(part: Part<'_>, compiler: &mut dyn Compiler) -> Read<Clause> {
    let (name, rest) = named(part, compiler)?;
    let Some(rest) = rest.after("on") else {
        let message = "expected `on state`, or `on before, event, after, commands`";
        return refuse(message, rest.here());
    };
    let (mut names, holds) = rest.split_at("=");
    let Some(holds) = holds.after("=") else {
        return refuse("expected `=` and the condition", holds.here());
    };
    let whole = names.span().unwrap_or(names.word);
    let mut params = Vec::new();
    while !names.tokens.is_empty() {
        let (one, from) = names.split_at(",");
        let what = "a name for what the condition gets";
        params.push(one.parsed(what, |start, end| compiler.parse_pat(start, end))?);
        names = from.after(",").unwrap_or(from);
    }
    if !matches!(params.len(), 1 | 3 | 4) {
        let message = "expected one name, for a state, or `before, event, after` and maybe `commands`, for a step";
        return refuse(message, whole);
    }
    let holds = holds.expr("the condition", compiler)?;
    Ok(Clause::Invariant {
        name,
        params,
        holds,
    })
}

fn explore(part: Part<'_>, compiler: &mut dyn Compiler) -> Read<Clause> {
    let inner = part.after("bounded").and_then(Part::braced);
    let Some(inner) = inner else {
        return refuse("expected `explore bounded { … }`", part.here());
    };
    let (stray, lines) = inner.clauses(|word, _| found(&LIMITS, word));
    if !stray.tokens.is_empty() {
        let expected = "expected `max_depth`, `max_states` or `event_domain`";
        return refuse(expected, stray.here());
    }
    let mut limits = Vec::new();
    let mut seen = BTreeSet::new();
    for (word, line) in lines {
        let (limit, of) = match word {
            "max_depth" => (
                Limit::Depth(line.expr("a number", compiler)?),
                String::new(),
            ),
            "max_states" => (
                Limit::States(line.expr("a number", compiler)?),
                String::new(),
            ),
            _ => domain(line, compiler)?,
        };
        if !seen.insert((word, of.clone())) {
            let message = format!("`explore` already has `{}`", format!("{word} {of}").trim());
            return refuse(message, line.word);
        }
        limits.push((line.whole(), limit));
    }
    Ok(Clause::Explore(limits))
}

/// `Append.count = [1, 2]`, and the field it is for.
fn domain(line: Part<'_>, compiler: &mut dyn Compiler) -> Read<(Limit, String)> {
    let (of, values) = line.split_at("=");
    let (input, field) = match of.tokens {
        [input, dot, field]
            if input.kind == TokenKind::Con
                && of.text(*dot) == "."
                && field.kind == TokenKind::Ident =>
        {
            (*input, *field)
        }
        _ => {
            let message = "expected a field of an input, as `Append.count`";
            return refuse(message, of.here());
        }
    };
    let Some(values) = values.after("=") else {
        return refuse(
            "expected `=` and a list of the values to try",
            values.here(),
        );
    };
    let values = values.expr("a list of the values to try", compiler)?;
    let name = format!("{}.{}", of.text(input), of.text(field));
    let limit = Limit::Domain {
        input,
        field,
        values,
    };
    Ok((limit, name))
}
