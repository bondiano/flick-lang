//! The clauses of a `machine` block, at spans of the block. A clause starts
//! with its word, the first of a line; the user's types, patterns and
//! expressions inside are the compiler's to parse.

use std::collections::BTreeSet;

use flick_plugin::{Block, Compiler, Diagnostic, Span, Token, TokenKind};

use crate::part::{Case, Part, Read, Target, Update, known, refuse, starts_line};

/// The words that start a clause.
pub const CLAUSES: [&str; 11] = [
    "data",
    "initial",
    "state",
    "terminal",
    "event",
    "command",
    "completion",
    "reason",
    "on",
    "otherwise",
    "publish",
];

pub enum Outcome {
    /// The next state and the commands in the order written, each with the
    /// place of its `emit`.
    Accept { next: Next, emits: Vec<(u32, Span)> },
    /// `reject reason`.
    Reject(Span),
}

pub enum Next {
    /// `stay`, with the data it changes.
    Stay(Vec<Update>),
    Phase(Target),
}

/// `on phase + input when guard -> outcome`.
pub struct Rule {
    pub whole: Span,
    pub phase: (Token, Span),
    pub input: (Token, Span),
    pub guard: Option<Span>,
    /// Where its `->` starts.
    pub arrow: u32,
    pub outcome: Outcome,
}

/// `completion Commit = CommitConfirmed | …`.
pub struct Completion {
    pub command: Token,
    pub cases: Vec<Case>,
}

/// `data { bytes : Int }`.
pub struct Data {
    /// The word itself, the name the user's expressions read the data by: a
    /// pattern of the user's, as they do not see the names of generated code.
    pub word: Span,
    /// The type, a record.
    pub ty: Span,
    /// The name and the type of each field.
    pub fields: Vec<(Token, Span)>,
}

pub struct Machine {
    pub name: Token,
    /// The clauses in order: the word of each and all of it.
    pub clauses: Vec<(&'static str, Span)>,
    pub data: Option<Data>,
    pub initial: Target,
    pub states: Vec<Case>,
    pub terminal: Vec<Case>,
    pub events: Vec<Case>,
    pub commands: Vec<Case>,
    pub completions: Vec<Completion>,
    pub reasons: Vec<Case>,
    pub rules: Vec<Rule>,
    /// `publish model`: tools may read the rules from another package.
    pub publish: bool,
}

/// The machine of `block`, or what is wrong with its declaration.
pub fn read(block: &Block, compiler: &mut dyn Compiler) -> Read<Machine> {
    let name = match block.arguments() {
        [name] if name.kind == TokenKind::Con => *name,
        _ => {
            let usage = "expected `machine Name { … }`, a declaration";
            return refuse(usage, block.whole());
        }
    };
    let (stray, clauses) = clauses(block);
    if !stray.tokens.is_empty() {
        let expected = "expected a clause of the machine: `state`, `event`, `on` or another";
        return refuse(expected, stray.here());
    }
    let of = |word: &'static str| (clauses.iter()).filter(move |(w, _)| *w == word);
    for word in [
        "data",
        "initial",
        "command",
        "event",
        "reason",
        "state",
        "terminal",
        "otherwise",
        "publish",
    ] {
        if let Some((_, second)) = of(word).nth(1) {
            return refuse(format!("the machine already has `{word}`"), second.word);
        }
    }
    let mut cases = |word: &'static str| match of(word).next() {
        Some((_, part)) => part.cases(compiler),
        None => Ok(Vec::new()),
    };
    let (states, terminal) = (cases("state")?, cases("terminal")?);
    let (events, commands, reasons) = (cases("event")?, cases("command")?, cases("reason")?);
    let required = [("state", states.is_empty()), ("event", events.is_empty())];
    if let Some((word, _)) = required.iter().find(|(_, missing)| *missing) {
        return refuse(format!("the machine has no `{word}` clause"), name.span);
    }
    let data = match of("data").next() {
        Some((_, part)) => Some(data(*part, compiler)?),
        None => None,
    };
    let mut completions = Vec::new();
    for (_, part) in of("completion") {
        let (command, rest) = part.con("the command the completions are of")?;
        known(
            block,
            &commands.iter().collect::<Vec<_>>(),
            command,
            "command",
        )?;
        let Some(rest) = rest.after("=") else {
            return refuse(
                "expected `=` and the completions of the command",
                rest.here(),
            );
        };
        completions.push(Completion {
            command,
            cases: rest.cases(compiler)?,
        });
    }
    let all: Vec<&Case> = states.iter().chain(&terminal).collect();
    let Some((_, initial)) = of("initial").next() else {
        return refuse("the machine has no `initial` clause", name.span);
    };
    let initial = initial.target(&all, compiler)?;
    let inputs: Vec<&Case> = (events.iter())
        .chain(completions.iter().flat_map(|c| &c.cases))
        .collect();
    let mut rules = Vec::new();
    for (_, part) in of("on") {
        rules.push(rule(*part, &all, &inputs, compiler)?);
    }
    let Some((_, otherwise)) = of("otherwise").next() else {
        let message = "the machine has no `otherwise reject`, which refuses what no rule accepts";
        return refuse(message, name.span);
    };
    rejecting(*otherwise)?;
    let publish = of("publish").next().map(|(_, part)| published(*part));
    let clauses = (clauses.iter())
        .map(|(word, part)| (*word, part.whole()))
        .collect();
    let machine = Machine {
        name,
        clauses,
        data,
        initial,
        states,
        terminal,
        events,
        commands,
        completions,
        reasons,
        rules,
        publish: publish.transpose()?.is_some(),
    };
    check(block, &machine)?;
    Ok(machine)
}

/// What stands before the first clause of the body, and the clauses: each word
/// and the tokens after it.
pub fn clauses(block: &Block) -> (Part<'_>, Vec<(&'static str, Part<'_>)>) {
    let all = Part {
        block,
        tokens: block.body().rest(),
        word: block.whole(),
    };
    let word = |tokens: &[Token], i: usize| {
        let token = tokens[i];
        let next = tokens.get(i + 1).map(|t| block.text_of(t.span));
        (CLAUSES.into_iter())
            .find(|w| *w == block.text_of(token.span))
            .filter(|w| starts_line(block, token.span.start) && (*w != "data" || next == Some("{")))
    };
    let (stray, mut rest) = all.split(|i, _| word(all.tokens, i).is_some());
    let mut clauses = Vec::new();
    while let [first, ..] = rest.tokens
        && let Some(clause) = word(rest.tokens, 0)
    {
        let tokens = rest.tokens;
        let (own, from) = rest.split(|i, _| i > 0 && word(tokens, i).is_some());
        let part = Part {
            word: first.span,
            ..own.with(&own.tokens[1..])
        };
        clauses.push((clause, part));
        rest = from;
    }
    (stray, clauses)
}

/// `otherwise reject`.
fn rejecting(part: Part<'_>) -> Read<()> {
    match part.after("reject") {
        Some(rest) => rest.end("`otherwise reject`"),
        None => refuse("expected `reject` after `otherwise`", part.here()),
    }
}

/// `publish model`.
fn published(part: Part<'_>) -> Read<bool> {
    match part.after("model") {
        Some(rest) => rest.end("`publish model`").map(|()| true),
        None => refuse("expected `model` after `publish`", part.here()),
    }
}

fn data(part: Part<'_>, compiler: &mut dyn Compiler) -> Read<Data> {
    let word = part.word;
    (compiler.parse_pat(word.start, word.end)).map_err(|d| vec![d])?;
    let ty = part.parsed("a record type", |start, end| {
        compiler.parse_type(start, end)
    })?;
    let Some(inner) = part.braced() else {
        return refuse("expected a record type, as `{ bytes : Int }`", ty);
    };
    if inner.tokens.is_empty() {
        return refuse("`data` has no fields: leave the clause out", ty);
    }
    let mut fields = Vec::new();
    for item in inner.items(":") {
        let label = item.tokens[0];
        if part.text(label) == "phase" {
            let message =
                "`phase` is the state in what `observe` gives: name the field another way";
            return refuse(message, label.span);
        }
        let field = item.with(&item.tokens[1..]);
        let Some(field) = field.after(":") else {
            return refuse("expected `:` and the type of the field", label.span);
        };
        let ty = field.parsed("a type", |start, end| compiler.parse_type(start, end))?;
        fields.push((label, ty));
    }
    Ok(Data { word, ty, fields })
}

fn rule(
    part: Part<'_>,
    states: &[&Case],
    inputs: &[&Case],
    compiler: &mut dyn Compiler,
) -> Read<Rule> {
    let mut named = |part: Part<'_>, cases: &[&Case], what: &str| -> Read<(Token, Span)> {
        let (name, _) = part.con(&format!("the {what} of the rule"))?;
        known(part.block, cases, name, what)?;
        let what = "the pattern of the rule";
        let pattern = part.parsed(what, |start, end| compiler.parse_pat(start, end))?;
        Ok((name, pattern))
    };
    let (source, from) = part.split_at("+");
    let Some(from) = from.after("+") else {
        return refuse("expected `state + event` after `on`", source.here());
    };
    let (condition, from) = from.split_at("->");
    let arrow = from.here().start;
    let Some(outcome) = from.after("->") else {
        return refuse("expected `->` and what the rule does", condition.here());
    };
    let (input, guard) = condition.split_at("when");
    let phase = named(source, states, "state")?;
    let input = named(input, inputs, "event")?;
    let guard = match guard.after("when") {
        Some(guard) => Some(guard.expr("the condition of the rule", compiler)?),
        None => None,
    };
    let outcome = if let Some(reason) = outcome.after("reject") {
        let what = "a reason after `reject`: only `otherwise` rejects without one";
        Outcome::Reject(reason.expr(what, compiler)?)
    } else {
        accepted(outcome, states, compiler)?
    };
    Ok(Rule {
        whole: part.whole(),
        phase,
        input,
        guard,
        arrow,
        outcome,
    })
}

fn accepted(part: Part<'_>, states: &[&Case], compiler: &mut dyn Compiler) -> Read<Outcome> {
    let (next, mut from) = part.split_at("emit");
    let next = match next.after("stay") {
        Some(rest) if rest.tokens.is_empty() => Next::Stay(Vec::new()),
        Some(rest) => match rest.braced() {
            Some(inner) => Next::Stay(inner.updates(compiler)?),
            None => {
                return refuse(
                    "expected the changed data in braces after `stay`",
                    rest.here(),
                );
            }
        },
        None => Next::Phase(next.target(states, compiler)?),
    };
    let mut emits = Vec::new();
    while let Some(rest) = from.after("emit") {
        let (command, more) = rest.split_at("emit");
        let word = from.here().start;
        emits.push((word, command.expr("a command after `emit`", compiler)?));
        from = more;
    }
    Ok(Outcome::Accept { next, emits })
}

/// What the compiler would not find in the code of the block, or would
/// report without the words of the machine.
fn check(block: &Block, machine: &Machine) -> Read<()> {
    let text = |token: Token| block.text_of(token.span);
    let mut found = Vec::new();
    let labels: Vec<&str> = (machine.data.iter())
        .flat_map(|data| data.fields.iter().map(|(label, _)| text(*label)))
        .collect();
    let updates = (machine.rules.iter()).flat_map(|rule| match &rule.outcome {
        Outcome::Accept {
            next: Next::Stay(updates) | Next::Phase(Target { updates, .. }),
            ..
        } => updates.as_slice(),
        Outcome::Reject(_) => &[],
    });
    for update in machine.initial.updates.iter().chain(updates) {
        let label = text(update.label);
        if !labels.contains(&label) {
            let message = format!("the machine has no field `{label}` in `data`");
            found.push(Diagnostic::error(message, update.label.span));
        }
    }
    let given: Vec<&str> = (machine.initial.updates.iter())
        .map(|u| text(u.label))
        .collect();
    for label in labels.iter().filter(|l| !given.contains(l)) {
        let message = format!("`initial` gives no value to `{label}`");
        found.push(Diagnostic::error(message, machine.initial.name.span));
    }
    let mut pairs = BTreeSet::new();
    for rule in &machine.rules {
        let (phase, input) = (text(rule.phase.0), text(rule.input.0));
        if machine.terminal.iter().any(|c| text(c.name) == phase) {
            let message = format!("`{phase}` is terminal: no rule leaves it");
            found.push(Diagnostic::error(message, rule.phase.1));
        } else if !pairs.insert((phase, input)) {
            let message = format!(
                "a second rule for `{phase} + {input}`: one rule decides a pair, with `if` in its expressions where it needs more cases"
            );
            found.push(Diagnostic::error(message, rule.phase.1));
        }
    }
    if found.is_empty() { Ok(()) } else { Err(found) }
}
