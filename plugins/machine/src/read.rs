//! The clauses of a `machine` block, at spans of the block. A clause starts
//! with its word, the first of a line; the user's types, patterns and
//! expressions inside are the compiler's to parse.

use flick_plugin::{Block, Compiler, Span, Token, TokenKind};

use crate::part::{Case, Part, Read, Target, Update, known, refuse};

mod check;
mod states;

pub use states::State;

/// The words that start a clause.
pub const CLAUSES: [&str; 15] = [
    "data",
    "limits",
    "initial",
    "state",
    "terminal",
    "event",
    "internal",
    "command",
    "completion",
    "reason",
    "on",
    "entry",
    "exit",
    "otherwise",
    "publish",
];

/// The largest bound of `limits`.
const MOST: usize = 100;

/// What other notations of nested states have and a block does not.
const UNSUPPORTED: [(&str, &str); 6] = [
    (
        "parallel",
        "parallel regions are not supported: one state is active at each level",
    ),
    (
        "history",
        "history is not supported: a state that holds others is entered at its `initial` one",
    ),
    (
        "always",
        "a rule without an event is not supported: `raise` an internal event, and write the rule for it",
    ),
    (
        "after",
        "a timer is not supported: ask for one with `emit`, and take its end as an event",
    ),
    (
        "invoke",
        "a state runs no work of its own: ask for it with `emit`, and name its results in `completion`",
    ),
    (
        "onDone",
        "a state inside another cannot be a last one: `raise` an internal event instead of `onDone`",
    ),
];

pub enum Outcome {
    /// The next state, and what is asked for in the order written.
    Accept { next: Next, asks: Vec<Ask> },
    /// `reject reason`.
    Reject(Span),
}

pub enum Next {
    /// `stay`, with the data it changes.
    Stay(Vec<Update>),
    Phase(Target),
    /// `reenter`: the state is left and entered also when it is active.
    Again(Target),
}

/// `emit command` or `raise event`.
pub struct Ask {
    /// Where the word is.
    pub at: u32,
    pub value: Span,
    /// The internal event that `raise` names.
    pub raised: Option<Token>,
}

/// The bounds of what one input may lead to.
#[derive(Clone, Copy)]
pub struct Limits {
    /// How many internal events may wait.
    pub queue: usize,
    /// How many rules may run, the one of the input among them.
    pub microsteps: usize,
}

/// `on phase + input when guard -> outcome`.
pub struct Rule {
    pub whole: Span,
    /// The name of the state it is for: where the rule names it, or where
    /// the state around the rule is declared.
    pub phase: Token,
    /// The pattern of a state without states of its own.
    pub pattern: Option<Span>,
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
    /// The states with rules, each before those in it.
    pub states: Vec<State>,
    pub terminal: Vec<Case>,
    pub events: Vec<Case>,
    pub internal: Vec<Case>,
    /// Given when the machine has internal events.
    pub limits: Option<(Limits, Vec<Update>)>,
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
        return refuse(unsupported(stray).unwrap_or(expected), stray.here());
    }
    placed(&clauses)?;
    let of = |word: &'static str| (clauses.iter()).filter(move |(w, _)| *w == word);
    let mut found = Vec::new();
    for (_, part) in of("state") {
        states::declared(*part, None, compiler, &mut found)?;
    }
    if let Some((_, second)) = of("state").nth(1)
        && found.iter().all(|(_, clauses)| clauses.is_none())
    {
        return refuse("the machine already has `state`", second.word);
    }
    let mut cases = |word: &'static str| match of(word).next() {
        Some((_, part)) => part.cases(compiler),
        None => Ok(Vec::new()),
    };
    let (terminal, events, internal) = (cases("terminal")?, cases("event")?, cases("internal")?);
    let (commands, reasons) = (cases("command")?, cases("reason")?);
    let required = [("state", found.is_empty()), ("event", events.is_empty())];
    if let Some((word, _)) = required.iter().find(|(_, missing)| *missing) {
        return refuse(format!("the machine has no `{word}` clause"), name.span);
    }
    let data = match of("data").next() {
        Some((_, part)) => Some(data(*part, compiler)?),
        None => None,
    };
    let limits = match of("limits").next() {
        Some((_, part)) => Some(limits(*part, compiler)?),
        None => None,
    };
    let mut completions = Vec::new();
    for (_, part) in of("completion") {
        completions.push(completion(*part, &commands, compiler)?);
    }
    let (mut states, bodies): (Vec<State>, Vec<_>) = found.into_iter().unzip();
    let (mut own, mut rules) = (Vec::new(), Vec::new());
    let initial = {
        let names = Names {
            states: states.iter().map(|s| &s.case).chain(&terminal).collect(),
            inputs: (events.iter().chain(&internal))
                .chain(completions.iter().flat_map(|c| &c.cases))
                .collect(),
            internal: internal.iter().collect(),
        };
        let Some((_, initial)) = of("initial").next() else {
            return refuse("the machine has no `initial` clause", name.span);
        };
        for (_, part) in of("on") {
            rules.push(rule(*part, None, &names, compiler)?);
        }
        for (state, clauses) in states.iter().zip(bodies) {
            own.push(match clauses {
                Some(clauses) => Some(states::body(state, &clauses, &names, &mut rules, compiler)?),
                None => None,
            });
        }
        initial.target(&names.states, compiler)?
    };
    for (state, body) in states.iter_mut().zip(own) {
        state.body = body;
    }
    let Some((_, otherwise)) = of("otherwise").next() else {
        let message = "the machine has no `otherwise reject`, which refuses what no rule accepts";
        return refuse(message, name.span);
    };
    rejecting(*otherwise)?;
    let publish = of("publish").next().map(|(_, part)| published(*part));
    let machine = Machine {
        name,
        clauses: spans(&clauses),
        data,
        initial,
        states,
        terminal,
        events,
        internal,
        limits,
        commands,
        completions,
        reasons,
        rules,
        publish: publish.transpose()?.is_some(),
    };
    check::check(block, &machine)?;
    data_words(block, &machine, compiler)?;
    Ok(machine)
}

/// Refuses a clause that stands there twice, or not in a state.
fn placed(clauses: &[(&'static str, Part<'_>)]) -> Read<()> {
    let of = |word: &'static str| (clauses.iter()).filter(move |(w, _)| *w == word);
    for word in [
        "data",
        "limits",
        "initial",
        "command",
        "event",
        "internal",
        "reason",
        "terminal",
        "otherwise",
        "publish",
    ] {
        if let Some((_, second)) = of(word).nth(1) {
            return refuse(format!("the machine already has `{word}`"), second.word);
        }
    }
    for word in ["entry", "exit"] {
        if let Some((_, part)) = of(word).next() {
            let message =
                format!("`{word}` stands in the braces of a state, as `state Open {{ … }}`");
            return refuse(message, part.word);
        }
    }
    Ok(())
}

/// What `completion Commit = CommitConfirmed | …` declares.
fn completion(part: Part<'_>, commands: &[Case], compiler: &mut dyn Compiler) -> Read<Completion> {
    let (command, rest) = part.con("the command the completions are of")?;
    let commands: Vec<_> = commands.iter().collect();
    known(part.block, &commands, command, "command")?;
    let Some(rest) = rest.after("=") else {
        return refuse(
            "expected `=` and the completions of the command",
            rest.here(),
        );
    };
    Ok(Completion {
        command,
        cases: rest.cases(compiler)?,
    })
}

/// A chart has more than one function, and each binds the data by a word of
/// the user's.
fn data_words(block: &Block, machine: &Machine, compiler: &mut dyn Compiler) -> Read<()> {
    let Some(data) = machine.data.as_ref().filter(|_| machine.is_chart()) else {
        return Ok(());
    };
    let word = block.text_of(data.word);
    for token in (block.tokens.iter()).filter(|t| block.text_of(t.span) == word) {
        (compiler.parse_pat(token.span.start, token.span.end)).map_err(|d| vec![d])?;
    }
    Ok(())
}

impl Rule {
    /// Whether the patterns match every value of their pair: they hold no
    /// constructor and no constant past the names of the pair.
    pub fn is_total(&self, block: &Block) -> bool {
        let source = self.pattern.map(|pattern| (self.phase, pattern));
        (source.iter().chain([&self.input])).all(|(name, pattern)| {
            (block.tokens.iter())
                .filter(|t| t.span.start > name.span.start && t.span.end <= pattern.end)
                .all(|t| match t.kind {
                    TokenKind::Ident => true,
                    TokenKind::Punct => !matches!(block.text_of(t.span), "[" | "]" | "::"),
                    _ => false,
                })
        })
    }
}

/// The names of a machine that its rules refer to.
struct Names<'c> {
    states: Vec<&'c Case>,
    inputs: Vec<&'c Case>,
    internal: Vec<&'c Case>,
}

fn spans(clauses: &[(&'static str, Part<'_>)]) -> Vec<(&'static str, Span)> {
    let whole = |(word, part): &(&'static str, Part<'_>)| (*word, part.whole());
    clauses.iter().map(whole).collect()
}

/// What stands before the first clause of the body, and the clauses.
pub fn clauses(block: &Block) -> (Part<'_>, Vec<(&'static str, Part<'_>)>) {
    Part::body(block).clauses(clause)
}

/// The clause that `word` starts with `next` after it: a word that a user's
/// expression may hold as well starts one only before what it takes.
pub fn clause(word: &str, next: Option<&str>) -> Option<&'static str> {
    let clause = CLAUSES.into_iter().find(|clause| *clause == word)?;
    let is_con = |next: &str| next.starts_with(|c: char| c.is_ascii_uppercase());
    let is = match clause {
        "data" | "limits" => next == Some("{"),
        "internal" => next.is_none_or(is_con),
        "entry" | "exit" => {
            next.is_none_or(|next| matches!(next, "emit" | "raise") || is_con(next))
        }
        _ => true,
    };
    is.then_some(clause)
}

/// What to say of a word that starts no clause.
pub fn no_clause(word: &str) -> String {
    let known = UNSUPPORTED.iter().find(|(other, _)| *other == word);
    known.map_or_else(
        || format!("a machine has no clause `{word}`"),
        |(_, why)| (*why).to_owned(),
    )
}

fn unsupported(part: Part<'_>) -> Option<&'static str> {
    let word = part.text(*part.tokens.first()?);
    (UNSUPPORTED.iter().find(|(other, _)| *other == word)).map(|(_, why)| *why)
}

/// `limits { queue = 2; microsteps = 3 }`.
fn limits(part: Part<'_>, compiler: &mut dyn Compiler) -> Read<(Limits, Vec<Update>)> {
    const EXPECTED: &str = "expected `limits { queue = 2; microsteps = 3 }`";
    let Some(inner) = part.braced() else {
        return refuse(EXPECTED, part.here());
    };
    let given = inner.updates(compiler)?;
    for update in &given {
        if !matches!(part.text(update.label), "queue" | "microsteps") {
            return refuse(EXPECTED, update.label.span);
        }
    }
    let bound = |name: &str| {
        let mut all = given
            .iter()
            .filter(|update| part.text(update.label) == name);
        let Some(update) = all.next() else {
            return refuse(format!("`limits` has no `{name}`"), part.word);
        };
        if let Some(again) = all.next() {
            return refuse(format!("`limits` already has `{name}`"), again.label.span);
        }
        match part.block.text_of(update.value).parse() {
            Ok(bound) if (1..=MOST).contains(&bound) => Ok(bound),
            _ => refuse(
                format!("expected a whole number from 1 to {MOST}"),
                update.value,
            ),
        }
    };
    let limits = Limits {
        queue: bound("queue")?,
        microsteps: bound("microsteps")?,
    };
    Ok((limits, given))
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

/// The rule of a clause `on`; one in the braces of the state `within` may
/// leave out the name of that state.
fn rule(
    part: Part<'_>,
    within: Option<&Case>,
    names: &Names<'_>,
    compiler: &mut dyn Compiler,
) -> Read<Rule> {
    let (head, _) = part.split(|_, t| matches!(part.text(t), "when" | "->"));
    let is_first = |cases: &[&Case]| {
        let first = head.tokens.first().map(|t| part.text(*t));
        (cases.iter()).any(|case| Some(part.text(case.name)) == first)
    };
    let (source, from) = part.split_at("+");
    let of_state = within.filter(|_| head.split_at("+").1.tokens.is_empty());
    let from = match (of_state, from.after("+")) {
        _ if head.split_at("+").1.tokens.is_empty() && is_first(&names.states) => {
            return refuse(no_clause("always"), head.here());
        }
        (Some(_), _) => part,
        (None, Some(from)) => from,
        (None, None) => return refuse("expected `state + event` after `on`", source.here()),
    };
    let (condition, from) = from.split_at("->");
    let arrow = from.here().start;
    let Some(outcome) = from.after("->") else {
        return refuse("expected `->` and what the rule does", condition.here());
    };
    let (input, guard) = condition.split_at("when");
    let mut pattern = |part: Part<'_>, cases: &[&Case], what: &str| -> Read<(Token, Span)> {
        let (name, _) = part.con(&format!("the {what} of the rule"))?;
        known(part.block, cases, name, what)?;
        let what = "the pattern of the rule";
        let pattern = part.parsed(what, |start, end| compiler.parse_pat(start, end))?;
        Ok((name, pattern))
    };
    let (phase, source) = match of_state {
        Some(state) => (state.name, None),
        None => pattern(source, &names.states, "state").map(|(name, at)| (name, Some(at)))?,
    };
    let input = pattern(input, &names.inputs, "event")?;
    let guard = match guard.after("when") {
        Some(guard) => Some(guard.expr("the condition of the rule", compiler)?),
        None => None,
    };
    let outcome = if let Some(reason) = outcome.after("reject") {
        let what = "a reason after `reject`: only `otherwise` rejects without one";
        Outcome::Reject(reason.expr(what, compiler)?)
    } else {
        accepted(outcome, names, compiler)?
    };
    Ok(Rule {
        whole: part.whole(),
        phase,
        pattern: source,
        input,
        guard,
        arrow,
        outcome,
    })
}

fn accepted(part: Part<'_>, names: &Names<'_>, compiler: &mut dyn Compiler) -> Read<Outcome> {
    let (next, from) = part.split(|_, t| is_ask(part.text(t)));
    let next = match (next.after("stay"), next.after("reenter")) {
        (Some(rest), _) if rest.tokens.is_empty() => Next::Stay(Vec::new()),
        (Some(rest), _) => match rest.braced() {
            Some(inner) => Next::Stay(inner.updates(compiler)?),
            None => {
                return refuse(
                    "expected the changed data in braces after `stay`",
                    rest.here(),
                );
            }
        },
        (_, Some(rest)) => Next::Again(rest.target(&names.states, compiler)?),
        _ => Next::Phase(next.target(&names.states, compiler)?),
    };
    let asks = asks(from, names, compiler)?;
    Ok(Outcome::Accept { next, asks })
}

pub fn is_ask(word: &str) -> bool {
    matches!(word, "emit" | "raise")
}

/// `emit Start raise Loaded`.
fn asks(mut part: Part<'_>, names: &Names<'_>, compiler: &mut dyn Compiler) -> Read<Vec<Ask>> {
    let mut asks = Vec::new();
    loop {
        let at = part.here().start;
        let (tells, rest) = match (part.after("emit"), part.after("raise")) {
            (Some(rest), _) => (false, rest),
            (_, Some(rest)) => (true, rest),
            _ => return Ok(asks),
        };
        let (value, more) = rest.split(|_, t| is_ask(part.text(t)));
        let raised = if tells {
            let (event, _) = value.con("an internal event after `raise`")?;
            known(part.block, &names.internal, event, "internal event")?;
            Some(event)
        } else {
            None
        };
        let what = if tells {
            "an internal event after `raise`"
        } else {
            "a command after `emit`"
        };
        let value = value.expr(what, compiler)?;
        asks.push(Ask { at, value, raised });
        part = more;
    }
}
