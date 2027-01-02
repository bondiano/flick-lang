//! What an editor shows of a `spec` block, also of one that is not finished:
//! the words that may stand at a place, and what they mean. The names of the
//! machine are in another module, which the interface of plugins does not
//! show, so they are not offered.

use std::slice::from_ref;

use flick_plugin::{Block, Completion, Highlight, Hover, Span, Token, TokenKind};

use crate::editor::{Word, explained, inserted, keyword};
use crate::part::{closes, opens, starts_line};

#[cfg(test)]
mod tests;

const FOR: Word = (
    "for",
    "spec Name for Machine { … }",
    "for ${1:Machine}",
    "The module with the machine, as this file names it.",
);

const CLAUSES: &[Word] = &[
    (
        "adapter",
        "adapter Module.system",
        "adapter ${0:Client.system}",
        "The system that the machine is checked in, a `Machine.System`: the machine, those it talks to and what is between them.",
    ),
    (
        "model",
        "model Service = value",
        "model ${1:Wire} = ${0:Channel.bounded}",
        "What answers the calls of a service while the spec is checked, a `Machine.Service.Model`. The system in `adapter` takes a record with it, by the name of the service: `{ wire = … }`.",
    ),
    (
        "scenario",
        "scenario \"name\" { start … }",
        "scenario \"${1:name}\" {\n  start\n  $0\n}",
        "Inputs for the machine in order, and what is expected after them. `flick spec test` runs it.",
    ),
    (
        "invariant",
        "invariant \"name\" on state = condition",
        "invariant \"${1:name}\" on ${2:state} = ${0:condition}",
        "What holds in every state. With `on before, event, after` it holds for every step, and a fourth name gets the commands of the step.",
    ),
    (
        "temporal",
        "temporal \"name\" = P leads_to Q",
        "temporal \"${1:name}\" = phase ${2:From} leads_to phase ${0:To}",
        "What holds of every run: `always P`, `eventually P`, or `P leads_to Q`, where a state like `Q` comes after each one like `P`. A run may stop anywhere, unless `fairness` says that something still happens.",
    ),
    (
        "fairness",
        "fairness weak Action",
        "fairness weak ${0:Action}",
        "An action that no run puts off for ever. `Send _` is any `Send`, `Send 1` is this one, and `Wire.deliver` is what the model of `Wire` calls so.",
    ),
    (
        "explore",
        "explore bounded { max_depth 8 }",
        "explore bounded {\n  max_depth ${1:8}\n  max_states ${2:10000}\n}",
        "How far `flick spec verify` searches, and which values it tries.",
    ),
];

const ON: &[Word] = &[(
    "on",
    "on state = condition",
    "on ${1:state} = ${0:condition}",
    "Names what the condition gets: a state, or `before, event, after` and maybe `commands` of a step.",
)];

const BOUNDED: &[Word] = &[(
    "bounded",
    "explore bounded { max_depth 8 }",
    "bounded {\n  $0\n}",
    "The search ends at the limits in the braces.",
)];

const FORMS: &[Word] = &[
    (
        "always",
        "always P",
        "always ${0:condition}",
        "Every state is like this.",
    ),
    (
        "eventually",
        "eventually P",
        "eventually ${0:condition}",
        "Every run comes to a state like this.",
    ),
    PHASE,
];

/// What may stand where a condition does.
const PHASE: Word = (
    "phase",
    "phase State",
    "phase ${0:State}",
    "The machine is in this state.",
);
const JOINED: &[Word] = &[
    (
        "leads_to",
        "P leads_to Q",
        "leads_to ${0:condition}",
        "After each state like the first, every run comes to one like the second, at once or later.",
    ),
    (
        "or",
        "phase A or phase B",
        "or ${0:condition}",
        "A state is like one of them.",
    ),
];
const FAIR: &[Word] = &[
    (
        "weak",
        "fairness weak Action",
        "weak ${0:Action}",
        "A run takes it when from some state on it can always be taken.",
    ),
    (
        "strong",
        "fairness strong Action",
        "strong ${0:Action}",
        "A run takes it when it can be taken again and again, also if not all the time.",
    ),
];

const STEPS: &[Word] = &[
    (
        "start",
        "start",
        "start",
        "The initial state of the machine. Each scenario begins with it.",
    ),
    (
        "send",
        "send event",
        "send ${0:Event}",
        "Gives the machine an event. The scenario fails when it is refused, unless the line says `expect rejected`.",
    ),
    (
        "complete",
        "complete command result",
        "complete ${1:command} ${0:Result}",
        "Reports what became of a command that `expect commands` named with `as`.",
    ),
    (
        "expect",
        "expect condition",
        "expect ${0:condition}",
        "A condition on `state`, on `phase` or on the `commands` of the last input.",
    ),
];

const EXPECTED: &[Word] = &[
    (
        "commands",
        "expect commands [A, B 2 as name]",
        "commands [$0]",
        "The last input asked for exactly these commands, in this order.",
    ),
    (
        "phase",
        "expect phase State",
        "phase ${0:State}",
        "The machine is in this state.",
    ),
];

/// What may follow an input: `expect`, then `rejected`.
const REFUSED: &[Word] = &[
    (
        "expect",
        REFUSAL,
        "expect rejected",
        "Says that the machine refuses the input.",
    ),
    (
        "rejected",
        REFUSAL,
        "rejected",
        "The machine refuses the input. Without a reason after it, any will do.",
    ),
];
const REFUSAL: &str = "send event expect rejected reason";

const REASONS: &[Word] = &[
    (
        "Unhandled",
        "expect rejected Unhandled",
        "Unhandled",
        "No rule is for this state and this input.",
    ),
    (
        "GuardFailed",
        "expect rejected GuardFailed",
        "GuardFailed",
        "The condition of the rule is false.",
    ),
    (
        "Terminal",
        "expect rejected Terminal",
        "Terminal",
        "The state is a `terminal` one.",
    ),
    (
        "Denied",
        "expect rejected (Denied reason)",
        "(Denied ${0:Reason})",
        "The rule refuses with this `reason` of the machine.",
    ),
];

const AS: &[Word] = &[(
    "as",
    "expect commands [Commit 2 as first]",
    "as ${0:name}",
    "Names the command, for `complete` to report what became of it.",
)];

const LIMITS: &[Word] = &[
    (
        "max_depth",
        "max_depth 8",
        "max_depth ${0:8}",
        "The longest sequence of inputs to try.",
    ),
    (
        "max_states",
        "max_states 10000",
        "max_states ${0:10000}",
        "The search gives up after this many states.",
    ),
    (
        "event_domain",
        "event_domain Append.count = [0, 1]",
        "event_domain ${1:Event}.${2:field} = [$0]",
        "The values to try for a field of an input.",
    ),
];

/// The words that may go on after a part of a formula: `after` where it can
/// end.
fn side(part: &[&str], after: &'static [Word]) -> &'static [Word] {
    match part.last() {
        None | Some(&("always" | "eventually" | "leads_to" | "or")) => from_ref(&PHASE),
        Some(&"phase") => &[],
        Some(word) => {
            let ends = |c: char| c.is_alphanumeric() || matches!(c, '_' | '"' | ')' | ']' | '}');
            if word.ends_with(ends) { after } else { &[] }
        }
    }
}

/// What stands between one pair of brackets, up to some place.
#[derive(Default)]
struct Level<'b> {
    /// The clause that is being written, or all when it has no clauses.
    line: Vec<&'b str>,
    /// The column of the clauses.
    column: Option<usize>,
}

/// A place in a block: the brackets around it and what is before it.
struct Place<'b> {
    block: &'b Block,
    levels: Vec<Level<'b>>,
    /// The names of commands in this scenario.
    commands: Vec<&'b str>,
}

impl<'b> Place<'b> {
    fn new(block: &'b Block) -> Self {
        Place {
            block,
            levels: vec![Level::default()],
            commands: Vec::new(),
        }
    }

    /// The words that may continue the clause, or start one when `fresh`.
    fn words(&self, fresh: bool) -> &'static [Word] {
        let [outer @ .., last] = &self.levels[..] else {
            return &[];
        };
        let line = if fresh { &[] } else { &last.line[..] };
        let around: Vec<&[&str]> = outer.iter().map(|level| &level.line[..]).collect();
        match (&around[..], line) {
            ([], [_]) => from_ref(&FOR),
            // `adapter` is the first clause
            ([_], []) => &CLAUSES[usize::from(last.column.is_some())..],
            ([_], ["invariant", _]) => ON,
            ([_], ["explore"]) => BOUNDED,
            ([_], ["fairness"]) => FAIR,
            ([_], ["temporal", _, "="]) => FORMS,
            ([_], ["temporal", _, "=", formula @ ..]) => {
                let whole = ["always", "eventually", "leads_to"];
                let ended = whole.iter().any(|word| formula.contains(word));
                side(formula, if ended { &JOINED[1..] } else { JOINED })
            }
            ([_, ["temporal", _, "=", ..], ..], side_of) => side(side_of, &JOINED[1..]),
            ([_, ["scenario", ..]], []) => STEPS,
            ([_, ["scenario", ..]], ["expect"]) => EXPECTED,
            ([_, ["scenario", ..]], ["send" | "complete", .., "expect"]) => &REFUSED[1..],
            ([_, ["scenario", ..]], ["send" | "complete", .., "expect", "rejected"]) => REASONS,
            // `(Denied reason)`
            ([_, ["scenario", ..], [.., "expect", "rejected", "("]], []) => &REASONS[3..],
            ([_, ["scenario", ..]], ["send", _, rest @ ..] | ["complete", _, _, rest @ ..])
                if !rest.contains(&"expect") =>
            {
                &REFUSED[..1]
            }
            ([_, ["scenario", ..], ["expect", "commands", "["]], commands) => {
                let command = commands.rsplit(|word| *word == ",").next();
                let named = command.is_none_or(|words| words.is_empty() || words.contains(&"as"));
                if named { &[] } else { AS }
            }
            ([_, ["explore", ..]], []) => LIMITS,
            _ => &[],
        }
    }

    /// Whether a clause can start at `offset`: on a line of its own, no
    /// deeper than those before it.
    fn is_fresh(&self, offset: u32) -> bool {
        let braces = matches!(&self.levels[..], [_, _] | [_, _, _]);
        let column = self.levels.last().and_then(|level| level.column);
        braces
            && starts_line(self.block, offset)
            && column.is_none_or(|column| self.column(offset) <= column)
    }

    fn column(&self, offset: u32) -> usize {
        let before = &self.block.text[..offset as usize];
        before.len() - before.rfind('\n').map_or(0, |i| i + 1)
    }

    /// Goes past `token`. Gives what it means when it is a word of the block.
    fn step(&mut self, token: Token) -> Option<&'static Word> {
        let text = self.block.text_of(token.span);
        let known = |words: &'static [Word]| words.iter().find(|(word, ..)| *word == text);
        // as the reader does, a word of a clause starts one at any column
        let clause = starts_line(self.block, token.span.start)
            .then(|| known(self.words(true)))
            .flatten();
        let word = clause.or_else(|| known(self.words(false)));
        if closes(text) && self.levels.len() > 1 {
            self.levels.pop();
        }
        let column = self.column(token.span.start);
        let named = token.kind == TokenKind::Ident
            && self.words(false).is_empty()
            && self.levels.len() == 4
            && self.last() == Some("as");
        if named {
            self.commands.push(text);
        }
        if text == "scenario" && clause.is_some() {
            self.commands.clear();
        }
        let level = self.levels.last_mut()?;
        if clause.is_some() {
            level.line.clear();
            level.column.get_or_insert(column);
        }
        level.line.push(text);
        if opens(text) {
            self.levels.push(Level::default());
        }
        word
    }

    fn last(&self) -> Option<&'b str> {
        self.levels.last()?.line.last().copied()
    }
}

/// The words of the block's own, not of the user's code, in their order.
fn own_words(block: &Block) -> impl Iterator<Item = (Span, &'static Word)> {
    let mut place = Place::new(block);
    (block.tokens.iter()).filter_map(move |token| Some((token.span, place.step(*token)?)))
}

pub fn complete(block: &Block, offset: u32, member: bool) -> Vec<Completion> {
    if member {
        return Vec::new();
    }
    let mut place = Place::new(block);
    // the word being written is no part of what comes before it
    let before =
        |t: &&Token| t.span.end < offset || t.span.end == offset && t.kind == TokenKind::Punct;
    let mut start = offset;
    for token in &block.tokens {
        if !before(&token) {
            start = start.min(token.span.start);
            break;
        }
        place.step(*token);
    }
    let fresh = place.is_fresh(start);
    if let ([_, _, _], ["complete"], false) = (
        &place.levels[..],
        &place.levels[place.levels.len() - 1].line[..],
        fresh,
    ) {
        return (place.commands.iter())
            .map(|name| Completion {
                label: (*name).to_owned(),
                detail: Some("a command of this scenario".into()),
                ..Completion::default()
            })
            .collect();
    }
    place.words(fresh).iter().map(inserted).collect()
}

pub fn hover(block: &Block, offset: u32) -> Option<Hover> {
    let (span, word) =
        own_words(block).find(|(span, _)| span.start <= offset && offset < span.end)?;
    Some(explained(span, word))
}

/// Each word of the plugin's own as a keyword.
pub fn highlight(block: &Block) -> Vec<Highlight> {
    own_words(block).map(|(span, _)| keyword(span)).collect()
}
