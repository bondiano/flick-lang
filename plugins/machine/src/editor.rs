//! What an editor shows of a block, also of one that is not finished: the
//! clauses and the names to insert, what a word means, and where a state or
//! an event leads.

use flick_plugin::{Block, Completion, Highlight, HighlightKind, Hover, Span, Token, TokenKind};

use crate::part::Part;
use crate::read::clauses;

#[cfg(test)]
mod tests;

/// A word, how it is written, what it inserts and what it means.
pub type Word = (&'static str, &'static str, &'static str, &'static str);

const CLAUSES: &[Word] = &[
    (
        "data",
        "data { field : T }",
        "data { ${1:count} : ${2:Int} }",
        "The fields every state shares. An expression of a rule reads them as `data.field`.",
    ),
    (
        "initial",
        "initial State { field = value }",
        "initial ${1:State}",
        "The state the machine starts in, with a value for each field of `data`.",
    ),
    (
        "state",
        "state A | B T",
        "state ${1:State}",
        "The states with rules, each a constructor that may hold values.",
    ),
    (
        "terminal",
        "terminal A | B T",
        "terminal ${1:State}",
        "The states no rule leaves. An event there is refused with `Terminal`.",
    ),
    (
        "event",
        "event A | B { field : T }",
        "event ${1:Event}",
        "What a caller may ask of the machine.",
    ),
    (
        "command",
        "command A | B T",
        "command ${1:Command}",
        "The work a rule asks for with `emit`. The machine does none of it.",
    ),
    (
        "completion",
        "completion Command = A | B T",
        "completion ${1:Command} = ${2:Done} | ${3:Failed}",
        "The results of a command. Only `complete` takes them, so no event can report one.",
    ),
    (
        "reason",
        "reason A | B T",
        "reason ${1:Reason}",
        "Why a rule refuses with `reject`. The caller gets it in `Denied`.",
    ),
    (
        "on",
        "on state + event when condition -> outcome",
        "on ${1:State} + ${2:Event} -> ${0:stay}",
        "The one rule for a state and an event. Without it, or when its condition is false, the machine refuses.",
    ),
    (
        "otherwise",
        "otherwise reject",
        "otherwise reject",
        "Refuses every pair without a rule. Required.",
    ),
    (
        "publish",
        "publish model",
        "publish model",
        "Lets another package read the rules, with the code of their conditions.",
    ),
];

/// The words inside a rule.
const RULE: &[Word] = &[
    (
        "when",
        "on state + event when condition -> outcome",
        "when ${0:condition}",
        "The condition of the rule. When it is false, the machine refuses with `GuardFailed`.",
    ),
    (
        "stay",
        "-> stay { field = value }",
        "stay",
        "Keeps the state, and may change `data` and ask for commands. A field left out keeps its value.",
    ),
    (
        "reject",
        "-> reject reason",
        "reject ${0:Reason}",
        "Refuses the event with a reason of the machine: no new state and no commands.",
    ),
    (
        "emit",
        "-> outcome emit command",
        "emit ${0:Command}",
        "Asks for a command. The commands keep the order in which they are written.",
    ),
];

/// The clauses that name something, and what they name.
const NAMING: [&str; 6] = [
    "state",
    "terminal",
    "event",
    "command",
    "completion",
    "reason",
];

/// A constructor that a clause declares.
struct Named<'b> {
    clause: &'static str,
    name: &'b str,
    /// As it is declared, `Publishing Int`.
    written: String,
    /// The command a completion is of.
    of: Option<&'b str>,
    at: Span,
}

/// The names a rule joins.
struct Edge<'b> {
    from: &'b str,
    input: &'b str,
    /// None where the rule refuses.
    to: Option<&'b str>,
}

struct Outline<'b> {
    clauses: Vec<(&'static str, Part<'b>)>,
    names: Vec<Named<'b>>,
}

impl<'b> Outline<'b> {
    fn new(block: &'b Block) -> Self {
        let (_, clauses) = clauses(block);
        let mut names = Vec::new();
        for &(clause, part) in clauses.iter().filter(|(word, _)| NAMING.contains(word)) {
            let (of, cases) = match clause {
                "completion" => (first_con(part), part.split_at("=").1.after("=")),
                _ => (None, Some(part)),
            };
            let mut rest = cases.map(|part| part.after("|").unwrap_or(part));
            while let Some(part) = rest.filter(|part| !part.tokens.is_empty()) {
                let (case, from) = part.split_at("|");
                if let Some(first) = case.tokens.first().filter(|t| t.kind == TokenKind::Con) {
                    let end = case.tokens.last().map_or(first.span.end, |t| t.span.end);
                    let start = first.span.start;
                    names.push(Named {
                        clause,
                        name: part.text(*first),
                        written: one_line(block.text_of(Span { start, end })),
                        of,
                        at: first.span,
                    });
                }
                rest = from.after("|");
            }
        }
        Self { clauses, names }
    }

    /// The names of some clauses, for an editor to insert.
    fn of(&self, clauses: &[&str]) -> Vec<Completion> {
        (self.names.iter())
            .filter(|named| clauses.contains(&named.clause))
            .map(|named| Completion {
                label: named.name.to_owned(),
                detail: Some(format!("{} {}", named.clause, named.written)),
                ..Completion::default()
            })
            .collect()
    }

    fn edges(&self) -> impl Iterator<Item = Edge<'b>> {
        let rules = self.clauses.iter().filter(|(word, _)| *word == "on");
        rules.filter_map(|&(_, part)| {
            let (source, from) = part.split_at("+");
            let (input, outcome) = from.after("+")?.split_at("->");
            let from = first_con(source)?;
            let outcome = outcome.after("->")?;
            let to = match outcome.tokens.first().map(|t| outcome.text(*t))? {
                "stay" => Some(from),
                "reject" => None,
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

fn first_con(part: Part<'_>) -> Option<&str> {
    let first = part.tokens.first()?;
    (first.kind == TokenKind::Con).then(|| part.text(*first))
}

fn one_line(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// `member` is for what follows `name.`, whose `.` is not in the block.
pub fn complete(block: &Block, offset: u32, member: bool) -> Vec<Completion> {
    let outline = Outline::new(block);
    // the word being written is no part of what comes before it
    let before = |t: &&Token| {
        t.span.end < offset || t.span.end == offset && (member || t.kind == TokenKind::Punct)
    };
    let written: Vec<Token> = (block.tokens.iter()).take_while(before).copied().collect();
    let last = written.last().map(|t| block.text_of(t.span));
    if member {
        return match last {
            Some("data") => fields(&outline),
            _ => Vec::new(),
        };
    }
    if at_clause(block, &outline, offset) {
        let again = |word: &str| matches!(word, "on" | "completion");
        let given = |word: &str| outline.clauses.iter().any(|(w, _)| *w == word);
        return (CLAUSES.iter())
            .filter(|(word, ..)| again(word) || !given(word) || at(block, offset) == Some(*word))
            .map(inserted)
            .collect();
    }
    let Some(&(clause, part)) = (outline.clauses.iter())
        .rfind(|(_, part)| part.word.end < offset && part.word.start >= block.body)
    else {
        return Vec::new();
    };
    let own = part.with(&written[written.len().min(first_after(&written, part.word))..]);
    if own.tokens.is_empty() {
        return match clause {
            "initial" | "on" => outline.of(&["state"]),
            "completion" => outline.of(&["command"]),
            "otherwise" => words(&["reject"]),
            "publish" => vec![Completion {
                label: "model".into(),
                ..Completion::default()
            }],
            _ => Vec::new(),
        };
    }
    if clause != "on" || own.is_open() {
        return Vec::new();
    }
    let ruled = own.split_at("->").1.after("->").is_some();
    match last {
        Some("+") if !ruled && own.split_at("when").1.tokens.is_empty() => {
            outline.of(&["event", "completion"])
        }
        Some("->") => {
            let mut all = outline.of(&["state", "terminal"]);
            all.extend(words(&["stay", "reject"]));
            all
        }
        Some("emit") if ruled => outline.of(&["command"]),
        Some("reject") if ruled => outline.of(&["reason"]),
        _ => Vec::new(),
    }
}

/// The token `offset` is in, or at the end of.
fn at(block: &Block, offset: u32) -> Option<&str> {
    let token = (block.tokens.iter()).find(|t| t.span.start <= offset && offset <= t.span.end)?;
    Some(block.text_of(token.span))
}

fn first_after(tokens: &[Token], word: Span) -> usize {
    (tokens.iter())
        .position(|t| t.span.start >= word.end)
        .unwrap_or(tokens.len())
}

pub fn inserted(&(word, syntax, snippet, help): &Word) -> Completion {
    Completion {
        label: word.into(),
        detail: Some(syntax.into()),
        documentation: Some(help.into()),
        snippet: Some(snippet.into()),
    }
}

/// What the editor shows of a word of the block's own.
pub fn explained(span: Span, &(_, syntax, _, help): &Word) -> Hover {
    Hover {
        markdown: format!("```flick\n{syntax}\n```\n\n{help}"),
        span,
    }
}

pub fn keyword(span: Span) -> Highlight {
    Highlight {
        span,
        kind: HighlightKind::Keyword,
    }
}

fn words(all: &[&str]) -> Vec<Completion> {
    (RULE.iter())
        .filter(|(word, ..)| all.contains(word))
        .map(inserted)
        .collect()
}

/// The fields of `data` with their types.
fn fields(outline: &Outline<'_>) -> Vec<Completion> {
    let data = outline.clauses.iter().find(|(word, _)| *word == "data");
    let Some(inner) = data.and_then(|(_, part)| part.braced()) else {
        return Vec::new();
    };
    (inner.items(":").iter())
        .filter_map(|item| {
            let label = item.tokens.first()?;
            Some(Completion {
                label: item.text(*label).into(),
                detail: Some(one_line(item.block.text_of(item.span()?))),
                ..Completion::default()
            })
        })
        .collect()
}

/// Whether a clause can start at `offset`: on a line of its own, no deeper
/// than the clauses before it.
fn at_clause(block: &Block, outline: &Outline<'_>, offset: u32) -> bool {
    let Some(before) = block.text.get(block.body as usize..offset as usize) else {
        return false;
    };
    let start = before.rfind(['\n', '{']).map_or(0, |i| i + 1);
    let line = &before[start..];
    let word = line.trim_start();
    let indent = |at: u32| {
        let before = &block.text[..at as usize];
        before.len() - before.rfind('\n').map_or(0, |i| i + 1)
    };
    let clauses = outline
        .clauses
        .first()
        .map(|(_, part)| indent(part.word.start));
    let open = before[..start].ends_with('{') && start > 1;
    word.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !open
        && clauses.is_none_or(|clauses| line.len() - word.len() <= clauses)
}

pub fn hover(block: &Block, offset: u32) -> Option<Hover> {
    let i = (block.tokens.iter()).position(|t| {
        t.span.start >= block.body && t.span.start <= offset && offset < t.span.end
    })?;
    let token = block.tokens[i];
    let shown = |markdown: String| Hover {
        markdown,
        span: token.span,
    };
    let word = block.text_of(token.span);
    if token.kind != TokenKind::Con {
        let (span, word) = own_words(block).find(|(span, _)| *span == token.span)?;
        return Some(explained(span, word));
    }
    // `Other.Open` is of another module
    if i > 0 && block.text_of(block.tokens[i - 1].span) == "." {
        return None;
    }
    let outline = Outline::new(block);
    let named = outline.names.iter().find(|named| named.name == word)?;
    let of = named.of.map_or_else(String::new, |of| format!(" {of} ="));
    let mut markdown = format!("```flick\n{}{of} {}\n```", named.clause, named.written);
    let docs = block.docs_above(named.at.start, "\n");
    if !docs.is_empty() {
        markdown = format!("{markdown}\n\n{docs}");
    }
    let leads: Vec<String> = (outline.edges())
        .filter_map(|edge| {
            let to = (edge.to).map_or_else(|| "refused".into(), |to| format!("`{to}`"));
            match named.clause {
                "state" if edge.from == word => Some(format!("- `{}` → {to}", edge.input)),
                "event" | "completion" if edge.input == word => {
                    Some(format!("- in `{}` → {to}", edge.from))
                }
                _ => None,
            }
        })
        .collect();
    if !leads.is_empty() {
        markdown = format!("{markdown}\n\n{}", leads.join("\n"));
    }
    Some(shown(markdown))
}

/// Each word of the plugin's own as a keyword.
pub fn highlight(block: &Block) -> Vec<Highlight> {
    own_words(block).map(|(span, _)| keyword(span)).collect()
}

/// The words that are the block's own, not of the user's code, in their order.
fn own_words(block: &Block) -> impl Iterator<Item = (Span, &'static Word)> {
    let known = |all: &'static [Word], word: &str| all.iter().find(|(w, ..)| *w == word);
    let mut out = Vec::new();
    for (clause, part) in clauses(block).1 {
        out.extend(known(CLAUSES, clause).map(|word| (part.word, word)));
        let first = part.tokens.first().map(|t| (t.span, part.text(*t)));
        match (clause, first) {
            ("otherwise", Some((span, "reject"))) | ("publish", Some((span, "model"))) => {
                out.extend(known(CLAUSES, clause).map(|word| (span, word)));
            }
            ("on", _) => {
                let (condition, outcome) = part.split_at("->");
                let guard = condition.split_at("when").1;
                let mut starts = vec![("when", guard)];
                if let Some(outcome) = outcome.after("->") {
                    starts.extend([("stay", outcome), ("reject", outcome)]);
                    let mut rest = outcome.split_at("emit").1;
                    while let Some(more) = rest.after("emit") {
                        starts.push(("emit", rest));
                        rest = more.split_at("emit").1;
                    }
                }
                out.extend(starts.into_iter().filter_map(|(word, part)| {
                    part.after(word)?;
                    Some((part.here(), known(RULE, word)?))
                }));
            }
            _ => {}
        }
    }
    out.into_iter()
}
