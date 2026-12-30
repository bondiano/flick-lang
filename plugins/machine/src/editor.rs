//! What an editor shows of a block, also of one that is not finished: the
//! clauses and the names to insert, what a word means, and where a state or
//! an event leads.

use flick_plugin::{Block, Completion, Highlight, HighlightKind, Hover, Span, Token, TokenKind};

use self::outline::{Clause, Outline, asks, one_line};
pub use self::words::Word;
use self::words::{CLAUSES, INSIDE, RULE};

mod outline;
#[cfg(test)]
mod tests;
mod words;

/// The clauses with what a rule may stand for.
const INPUTS: [&str; 3] = ["event", "completion", "internal"];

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
    let home = outline.home(offset);
    let own = |clause: &&Clause<'_>| clause.home == home;
    let nested = !outline.homes.is_empty();
    if at_clause(block, &outline, offset) {
        let given = |word: &str| outline.clauses.iter().filter(own).any(|c| c.word == word);
        let again = |word: &str| match word {
            "on" | "completion" => true,
            "state" => nested,
            _ => false,
        };
        return (if home.is_some() { INSIDE } else { CLAUSES }.iter())
            .filter(|(word, ..)| again(word) || !given(word) || at(block, offset) == Some(*word))
            .map(inserted)
            .collect();
    }
    let Some(&Clause { word, part, .. }) = (outline.clauses.iter())
        .filter(own)
        .rfind(|clause| clause.part.word.end < offset && clause.part.word.start >= block.body)
    else {
        return Vec::new();
    };
    let own = part.with(&written[written.len().min(first_after(&written, part.word))..]);
    if own.tokens.is_empty() {
        return match (word, home) {
            ("on", Some(_)) => [outline.states_in(home, true), outline.of(&INPUTS)].concat(),
            ("on", None) => outline.of(&["state"]),
            ("initial", _) => outline.states_in(home, false),
            ("completion", _) => outline.of(&["command"]),
            ("otherwise", _) => words(&["reject"]),
            ("entry" | "exit", _) => words(&["emit", "raise"]),
            ("publish", _) => vec![Completion {
                label: "model".into(),
                ..Completion::default()
            }],
            _ => Vec::new(),
        };
    }
    if !matches!(word, "on" | "entry" | "exit") || own.is_open() {
        return Vec::new();
    }
    let ruled = word != "on" || own.split_at("->").1.after("->").is_some();
    match last {
        Some("+") if !ruled && own.split_at("when").1.tokens.is_empty() => outline.of(&INPUTS),
        Some("->") => {
            let mut all = outline.of(&["state", "terminal"]);
            all.extend(words(&["stay", "reject"]));
            if nested {
                all.extend(words(&["reenter"]));
            }
            all
        }
        Some("reenter") if ruled => outline.of(&["state"]),
        Some("emit") if ruled => outline.of(&["command"]),
        Some("raise") if ruled => outline.of(&["internal"]),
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
    let data = outline.clauses.iter().find(|clause| clause.word == "data");
    let Some(inner) = data.and_then(|data| data.part.braced()) else {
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
/// than the clauses before it in the same braces.
fn at_clause(block: &Block, outline: &Outline<'_>, offset: u32) -> bool {
    let home = outline.home(offset);
    let from = home.map_or(block.body, |home| outline.homes[home].braces.start);
    let Some(before) = block.text.get(from as usize..offset as usize) else {
        return false;
    };
    let start = before.rfind(['\n', '{']).map_or(0, |i| i + 1);
    let line = &before[start..];
    let word = line.trim_start();
    let indent = |at: u32| {
        let before = &block.text[..at as usize];
        before.len() - before.rfind('\n').map_or(0, |i| i + 1)
    };
    let mut own = outline.clauses.iter().filter(|clause| clause.home == home);
    let clauses = own.next().map(|clause| indent(clause.part.word.start));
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
    let mut leads: Vec<String> = (outline.edges())
        .filter_map(|edge| {
            let to = (edge.to).map_or_else(|| "refused".into(), |to| format!("`{to}`"));
            match named.clause {
                "state" if edge.from == word => Some(format!("- `{}` → {to}", edge.input)),
                "event" | "completion" | "internal" if edge.input == word => {
                    Some(format!("- in `{}` → {to}", edge.from))
                }
                _ => None,
            }
        })
        .collect();
    if let Some(home) = named.home {
        let around = outline.homes[home].name;
        leads.push(format!("- anything else → the rules of `{around}`"));
    }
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
    for Clause { word, part, home } in Outline::new(block).clauses {
        let all = if home.is_some() { INSIDE } else { CLAUSES };
        out.extend(known(all, word).map(|own| (part.word, own)));
        let first = part.tokens.first().map(|t| (t.span, part.text(*t)));
        if let ("otherwise", Some((span, "reject"))) | ("publish", Some((span, "model"))) =
            (word, first)
        {
            out.extend(known(CLAUSES, word).map(|own| (span, own)));
        }
        let starts = match word {
            "on" => {
                let (condition, outcome) = part.split_at("->");
                let outcome = outcome.after("->").unwrap_or(outcome);
                vec![condition.split_at("when").1, outcome]
            }
            "entry" | "exit" => Vec::new(),
            _ => continue,
        };
        let starts = starts.into_iter().chain(asks(part));
        out.extend(starts.filter_map(|part| {
            let first = part.tokens.first()?;
            Some((first.span, known(RULE, part.text(*first))?))
        }));
    }
    out.into_iter()
}
