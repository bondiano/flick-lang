//! A part of a clause: its tokens, and the names, types, expressions and
//! records that stand in them.

use flick_plugin::{Block, Compiler, Diagnostic, Hole, Span, Token, TokenKind};

/// A constructor a clause declares and the types of its fields.
pub struct Case {
    pub name: Token,
    pub fields: Vec<Span>,
}

/// `label = expression` of an update.
pub struct Update {
    pub label: Token,
    pub value: Span,
}

/// `Sealed`, or `Shipped code { note = "x" }`: the phase as the user's
/// expression, and the data it changes.
pub struct Target {
    pub name: Token,
    pub phase: Span,
    pub updates: Vec<Update>,
}

pub type Read<T> = Result<T, Vec<Diagnostic>>;

pub fn refuse<T>(message: impl Into<String>, at: Span) -> Read<T> {
    Err(vec![Diagnostic::error(message, at)])
}

/// The tokens of one clause or a part of it.
#[derive(Clone, Copy)]
pub struct Part<'b> {
    pub block: &'b Block,
    pub tokens: &'b [Token],
    /// Where the clause starts: the place of an error past its last token.
    pub word: Span,
}

impl<'b> Part<'b> {
    /// Everything in the braces of the block.
    pub fn body(block: &'b Block) -> Self {
        Part {
            block,
            tokens: block.body().rest(),
            word: block.whole(),
        }
    }

    /// What stands before the first clause, and the clauses: each word and
    /// the tokens after it. A clause starts with a word that starts a line
    /// outside brackets and that `known` answers for, with the token after it.
    pub fn clauses(
        self,
        known: impl Fn(&str, Option<&str>) -> Option<&'static str>,
    ) -> (Self, Vec<(&'static str, Self)>) {
        let word = |tokens: &[Token], i: usize| {
            let next = tokens.get(i + 1).map(|t| self.text(*t));
            known(self.text(tokens[i]), next)
                .filter(|_| starts_line(self.block, tokens[i].span.start))
        };
        let (stray, mut rest) = self.split(|i, _| word(self.tokens, i).is_some());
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

    pub fn text(self, token: Token) -> &'b str {
        self.block.text_of(token.span)
    }

    pub fn with(self, tokens: &'b [Token]) -> Self {
        Part { tokens, ..self }
    }

    pub fn here(self) -> Span {
        self.tokens.first().map_or(self.word, |t| t.span)
    }

    fn at(self, text: &str) -> bool {
        self.tokens.first().is_some_and(|t| self.text(*t) == text)
    }

    /// The tokens after the first when it is `text`.
    pub fn after(self, text: &str) -> Option<Self> {
        self.at(text).then(|| self.with(&self.tokens[1..]))
    }

    /// The span from the first token to the last.
    pub fn span(self) -> Option<Span> {
        let (first, last) = (self.tokens.first()?, self.tokens.last()?);
        Some(Span {
            start: first.span.start,
            end: last.span.end,
        })
    }

    /// Whether a bracket of the part is not closed.
    pub fn is_open(self) -> bool {
        (self.tokens.iter()).fold(0, |depth, t| nested(depth, self.text(*t))) > 0
    }

    /// The whole clause of the part, its word with it.
    pub fn whole(self) -> Span {
        Span {
            start: self.word.start,
            end: self.tokens.last().map_or(self.word.end, |t| t.span.end),
        }
    }

    /// The parts before and from the first token outside brackets that
    /// `stop` holds for.
    pub fn split(self, stop: impl Fn(usize, Token) -> bool) -> (Self, Self) {
        let mut depth = 0_usize;
        let mut at = self.tokens.len();
        for (i, token) in self.tokens.iter().enumerate() {
            match self.text(*token) {
                _ if depth == 0 && stop(i, *token) => {
                    at = i;
                    break;
                }
                text => depth = nested(depth, text),
            }
        }
        let (before, from) = self.tokens.split_at(at);
        (self.with(before), self.with(from))
    }

    pub fn split_at(self, text: &str) -> (Self, Self) {
        self.split(|_, t| self.text(t) == text)
    }

    /// The first word or bracketed group, with what is written against it,
    /// as `data.bytes`, and the rest.
    pub fn atom(self) -> (Self, Self) {
        let (mut depth, mut end) = (0_usize, None);
        let taken = self.tokens.iter().take_while(|token| {
            if depth == 0 && end.is_some_and(|end| end != token.span.start) {
                return false;
            }
            depth = nested(depth, self.text(**token));
            end = Some(token.span.end);
            true
        });
        let (atom, rest) = self.tokens.split_at(taken.count());
        (self.with(atom), self.with(rest))
    }

    /// The tokens inside the braces that are the whole part.
    pub fn braced(self) -> Option<Self> {
        let [first, inner @ .., last] = self.tokens else {
            return None;
        };
        (self.text(*first) == "{" && self.text(*last) == "}").then(|| self.with(inner))
    }

    pub fn con(self, what: &str) -> Read<(Token, Self)> {
        match self.tokens.split_first() {
            Some((token, rest)) if token.kind == TokenKind::Con => Ok((*token, self.with(rest))),
            _ => refuse(format!("expected {what}"), self.here()),
        }
    }

    pub fn end(self, after: &str) -> Read<()> {
        match self.span() {
            None => Ok(()),
            Some(span) => refuse(
                format!("expected the end of the clause after {after}"),
                span,
            ),
        }
    }

    /// The whole part as `parse` of the compiler reads it.
    pub fn parsed(
        self,
        what: &str,
        parse: impl FnOnce(u32, u32) -> Result<Hole, Diagnostic>,
    ) -> Read<Span> {
        let Some(span) = self.span() else {
            return refuse(format!("expected {what}"), self.word);
        };
        let hole = parse(span.start, span.end).map_err(|d| vec![d])?;
        if hole.span.end < span.end {
            let rest = Span {
                start: hole.span.end,
                end: span.end,
            };
            return refuse(format!("expected the end of {what}"), rest);
        }
        Ok(hole.span)
    }

    pub fn expr(self, what: &str, compiler: &mut dyn Compiler) -> Read<Span> {
        self.parsed(what, |start, end| compiler.parse_expr(start, end))
    }

    /// `A | B Int | C { x : Int }`.
    pub fn cases(self, compiler: &mut dyn Compiler) -> Read<Vec<Case>> {
        let mut cases = Vec::new();
        let mut rest = self.after("|").unwrap_or(self);
        loop {
            let (case, from) = rest.split_at("|");
            let (name, mut fields) = case.con("a name that starts with a capital letter")?;
            let mut types = Vec::new();
            while !fields.tokens.is_empty() {
                let (field, more) = fields.atom();
                // no type starts with a small letter, as a machine has no
                // parameters: this is a clause of another name
                if let [word, ..] = field.tokens
                    && word.kind == TokenKind::Ident
                    && starts_line(self.block, word.span.start)
                {
                    let message = format!("a machine has no clause `{}`", self.text(*word));
                    return refuse(message, word.span);
                }
                types.push(field.parsed("a type", |start, end| compiler.parse_type(start, end))?);
                fields = more;
            }
            cases.push(Case {
                name,
                fields: types,
            });
            match from.after("|") {
                Some(next) => rest = next,
                None => return Ok(cases),
            }
        }
    }

    /// The items of a record: separated by `;` or a line break before `label
    /// separator`.
    pub fn items(self, separator: &str) -> Vec<Self> {
        let mut items = Vec::new();
        let mut rest = self;
        while let Some(first) = rest.tokens.first() {
            if self.text(*first) == ";" {
                rest = rest.with(&rest.tokens[1..]);
                continue;
            }
            let tokens = rest.tokens;
            let (item, from) = rest.split(|i, t| {
                let next = tokens.get(i + 1).map(|t| self.text(*t));
                self.text(t) == ";"
                    || i > 0 && starts_line(self.block, t.span.start) && next == Some(separator)
            });
            items.push(item);
            rest = from;
        }
        items
    }

    /// `label = expression` or `label` alone, inside the braces.
    pub fn updates(self, compiler: &mut dyn Compiler) -> Read<Vec<Update>> {
        let mut updates = Vec::new();
        for item in self.items("=") {
            let Some(label) = (item.tokens.first()).filter(|t| t.kind == TokenKind::Ident) else {
                return refuse("expected the name of a field of `data`", item.here());
            };
            let rest = item.with(&item.tokens[1..]);
            let value = if let Some(value) = rest.after("=") {
                value.expr("the value of the field", compiler)?
            } else {
                rest.end("the name of the field")?;
                label.span
            };
            updates.push(Update {
                label: *label,
                value,
            });
        }
        Ok(updates)
    }

    /// A phase with its fields, then the data in braces. `cases` says how
    /// many fields the phase has, so that braces after them are the data.
    pub fn target(self, cases: &[&Case], compiler: &mut dyn Compiler) -> Read<Target> {
        let (name, rest) = self.con("a state")?;
        let case = known(self.block, cases, name, "state")?;
        let mut last = rest;
        for _ in &case.fields {
            last = last.atom().1;
        }
        let updates = if let Some(inner) = last.braced() {
            inner.updates(compiler)?
        } else {
            last.end("the state")?;
            Vec::new()
        };
        let phase = &self.tokens[..self.tokens.len() - last.tokens.len()];
        Ok(Target {
            name,
            phase: self.with(phase).expr("a state", compiler)?,
            updates,
        })
    }
}

/// How many brackets are open after the token `text`; the code in a string, `"a \{b} c"`, is in brackets as well.
fn nested(depth: usize, text: &str) -> usize {
    if opens(text) {
        depth + 1
    } else {
        depth.saturating_sub(usize::from(closes(text)))
    }
}

pub fn opens(text: &str) -> bool {
    matches!(text, "(" | "[" | "{") || text.starts_with('"') && text.ends_with("\\{")
}

pub fn closes(text: &str) -> bool {
    matches!(text, ")" | "]" | "}") || text.starts_with('}') && text.ends_with('"')
}

/// Whether what starts at `offset` is the first of its line, or of the block.
pub fn starts_line(block: &Block, offset: u32) -> bool {
    let before = block.text[..offset as usize].trim_end_matches([' ', '\t']);
    before.is_empty() || before.ends_with(['\n', '{'])
}

/// The case named by `name`.
pub fn known<'c>(block: &Block, cases: &[&'c Case], name: Token, what: &str) -> Read<&'c Case> {
    let text = block.text_of(name.span);
    match cases.iter().find(|c| block.text_of(c.name.span) == text) {
        Some(case) => Ok(case),
        None => refuse(format!("the machine has no {what} `{text}`"), name.span),
    }
}
