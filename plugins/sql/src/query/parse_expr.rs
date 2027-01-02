//! Expression parser for SQL query blocks (`Parser::expr`, atoms, records,
//! captures, and nested subqueries).

use flick_plugin::{Span, TokenKind};

use super::parse::{E, Op, PREFIX, Parser, Wrong, at_clause, join, wrong};

impl Parser<'_> {
    /// The expression from `at` on, before `end`, its operators binding
    /// at least `min`; and where it ends.
    pub(super) fn expr(&mut self, at: usize, end: usize, min: u8) -> Result<(E, usize), Wrong> {
        let (mut lhs, mut at) = self.prefix(at, end)?;
        while at < end {
            let t = &self.toks[at];
            let Some(op) = (t.kind == TokenKind::Punct
                || (t.kind == TokenKind::Ident && matches!(t.text.as_str(), "like" | "ilike")))
            .then(|| Op::of(&t.text))
            .flatten() else {
                break;
            };
            let (left, right) = op.powers();
            if left < min {
                break;
            }
            let (rhs, next) = self.expr(at + 1, end, right)?;
            if op.comparison()
                && let Some(n) = self.toks.get(next).filter(|_| next < end)
                && Op::of(&n.text).is_some_and(Op::comparison)
            {
                let message =
                    "comparison operators do not chain; combine the comparisons with `&&`";
                return Err(wrong(message, n.span));
            }
            let span = join(lhs.span(), rhs.span());
            lhs = E::Binary(op, Box::new(lhs), Box::new(rhs), span);
            at = next;
        }
        Ok((lhs, at))
    }

    fn prefix(&mut self, at: usize, end: usize) -> Result<(E, usize), Wrong> {
        let Some(t) = self.toks.get(at).filter(|_| at < end) else {
            let near = self
                .toks
                .get(at.saturating_sub(1))
                .map_or(Span { start: 0, end: 0 }, |t| t.span);
            return Err(wrong("expected an expression", near));
        };
        if t.text == "not" || t.text == "-" {
            let (operand, next) = self.expr(at + 1, end, PREFIX)?;
            let span = join(t.span, operand.span());
            let e = if t.text == "not" {
                E::Not(Box::new(operand), span)
            } else {
                E::Neg(Box::new(operand), span)
            };
            return Ok((e, next));
        }
        self.application(at, end)
    }

    /// An atom, applied to the atoms after it when it is a name.
    fn application(&mut self, at: usize, end: usize) -> Result<(E, usize), Wrong> {
        let (head, mut next) = self.atom(at, end)?;
        let E::Path(words, _) = &head else {
            return self.postfix(head, next, end);
        };
        let [name] = &words[..] else {
            return self.postfix(head, next, end);
        };
        if name.kind != TokenKind::Ident {
            return self.postfix(head, next, end);
        }
        let name = name.clone();
        let mut args = Vec::new();
        while next < end && self.at_atom(next) {
            let (arg, after) = self.atom(next, end)?;
            args.push(arg);
            next = after;
        }
        if args.is_empty() {
            return self.postfix(head, next, end);
        }
        let span = join(name.span, args.last().map_or(name.span, E::span));
        self.postfix(E::Apply(name, args, span), next, end)
    }

    /// Optional postfix `filter (where ...)` and `over (...)` clauses.
    fn postfix(&mut self, mut expr: E, mut next: usize, end: usize) -> Result<(E, usize), Wrong> {
        if next < end && self.toks[next].text == "filter" {
            let (filtered, after) = self.parse_filter(expr, next, end)?;
            expr = filtered;
            next = after;
        }
        if next < end && self.toks[next].text == "over" {
            let (windowed, after) = self.parse_over(expr, next, end)?;
            expr = windowed;
            next = after;
        }
        Ok((expr, next))
    }

    fn at_atom(&self, at: usize) -> bool {
        let t = &self.toks[at];
        match t.kind {
            TokenKind::Ident => {
                !at_clause(t)
                    && !matches!(
                        t.text.as_str(),
                        "like"
                            | "ilike"
                            | "when"
                            | "then"
                            | "else"
                            | "end"
                            | "filter"
                            | "over"
                            | "as"
                            | "and"
                            | "between"
                    )
            }
            TokenKind::Con | TokenKind::Number | TokenKind::String => true,
            TokenKind::Keyword => matches!(t.text.as_str(), "true" | "false" | "sql"),
            TokenKind::Punct => matches!(t.text.as_str(), "(" | "$" | "{"),
        }
    }

    pub(super) fn atom(&mut self, at: usize, end: usize) -> Result<(E, usize), Wrong> {
        let t = &self.toks[at];
        match (t.kind, t.text.as_str()) {
            (TokenKind::Ident | TokenKind::Keyword, "case") => self.parse_case(at, end),
            (TokenKind::Ident | TokenKind::Con | TokenKind::Keyword, "sql") => self.sub(at, end),
            (TokenKind::Ident | TokenKind::Con, _) => Ok(self.path(at, end)),
            (TokenKind::Number | TokenKind::String, _) | (TokenKind::Keyword, "true" | "false") => {
                Ok((E::Literal(t.clone()), at + 1))
            }
            (TokenKind::Punct, "(") => {
                let close = self.closing[at];
                let span = join(t.span, self.toks[close].span);
                if at + 1 == close {
                    return Ok((E::Unit(span), close + 1));
                }
                let (inner, after) = self.expr(at + 1, close, 0)?;
                if after != close {
                    return Err(wrong("expected `)`", self.toks[after].span));
                }
                Ok((E::Paren(Box::new(inner), span), close + 1))
            }
            (TokenKind::Punct, "$") => self.capture_or_fn_call(at, end),
            (TokenKind::Punct, "{") => self.record(at),
            _ => {
                let message = "this is not a SQL expression: use columns, parameters, literals, operators and SQL functions";
                Err(wrong(message, t.span))
            }
        }
    }

    fn capture_or_fn_call(&mut self, at: usize, end: usize) -> Result<(E, usize), Wrong> {
        let (cap, next) = self.capture(at, end)?;
        let E::Capture { inner, span } = cap else {
            return Ok((cap, next));
        };
        if next < end && self.toks[next].text == "(" && self.toks[next].span.start == span.end {
            let close = self.closing[next];
            let args = self.comma_exprs(next + 1, close, "function call")?;
            let call_span = join(span, self.toks[close].span);
            return Ok((
                E::FnCall {
                    inner,
                    callee: span,
                    args,
                    span: call_span,
                },
                close + 1,
            ));
        }
        Ok((E::Capture { inner, span }, next))
    }

    /// `name`, `a.b`, `Users.id`: names joined by `.` right after them.
    fn path(&self, at: usize, end: usize) -> (E, usize) {
        let mut words = vec![self.toks[at].clone()];
        let mut i = at + 1;
        while i + 1 < end
            && self.toks[i].text == "."
            && self.toks[i].span.start == words.last().map_or(0, |w| w.span.end)
            && matches!(self.toks[i + 1].kind, TokenKind::Ident | TokenKind::Con)
        {
            words.push(self.toks[i + 1].clone());
            i += 2;
        }
        let span = join(
            words[0].span,
            words.last().map_or(words[0].span, |w| w.span),
        );
        (E::Path(words, span), i)
    }

    /// `$name`, `$name.field` or `$(e)`, the Flick expression right after
    /// `$`.
    fn capture(&self, at: usize, end: usize) -> Result<(E, usize), Wrong> {
        let dollar = &self.toks[at];
        let next = self
            .toks
            .get(at + 1)
            .filter(|n| at + 1 < end && n.span.start == dollar.span.end);
        let Some(next) = next else {
            return Err(wrong("expected a name or `(` right after `$`", dollar.span));
        };
        let after = match (next.kind, next.text.as_str()) {
            (TokenKind::Punct, "(") => self.closing[at + 1] + 1,
            (TokenKind::Ident | TokenKind::Con, _) => self.path(at + 1, end).1,
            _ => return Err(wrong("expected a name or `(` right after `$`", dollar.span)),
        };
        let inner = join(next.span, self.toks[after - 1].span);
        Ok((
            E::Capture {
                inner,
                span: join(dollar.span, inner),
            },
            after,
        ))
    }

    /// `{ label = e; … }`: a field starts at `label =`.
    fn record(&mut self, at: usize) -> Result<(E, usize), Wrong> {
        let close = self.closing[at];
        let mut fields = Vec::new();
        let mut i = at + 1;
        while i < close {
            if self.toks[i].text == ";" {
                i += 1;
                continue;
            }
            let label = &self.toks[i];
            let eq = self.toks.get(i + 1).filter(|_| i + 1 < close);
            if label.kind != TokenKind::Ident || eq.is_none_or(|e| e.text != "=") {
                return Err(wrong("expected a field `label = value`", label.span));
            }
            let mut j = i + 2;
            while j < close && self.toks[j].text != ";" && !self.field_start(j, close) {
                j = self.skip(j);
            }
            let (value, after) = self.expr(i + 2, j, 0)?;
            if after != j {
                return Err(wrong(
                    "expected `;` or the end of the record",
                    self.toks[after].span,
                ));
            }
            fields.push((label.clone(), value));
            i = j;
        }
        let span = join(self.toks[at].span, self.toks[close].span);
        Ok((E::Record(fields, span), close + 1))
    }

    /// Whether a field `label = …` starts at `i`, before `close`.
    fn field_start(&self, i: usize, close: usize) -> bool {
        self.toks[i].kind == TokenKind::Ident && i + 1 < close && self.toks[i + 1].text == "="
    }

    /// `sql { … }` or `sql name { … }` in a query: a subquery.
    fn sub(&mut self, at: usize, end: usize) -> Result<(E, usize), Wrong> {
        let mut i = at + 1;
        let binder = (self.toks.get(i))
            .filter(|t| i < end && t.kind == TokenKind::Ident)
            .cloned();
        if binder.is_some() {
            i += 1;
        }
        if self
            .toks
            .get(i)
            .filter(|_| i < end)
            .is_none_or(|t| t.text != "{")
        {
            return Err(wrong("expected `{` after `sql`", self.toks[at].span));
        }
        let close = self.closing[i];
        let span = join(self.toks[at].span, self.toks[close].span);
        let query = self.clauses(binder, i + 1, close, span)?;
        Ok((E::Sub(Box::new(query)), close + 1))
    }
}
