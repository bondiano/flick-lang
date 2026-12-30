//! Parsers for analytical SQL syntax: `with` / `with recursive` CTEs,
//! `distinct_on`, `case when ... then ... [else ...] end`, aggregate
//! `filter (where ...)`, and window `over (partition_by ... order_by ... [frame])`.

use flick_plugin::{Span, TokenKind};

use super::parse::{Clause, E, Parser, Tok, Wrong, join, wrong};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameUnit {
    Rows,
    Range,
    Groups,
}

impl FrameUnit {
    pub fn sql(self) -> &'static str {
        match self {
            FrameUnit::Rows => "ROWS",
            FrameUnit::Range => "RANGE",
            FrameUnit::Groups => "GROUPS",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameBound {
    UnboundedPreceding(Span),
    Preceding(u64, Span),
    CurrentRow(Span),
    Following(u64, Span),
    UnboundedFollowing(Span),
}

impl FrameBound {
    pub fn span(self) -> Span {
        match self {
            FrameBound::UnboundedPreceding(s)
            | FrameBound::Preceding(_, s)
            | FrameBound::CurrentRow(s)
            | FrameBound::Following(_, s)
            | FrameBound::UnboundedFollowing(s) => s,
        }
    }

    pub fn sql(self) -> String {
        match self {
            FrameBound::UnboundedPreceding(_) => "UNBOUNDED PRECEDING".into(),
            FrameBound::Preceding(n, _) => format!("{n} PRECEDING"),
            FrameBound::CurrentRow(_) => "CURRENT ROW".into(),
            FrameBound::Following(n, _) => format!("{n} FOLLOWING"),
            FrameBound::UnboundedFollowing(_) => "UNBOUNDED FOLLOWING".into(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct WindowFrame {
    pub unit: FrameUnit,
    pub start: FrameBound,
    pub end: Option<FrameBound>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct WindowSpec {
    pub partition_by: Vec<E>,
    pub order_by: Vec<E>,
    pub frame: Option<WindowFrame>,
}

impl Parser<'_> {
    /// `with [recursive] name as (sql { ... }) | $(tpl), ...`
    pub(super) fn parse_with_clause(
        &mut self,
        word: Tok,
        mut at: usize,
        end: usize,
        span: Span,
    ) -> Result<Clause, Wrong> {
        let mut recursive = false;
        if at < end && self.toks[at].text == "recursive" {
            recursive = true;
            at += 1;
        }
        let mut items = Vec::new();
        while at < end {
            let name = self
                .toks
                .get(at)
                .filter(|t| at < end && matches!(t.kind, TokenKind::Ident | TokenKind::Con));
            let Some(name) = name.cloned() else {
                let err_at = self.toks.get(at).map_or(span, |t| t.span);
                return Err(wrong(
                    "expected a CTE name after `with`: `with name as (sql { … })`",
                    err_at,
                ));
            };
            at += 1;
            if self
                .toks
                .get(at)
                .filter(|_| at < end)
                .is_none_or(|t| t.text != "as")
            {
                let err_at = self.toks.get(at).map_or(name.span, |t| t.span);
                return Err(wrong(
                    format!("expected `as` after `{}`", name.text),
                    err_at,
                ));
            }
            at += 1;
            if at >= end {
                return Err(wrong(
                    "expected `(sql { … })` or `$(template)` after `as`",
                    name.span,
                ));
            }
            let (body, next) = self.atom(at, end)?;
            let cte_span = join(name.span, body.span());
            items.push(E::Cte {
                name,
                recursive,
                body: Box::new(body),
                span: cte_span,
            });
            at = next;
            if at < end {
                if self.toks[at].text != "," {
                    return Err(wrong(
                        "expected `,` or the end of `with`",
                        self.toks[at].span,
                    ));
                }
                at += 1;
            }
        }
        if items.is_empty() {
            return Err(wrong(
                "`with` expects at least one CTE: `with name as (sql { … })`",
                span,
            ));
        }
        Ok(Clause {
            word,
            alias: None,
            items,
            span,
        })
    }

    /// `distinct_on (e1, e2)` or `distinct_on e1, e2`.
    pub(super) fn parse_distinct_on(
        &mut self,
        word: Tok,
        at: usize,
        end: usize,
        span: Span,
    ) -> Result<Clause, Wrong> {
        if at >= end {
            return Err(wrong(
                "`distinct_on` expects one or more expressions",
                word.span,
            ));
        }
        let (start_i, stop_i) = if self.toks[at].text == "(" && self.closing[at] + 1 == end {
            (at + 1, self.closing[at])
        } else {
            (at, end)
        };
        let items = self.comma_exprs(start_i, stop_i, "`distinct_on`")?;
        if items.is_empty() {
            return Err(wrong("`distinct_on` expects at least one expression", span));
        }
        Ok(Clause {
            word,
            alias: None,
            items,
            span,
        })
    }

    pub(super) fn comma_exprs(
        &mut self,
        mut at: usize,
        end: usize,
        context: &str,
    ) -> Result<Vec<E>, Wrong> {
        let mut items = Vec::new();
        while at < end {
            let (e, next) = self.expr(at, end, 0)?;
            items.push(e);
            at = next;
            if at < end {
                if self.toks[at].text != "," {
                    return Err(wrong(
                        format!("expected `,` or the end of {context}"),
                        self.toks[at].span,
                    ));
                }
                at += 1;
            }
        }
        Ok(items)
    }

    /// `case when c1 then e1 [when c2 then e2 ...] [else e3] end`
    pub(super) fn parse_case(&mut self, at: usize, end: usize) -> Result<(E, usize), Wrong> {
        let start_span = self.toks[at].span;
        let mut i = at + 1;
        let mut branches = Vec::new();
        while i < end && self.toks[i].text == "when" {
            let when_span = self.toks[i].span;
            i += 1;
            let (cond, next) = self.expr(i, end, 0)?;
            i = next;
            if i >= end || self.toks[i].text != "then" {
                let err_at = self.toks.get(i).map_or(when_span, |t| t.span);
                return Err(wrong("expected `then` after `when` condition", err_at));
            }
            i += 1;
            let (val, next) = self.expr(i, end, 0)?;
            i = next;
            branches.push((cond, val));
        }
        if branches.is_empty() {
            let err_at = self.toks.get(i).map_or(start_span, |t| t.span);
            return Err(wrong(
                "`case` needs at least one `when … then …` branch",
                err_at,
            ));
        }
        let mut else_ = None;
        if i < end && self.toks[i].text == "else" {
            i += 1;
            let (val, next) = self.expr(i, end, 0)?;
            else_ = Some(Box::new(val));
            i = next;
        }
        if i >= end || self.toks[i].text != "end" {
            let err_at = self.toks.get(i).map_or(start_span, |t| t.span);
            return Err(wrong("expected `end` to close `case`", err_at));
        }
        let span = join(start_span, self.toks[i].span);
        Ok((
            E::Case {
                branches,
                else_,
                span,
            },
            i + 1,
        ))
    }

    /// `filter (where <cond>)` starting at `filter`.
    pub(super) fn parse_filter(
        &mut self,
        agg: E,
        at: usize,
        end: usize,
    ) -> Result<(E, usize), Wrong> {
        let lparen = at + 1;
        if lparen >= end || self.toks[lparen].text != "(" {
            return Err(wrong(
                "expected `(where …)` after `filter`",
                self.toks[at].span,
            ));
        }
        let close = self.closing[lparen];
        let inner = lparen + 1;
        if inner >= close || self.toks[inner].text != "where" {
            let err_at = self
                .toks
                .get(inner)
                .map_or(self.toks[lparen].span, |t| t.span);
            return Err(wrong("expected `where` inside `filter (where …)`", err_at));
        }
        let (cond, after) = self.expr(inner + 1, close, 0)?;
        if after != close {
            return Err(wrong(
                "expected `)` after `filter (where …)` condition",
                self.toks[after].span,
            ));
        }
        let span = join(agg.span(), self.toks[close].span);
        Ok((
            E::Filter {
                agg: Box::new(agg),
                cond: Box::new(cond),
                span,
            },
            close + 1,
        ))
    }

    /// `over ([partition_by ...] [order_by ...] [rows|range|groups ...])` starting at `over`.
    pub(super) fn parse_over(
        &mut self,
        func: E,
        at: usize,
        end: usize,
    ) -> Result<(E, usize), Wrong> {
        let lparen = at + 1;
        if lparen >= end || self.toks[lparen].text != "(" {
            return Err(wrong("expected `(…)` after `over`", self.toks[at].span));
        }
        let close = self.closing[lparen];
        let mut i = lparen + 1;
        let mut partition_by = Vec::new();
        let mut order_by = Vec::new();
        let mut frame = None;
        while i < close {
            let word = self.toks[i].text.as_str();
            match word {
                "partition_by" => {
                    if !partition_by.is_empty() {
                        return Err(wrong(
                            "duplicate `partition_by` in `over (…)`",
                            self.toks[i].span,
                        ));
                    }
                    let sec_end = self.window_section_end(i + 1, close);
                    partition_by = self.comma_exprs(i + 1, sec_end, "`partition_by`")?;
                    if partition_by.is_empty() {
                        return Err(wrong(
                            "`partition_by` needs at least one expression",
                            self.toks[i].span,
                        ));
                    }
                    i = sec_end;
                }
                "order_by" => {
                    if !order_by.is_empty() {
                        return Err(wrong(
                            "duplicate `order_by` in `over (…)`",
                            self.toks[i].span,
                        ));
                    }
                    let sec_end = self.window_section_end(i + 1, close);
                    order_by = self.comma_exprs(i + 1, sec_end, "`order_by`")?;
                    if order_by.is_empty() {
                        return Err(wrong(
                            "`order_by` needs at least one expression",
                            self.toks[i].span,
                        ));
                    }
                    i = sec_end;
                }
                "rows" | "range" | "groups" => {
                    if frame.is_some() {
                        return Err(wrong(
                            "duplicate window frame in `over (…)`",
                            self.toks[i].span,
                        ));
                    }
                    let (f, next) = self.parse_frame(i, close)?;
                    frame = Some(f);
                    i = next;
                }
                _ => {
                    return Err(wrong(
                        "expected `partition_by`, `order_by`, `rows`, `range`, or `groups` in `over (…)`",
                        self.toks[i].span,
                    ));
                }
            }
        }
        let span = join(func.span(), self.toks[close].span);
        Ok((
            E::Over {
                func: Box::new(func),
                spec: WindowSpec {
                    partition_by,
                    order_by,
                    frame,
                },
                span,
            },
            close + 1,
        ))
    }

    fn window_section_end(&self, mut j: usize, close: usize) -> usize {
        while j < close {
            let t = &self.toks[j];
            let named = j.checked_sub(1).map(|p| &self.toks[p]).is_some_and(|p| {
                matches!(p.text.as_str(), "$" | ".") && p.span.end == t.span.start
            });
            if !named
                && matches!(
                    t.text.as_str(),
                    "partition_by" | "order_by" | "rows" | "range" | "groups"
                )
            {
                break;
            }
            j = self.skip(j);
        }
        j
    }

    fn parse_frame(&mut self, at: usize, close: usize) -> Result<(WindowFrame, usize), Wrong> {
        let start_span = self.toks[at].span;
        let unit = match self.toks[at].text.as_str() {
            "rows" => FrameUnit::Rows,
            "range" => FrameUnit::Range,
            _ => FrameUnit::Groups,
        };
        let mut i = at + 1;
        if i < close && self.toks[i].text == "between" {
            i += 1;
            let (start, next) = self.parse_frame_bound(i, close)?;
            i = next;
            if i >= close || self.toks[i].text != "and" {
                let err_at = self.toks.get(i).map_or(start.span(), |t| t.span);
                return Err(wrong(
                    "expected `and` in window frame `between <start> and <end>`",
                    err_at,
                ));
            }
            i += 1;
            let (end, next) = self.parse_frame_bound(i, close)?;
            let span = join(start_span, end.span());
            return Ok((
                WindowFrame {
                    unit,
                    start,
                    end: Some(end),
                    span,
                },
                next,
            ));
        }
        let (start, next) = self.parse_frame_bound(i, close)?;
        let span = join(start_span, start.span());
        Ok((
            WindowFrame {
                unit,
                start,
                end: None,
                span,
            },
            next,
        ))
    }

    fn parse_frame_bound(&self, at: usize, close: usize) -> Result<(FrameBound, usize), Wrong> {
        if at >= close {
            let near = self.toks[at.saturating_sub(1)].span;
            return Err(wrong(
                "expected a window frame bound (`unbounded preceding`, `current row`, `<N> preceding`, `<N> following`, `unbounded following`)",
                near,
            ));
        }
        let first = &self.toks[at];
        let second = self.toks.get(at + 1).filter(|_| at + 1 < close);
        match (first.text.as_str(), second.map(|t| t.text.as_str())) {
            ("unbounded", Some("preceding")) => {
                let s = join(first.span, self.toks[at + 1].span);
                Ok((FrameBound::UnboundedPreceding(s), at + 2))
            }
            ("unbounded", Some("following")) => {
                let s = join(first.span, self.toks[at + 1].span);
                Ok((FrameBound::UnboundedFollowing(s), at + 2))
            }
            ("current", Some("row")) => {
                let s = join(first.span, self.toks[at + 1].span);
                Ok((FrameBound::CurrentRow(s), at + 2))
            }
            (_, Some(dir @ ("preceding" | "following"))) if first.kind == TokenKind::Number => {
                let Ok(n) = first.text.parse::<u64>() else {
                    return Err(wrong(
                        "window frame offset must be a non-negative integer",
                        first.span,
                    ));
                };
                let s = join(first.span, self.toks[at + 1].span);
                let bound = if dir == "preceding" {
                    FrameBound::Preceding(n, s)
                } else {
                    FrameBound::Following(n, s)
                };
                Ok((bound, at + 2))
            }
            ("-", _) => Err(wrong(
                "window frame offset must be a non-negative integer",
                first.span,
            )),
            _ => Err(wrong(
                "invalid window frame bound; expected `unbounded preceding`, `current row`, `<N> preceding`, `<N> following`, or `unbounded following`",
                first.span,
            )),
        }
    }
}
