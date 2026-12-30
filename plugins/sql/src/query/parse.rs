//! The clauses of `sql [params] { … }` read from the tokens of the block:
//! a clause starts at its word, `from x in T` or `where e`, and runs to the
//! next word of a clause or `;` outside brackets; its expressions are the
//! Flick a query writes, parsed with the binding powers of Flick's own
//! operators, so the SQL of each is the one its tree gives.

use flick_plugin::{Block, Diagnostic, Span, Token, TokenKind};

use super::parse_window::WindowSpec;
use crate::table::MALFORMED;

/// The words that start a clause.
pub const CLAUSES: [&str; 33] = [
    "with",
    "from",
    "distinct",
    "distinct_on",
    "join",
    "join_some",
    "left_join",
    "on",
    "use",
    "where",
    "where_all",
    "where_some",
    "where_when",
    "where_filter",
    "group_by",
    "having",
    "order_by",
    "limit",
    "offset",
    "select",
    "union",
    "union_all",
    "insert_into",
    "values",
    "on_conflict",
    "do_nothing",
    "do_update",
    "update",
    "set",
    "set_some",
    "set_patch",
    "delete_from",
    "returning",
];

/// A token of the body: its text and where it is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Tok {
    pub text: String,
    pub span: Span,
    pub kind: TokenKind,
}

/// A clause: its word, the alias of `from x in T`, and its expressions.
#[derive(Debug, Clone)]
pub struct Clause {
    pub word: Tok,
    pub alias: Option<Tok>,
    pub items: Vec<E>,
    pub span: Span,
}

/// A query: its clauses, the name of its parameters, and where it is.
#[derive(Debug, Clone)]
pub struct Query {
    pub binder: Option<Tok>,
    pub clauses: Vec<Clause>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op {
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Like,
    Ilike,
    Concat,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

impl Op {
    pub(super) fn of(text: &str) -> Option<Op> {
        Some(match text {
            "||" => Op::Or,
            "&&" => Op::And,
            "==" => Op::Eq,
            "!=" => Op::Ne,
            "<" => Op::Lt,
            "<=" => Op::Le,
            ">" => Op::Gt,
            ">=" => Op::Ge,
            "like" => Op::Like,
            "ilike" => Op::Ilike,
            "++" => Op::Concat,
            "+" => Op::Add,
            "-" => Op::Sub,
            "*" => Op::Mul,
            "/" => Op::Div,
            "%" => Op::Rem,
            _ => return None,
        })
    }

    /// The binding powers of Flick's table: `||`, `&&` and `++` group to
    /// the right, the others to the left.
    pub(super) fn powers(self) -> (u8, u8) {
        match self {
            Op::Or => (4, 4),
            Op::And => (6, 6),
            Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Like | Op::Ilike => (8, 9),
            Op::Concat => (10, 10),
            Op::Add | Op::Sub => (12, 13),
            Op::Mul | Op::Div | Op::Rem => (14, 15),
        }
    }

    pub fn comparison(self) -> bool {
        matches!(
            self,
            Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Like | Op::Ilike
        )
    }

    pub fn text(self) -> &'static str {
        match self {
            Op::Or => "||",
            Op::And => "&&",
            Op::Eq => "==",
            Op::Ne => "!=",
            Op::Lt => "<",
            Op::Le => "<=",
            Op::Gt => ">",
            Op::Ge => ">=",
            Op::Like => "like",
            Op::Ilike => "ilike",
            Op::Concat => "++",
            Op::Add => "+",
            Op::Sub => "-",
            Op::Mul => "*",
            Op::Div => "/",
            Op::Rem => "%",
        }
    }
}

/// The operand of a prefix operator binds tighter than `*`.
pub(super) const PREFIX: u8 = 18;

/// An expression of a clause.
#[derive(Debug, Clone)]
pub enum E {
    /// `name`, `alias.column`, `params.x`, `Users.column`.
    Path(Vec<Tok>, Span),
    /// `$name`, `$name.field`, `$(e)`: the Flick expression after `$`.
    Capture {
        inner: Span,
        span: Span,
    },
    Literal(Tok),
    Unit(Span),
    Paren(Box<E>, Span),
    Apply(Tok, Vec<E>, Span),
    /// `$fn(a, b)` / `$mod.fn(a, b)` / `$(get_fn ())(a, b)`.
    FnCall {
        inner: Span,
        callee: Span,
        args: Vec<E>,
        span: Span,
    },
    /// `case when c1 then e1 ... [else e2] end`.
    Case {
        branches: Vec<(E, E)>,
        else_: Option<Box<E>>,
        span: Span,
    },
    /// `<agg> filter (where <cond>)`.
    Filter {
        agg: Box<E>,
        cond: Box<E>,
        span: Span,
    },
    /// `<func> over (...)`.
    Over {
        func: Box<E>,
        spec: WindowSpec,
        span: Span,
    },
    /// `name as (sql { ... })` or `name as $(tpl)` inside `with`.
    Cte {
        name: Tok,
        recursive: bool,
        body: Box<E>,
        span: Span,
    },
    Not(Box<E>, Span),
    Neg(Box<E>, Span),
    Binary(Op, Box<E>, Box<E>, Span),
    Record(Vec<(Tok, E)>, Span),
    Sub(Box<Query>),
}

impl E {
    pub fn span(&self) -> Span {
        match self {
            E::Path(_, s)
            | E::Capture { span: s, .. }
            | E::Unit(s)
            | E::Paren(_, s)
            | E::Apply(_, _, s)
            | E::FnCall { span: s, .. }
            | E::Case { span: s, .. }
            | E::Filter { span: s, .. }
            | E::Over { span: s, .. }
            | E::Cte { span: s, .. }
            | E::Not(_, s)
            | E::Neg(_, s)
            | E::Binary(_, _, _, s)
            | E::Record(_, s) => *s,
            E::Literal(t) => t.span,
            E::Sub(q) => q.span,
        }
    }

    /// Visit `self` and every nested expression (including inside subqueries and CTEs).
    #[inline(never)]
    pub fn walk<'a>(&'a self, f: &mut dyn FnMut(&'a E)) {
        f(self);
        match self {
            E::Paren(inner, _) | E::Not(inner, _) | E::Neg(inner, _) => inner.walk(f),
            E::Binary(_, l, r, _) => {
                l.walk(f);
                r.walk(f);
            }
            E::Apply(_, args, _) | E::FnCall { args, .. } => {
                for a in args {
                    a.walk(f);
                }
            }
            E::Record(fields, _) => {
                for (_, v) in fields {
                    v.walk(f);
                }
            }
            E::Case {
                branches, else_, ..
            } => {
                for (c, v) in branches {
                    c.walk(f);
                    v.walk(f);
                }
                if let Some(el) = else_ {
                    el.walk(f);
                }
            }
            E::Filter { agg, cond, .. } => {
                agg.walk(f);
                cond.walk(f);
            }
            E::Over { func, spec, .. } => {
                func.walk(f);
                for p in &spec.partition_by {
                    p.walk(f);
                }
                for o in &spec.order_by {
                    o.walk(f);
                }
            }
            E::Cte { body, .. } => body.walk(f),
            E::Sub(q) => q.walk_exprs(f),
            E::Path(..) | E::Capture { .. } | E::Literal(_) | E::Unit(_) => {}
        }
    }
}

impl Query {
    #[inline(never)]
    pub fn walk_exprs<'a>(&'a self, f: &mut dyn FnMut(&'a E)) {
        for c in &self.clauses {
            for e in &c.items {
                e.walk(f);
            }
        }
    }
}

/// A parse that failed: what is wrong, where.
pub type Wrong = Diagnostic;

#[cold]
#[inline(never)]
fn wrong_str(message: &str, span: Span) -> Wrong {
    Diagnostic::error(message, span).with_code(MALFORMED)
}

pub(super) fn wrong(message: impl AsRef<str>, span: Span) -> Wrong {
    wrong_str(message.as_ref(), span)
}

pub(super) fn join(a: Span, b: Span) -> Span {
    Span {
        start: a.start,
        end: b.end,
    }
}

/// The tokens of `tokens`, with their texts.
pub fn tokens(block: &Block, tokens: &[Token]) -> Vec<Tok> {
    (tokens.iter())
        .map(|t| Tok {
            text: block.text_of(t.span).to_owned(),
            span: t.span,
            kind: t.kind,
        })
        .collect()
}

/// The query of a block: `binder` names its parameters, `body` is the
/// inside of its braces, `whole` the block.
pub fn query(binder: Option<Tok>, body: &[Tok], whole: Span) -> Result<Query, Wrong> {
    let closing = closing(body)?;
    let mut p = Parser {
        toks: body,
        closing: &closing,
    };
    p.clauses(binder, 0, body.len(), whole)
}

/// The comma- or semicolon-separated items inside a `sql order { … }` block.
pub fn order_items(body: &[Tok], whole: Span) -> Result<Vec<E>, Wrong> {
    let closing = closing(body)?;
    let mut p = Parser {
        toks: body,
        closing: &closing,
    };
    let mut items = Vec::new();
    let mut at = 0;
    let end = body.len();
    while at < end {
        if matches!(body[at].text.as_str(), "," | ";") {
            at += 1;
            continue;
        }
        let (e, next) = p.expr(at, end, 0)?;
        items.push(e);
        at = next;
        if at < end {
            if !matches!(body[at].text.as_str(), "," | ";") {
                return Err(wrong(
                    "expected `,`, `;` or the end of `sql order`",
                    body[at].span,
                ));
            }
            at += 1;
        }
    }
    if items.is_empty() {
        return Err(wrong(
            "an empty `sql order` block; use `Sql.Order.empty` instead",
            whole,
        ));
    }
    Ok(items)
}

/// The single SQL expression inside a `sql expr { … }` block.
pub fn expr_body(body: &[Tok], whole: Span) -> Result<E, Wrong> {
    if body.is_empty() {
        return Err(wrong("an empty `sql expr` block", whole));
    }
    let closing = closing(body)?;
    let mut p = Parser {
        toks: body,
        closing: &closing,
    };
    let (e, next) = p.expr(0, body.len(), 0)?;
    let next = if next < body.len() && body[next].text == ";" {
        next + 1
    } else {
        next
    };
    if next != body.len() {
        return Err(wrong("expected the end of `sql expr`", body[next].span));
    }
    Ok(e)
}

/// The index of the closing bracket of each opening one.
fn closing(toks: &[Tok]) -> Result<Vec<usize>, Wrong> {
    let mut out = vec![usize::MAX; toks.len()];
    let mut open: Vec<usize> = Vec::new();
    for (i, t) in toks.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => open.push(i),
            ")" | "]" | "}" => {
                let Some(o) = open.pop() else {
                    return Err(wrong(format!("`{}` closes nothing", t.text), t.span));
                };
                out[o] = i;
            }
            _ => {}
        }
    }
    match open.pop() {
        Some(o) => Err(wrong(
            format!("`{}` is not closed", toks[o].text),
            toks[o].span,
        )),
        None => Ok(out),
    }
}

pub(super) struct Parser<'t> {
    pub(super) toks: &'t [Tok],
    pub(super) closing: &'t [usize],
}

/// Whether `t` starts a clause.
pub(super) fn at_clause(t: &Tok) -> bool {
    matches!(t.kind, TokenKind::Ident | TokenKind::Keyword) && CLAUSES.contains(&t.text.as_str())
}

impl Parser<'_> {
    /// The clauses of the tokens `start..end`.
    pub(super) fn clauses(
        &mut self,
        binder: Option<Tok>,
        start: usize,
        end: usize,
        whole: Span,
    ) -> Result<Query, Wrong> {
        let mut clauses = Vec::new();
        let mut i = start;
        while i < end {
            let t = &self.toks[i];
            if t.text == ";" {
                i += 1;
                continue;
            }
            if !at_clause(t) {
                let message = "expected a SQL clause (`from`, `where`, `select`, …)";
                return Err(wrong(message, t.span));
            }
            let mut j = i + 1;
            while j < end && !self.starts_clause(j) && self.toks[j].text != ";" {
                j = self.skip(j);
            }
            clauses.push(self.clause(i, j)?);
            i = j;
        }
        Ok(Query {
            binder,
            clauses,
            span: whole,
        })
    }

    /// Whether a clause starts at `i`: its word, not a name right after
    /// `$` or `.`, as in `limit $limit` and `t.offset`, nor `with` in `use a with $(scope)`.
    fn starts_clause(&self, i: usize) -> bool {
        let t = &self.toks[i];
        let named = i
            .checked_sub(1)
            .map(|j| &self.toks[j])
            .is_some_and(|p| matches!(p.text.as_str(), "$" | ".") && p.span.end == t.span.start);
        let use_with = t.text == "with"
            && i >= 2
            && self.toks[i - 2].text == "use"
            && matches!(self.toks[i - 1].kind, TokenKind::Ident | TokenKind::Con);
        at_clause(t) && !named && !use_with
    }

    /// The index after the token at `i`, past its brackets.
    pub(super) fn skip(&self, i: usize) -> usize {
        match self.closing[i] {
            usize::MAX => i + 1,
            close => close + 1,
        }
    }

    /// The clause of the tokens `start..end`, its word first.
    fn clause(&mut self, start: usize, end: usize) -> Result<Clause, Wrong> {
        let word = self.toks[start].clone();
        let last = self.toks[end - 1].span;
        let span = join(word.span, last);
        let mut at = start + 1;
        if matches!(
            word.text.as_str(),
            "where_all" | "do_nothing" | "do_update" | "distinct"
        ) {
            if at < end {
                return Err(wrong(
                    format!("`{}` takes no arguments", word.text),
                    self.toks[at].span,
                ));
            }
            return Ok(Clause {
                word,
                alias: None,
                items: Vec::new(),
                span,
            });
        }
        if word.text == "on_conflict" {
            return self.on_conflict_clause(word, at, end, span);
        }
        if word.text == "with" {
            return self.parse_with_clause(word, at, end, span);
        }
        if word.text == "distinct_on" {
            return self.parse_distinct_on(word, at, end, span);
        }
        let mut alias = None;
        if matches!(
            word.text.as_str(),
            "from" | "join" | "left_join" | "join_some"
        ) {
            let named = (self.toks.get(at)).filter(|t| t.kind == TokenKind::Ident && at < end);
            let Some(name) = named else {
                return Err(wrong(
                    format!("`{}` names an alias: `{} x in T`", word.text, word.text),
                    span,
                ));
            };
            alias = Some(name.clone());
            at += 1;
            if self
                .toks
                .get(at)
                .filter(|_| at < end)
                .is_none_or(|t| t.text != "in")
            {
                return Err(wrong(
                    format!("expected `in` after `{} {}`", word.text, name.text),
                    span,
                ));
            }
            at += 1;
        } else if word.text == "use"
            && let Some(target) = self
                .toks
                .get(at)
                .filter(|t| at < end && matches!(t.kind, TokenKind::Ident | TokenKind::Con))
            && self
                .toks
                .get(at + 1)
                .filter(|_| at + 1 < end)
                .is_some_and(|t| t.text == "with")
        {
            alias = Some(target.clone());
            at += 2;
        }
        let mut items = Vec::new();
        while at < end {
            let (e, next) = self.expr(at, end, 0)?;
            items.push(e);
            at = next;
            if at < end {
                if self.toks[at].text != "," {
                    return Err(wrong(
                        "expected `,` or the end of the clause",
                        self.toks[at].span,
                    ));
                }
                at += 1;
            }
        }
        if items.is_empty() {
            return Err(wrong(
                format!("`{}` needs an expression", word.text),
                word.span,
            ));
        }
        Ok(Clause {
            word,
            alias,
            items,
            span,
        })
    }

    fn on_conflict_clause(
        &mut self,
        word: Tok,
        at: usize,
        end: usize,
        span: Span,
    ) -> Result<Clause, Wrong> {
        let mut items = Vec::new();
        if at < end {
            if self.toks[at].text != "(" {
                return Err(wrong(
                    "`on_conflict` expects parenthesized target columns: `on_conflict (Table.col, …)`",
                    self.toks[at].span,
                ));
            }
            let close = self.closing[at];
            if close + 1 != end {
                return Err(wrong(
                    "unexpected token after `on_conflict (…)`",
                    self.toks[close + 1].span,
                ));
            }
            let mut inner = at + 1;
            while inner < close {
                let (e, next) = self.expr(inner, close, 0)?;
                items.push(e);
                inner = next;
                if inner < close {
                    if self.toks[inner].text != "," {
                        return Err(wrong(
                            "expected `,` or `)` in `on_conflict (…)`",
                            self.toks[inner].span,
                        ));
                    }
                    inner += 1;
                }
            }
            if items.is_empty() {
                return Err(wrong(
                    "`on_conflict (…)` needs at least one target column",
                    span,
                ));
            }
        }
        Ok(Clause {
            word,
            alias: None,
            items,
            span,
        })
    }
}
