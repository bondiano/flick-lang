//! Canonical encoding for type-level indices and checked `type let` bodies ([`Index`], [`Term`], [`Body`]).

use crate::types::{Body, Builtin, Ctor, Fun, Index, Lit, Op, Pat, Term};

use super::NonCanonical;
use super::encoder::{Encoder, count, list, node};
use crate::ir::identity::cbor::CborValue;

fn encode_builtin(builtin: Builtin) -> CborValue {
    match builtin {
        Builtin::Succ => node(0, []),
        Builtin::Cons => node(1, []),
        Builtin::Row(lang) => node(2, [lang.name().into()]),
    }
}

fn encode_lit(lit: &Lit) -> CborValue {
    match lit {
        Lit::Int(n) => node(0, [CborValue::bigint_from_i128(*n)]),
        Lit::Char(c) => node(1, [CborValue::Unsigned(u64::from(u32::from(*c)))]),
        Lit::Symbol(s) => node(2, [s.as_str().into()]),
    }
}

const fn op_tag(op: Op) -> u8 {
    match op {
        Op::Add => 0,
        Op::Sub => 1,
        Op::Mul => 2,
        Op::Div => 3,
        Op::Rem => 4,
        Op::Lt => 5,
        Op::Le => 6,
        Op::Gt => 7,
        Op::Ge => 8,
        Op::Eq => 9,
        Op::Ne => 10,
        Op::And => 11,
        Op::Or => 12,
    }
}

const fn is_arithmetic(op: Op) -> bool {
    matches!(op, Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem)
}

impl Encoder<'_> {
    pub(super) fn encode_index(&mut self, index: &Index) -> Result<CborValue, NonCanonical> {
        Ok(match index {
            Index::Int(n) => node(0, [CborValue::bigint_from_i128(*n)]),
            Index::Char(c) => node(1, [CborValue::Unsigned(u64::from(u32::from(*c)))]),
            Index::List(items) => node(2, [list(items, |t| self.encode_type(t))?]),
            Index::Cons(head, tail) => node(3, [self.encode_type(head)?, self.encode_type(tail)?]),
            Index::Succ(inner) => node(4, [self.encode_type(inner)?]),
            Index::Apply { fun, args } => node(
                5,
                [self.encode_fun(fun)?, list(args, |t| self.encode_type(t))?],
            ),
        })
    }

    fn encode_fun(&mut self, fun: &Fun) -> Result<CborValue, NonCanonical> {
        Ok(match fun {
            Fun::Let { module, name } => {
                node(0, [self.encode_module(module)?, name.as_str().into()])
            }
            Fun::Closure { lam, env } => node(
                1,
                [
                    self.encode_lam(&lam.pat, &lam.body)?,
                    list(env, |t| self.encode_type(t))?,
                ],
            ),
            Fun::Thunk { term, env } => node(
                2,
                [self.encode_term(term)?, list(env, |t| self.encode_type(t))?],
            ),
            Fun::Builtin(b) => node(3, [encode_builtin(*b)]),
        })
    }

    fn encode_lam(&mut self, pat: &Pat, body: &Term) -> Result<CborValue, NonCanonical> {
        Ok(CborValue::Array(vec![
            self.encode_pat(pat)?,
            self.encode_term(body)?,
        ]))
    }

    pub(super) fn encode_body(&mut self, body: &Body) -> Result<CborValue, NonCanonical> {
        // Source spans (`body.at` and `body.branches`) are presentation-only and excluded.
        Ok(CborValue::Array(vec![
            list(&body.params, |p| self.encode_pat(p))?,
            self.encode_term(&body.term)?,
        ]))
    }

    fn encode_term(&mut self, term: &Term) -> Result<CborValue, NonCanonical> {
        Ok(match term {
            Term::Var(idx) => node(0, [CborValue::Unsigned(u64::from(*idx))]),
            Term::Let { module, name } => {
                node(1, [self.encode_module(module)?, name.as_str().into()])
            }
            Term::Builtin(b) => node(2, [encode_builtin(*b)]),
            Term::Ty(ty, holes) => {
                let encoded = self.with_term_holes(holes, |this| this.encode_type(ty))?;
                node(3, [encoded])
            }
            Term::Lit(lit) => node(4, [encode_lit(lit)]),
            Term::List(items) => node(5, [list(items, |t| self.encode_term(t))?]),
            Term::Tuple(items) => node(6, [list(items, |t| self.encode_term(t))?]),
            Term::Lam(lam) => node(7, [self.encode_lam(&lam.pat, &lam.body)?]),
            Term::App(f, a) => node(8, [self.encode_term(f)?, self.encode_term(a)?]),
            Term::If(c, y, n) => node(
                9,
                [
                    self.encode_term(c)?,
                    self.encode_term(y)?,
                    self.encode_term(n)?,
                ],
            ),
            Term::Match(scrut, arms) => node(
                10,
                [
                    self.encode_term(scrut)?,
                    list(arms, |(pat, body)| {
                        Ok(CborValue::Array(vec![
                            self.encode_pat(pat)?,
                            self.encode_term(body)?,
                        ]))
                    })?,
                ],
            ),
            Term::Local(pat, val, rest) => node(
                11,
                [
                    self.encode_pat(pat)?,
                    self.encode_term(val)?,
                    self.encode_term(rest)?,
                ],
            ),
            Term::Op(op, a, b, truth) => {
                let encoded_truth = if is_arithmetic(*op) {
                    if truth.starts_with('?') {
                        return Err(NonCanonical::UnresolvedMeta);
                    }
                    if truth.is_empty() {
                        CborValue::Null
                    } else {
                        node(0, [truth.as_str().into()])
                    }
                } else if truth.is_empty() {
                    CborValue::Null
                } else {
                    node(1, [self.encode_module(truth)?])
                };
                node(
                    12,
                    [
                        op_tag(*op).into(),
                        self.encode_term(a)?,
                        self.encode_term(b)?,
                        encoded_truth,
                    ],
                )
            }
        })
    }

    fn encode_pat(&self, pat: &Pat) -> Result<CborValue, NonCanonical> {
        Ok(match pat {
            Pat::Any => node(0, []),
            Pat::Var => node(1, []),
            Pat::Con(ctor, fields) => node(
                2,
                [
                    self.encode_ctor(ctor)?,
                    list(fields, |p| self.encode_pat(p))?,
                ],
            ),
            Pat::Or(alts) => node(3, [list(alts, |p| self.encode_pat(p))?]),
        })
    }

    fn encode_ctor(&self, ctor: &Ctor) -> Result<CborValue, NonCanonical> {
        Ok(match ctor {
            Ctor::Member { module, name } => {
                node(0, [self.encode_module(module)?, name.as_str().into()])
            }
            Ctor::Zero => node(1, []),
            Ctor::Succ => node(2, []),
            Ctor::Nil => node(3, []),
            Ctor::Cons => node(4, []),
            Ctor::Tuple(arity) => node(5, [count(*arity)]),
            Ctor::Lit(lit) => node(6, [encode_lit(lit)]),
            Ctor::Type { module, name } => {
                node(7, [self.encode_module(module)?, name.as_str().into()])
            }
            Ctor::Let { module, name } => {
                node(8, [self.encode_module(module)?, name.as_str().into()])
            }
        })
    }
}
