//! Closed record spread elaboration into the existing certified core.

use std::cell::Cell;
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::check::trace::{Trace, key};
use crate::generate::Program;
use crate::subst;
use crate::syntax::{Arm, Name, Term};
use crate::types::{Fields, Scheme, Type};

use super::Unsupported;

pub(super) fn elaborate(program: &Program, trace: &Trace) -> Result<Program, Unsupported> {
    let elaborator = Elaborator {
        trace,
        next: Cell::new(0),
    };
    Ok(Program {
        scheme: program.scheme.clone(),
        term: elaborator.term(&program.term)?,
    })
}

struct Elaborator<'a> {
    trace: &'a Trace,
    next: Cell<usize>,
}

impl Elaborator<'_> {
    fn fields(&self, term: &Term) -> Result<(Type, Fields), Unsupported> {
        let node = self
            .trace
            .get(&key(term))
            .ok_or("a spread operand without its type")?;
        let ty = node
            .inferred
            .as_ref()
            .or(node.expected.as_ref())
            .ok_or("a spread operand without its type")?
            .clone();
        let mut bare = &ty;
        while let Type::Captured(inner, _) | Type::Bounded(inner, _) = bare {
            bare = inner;
        }
        match bare {
            Type::Record(fields) if fields.tail.is_none() => Ok((ty.clone(), fields.clone())),
            _ => Err("a spread of an open or non-record type".into()),
        }
    }

    fn fresh(&self, operand: &Term) -> Name {
        let free = subst::free_vars(operand);
        loop {
            let n = self.next.get();
            self.next.set(n + 1);
            let name = Name::from(format!("$cert_spread_{n}"));
            if !free.contains(&name) {
                return name;
            }
        }
    }

    fn overlay(&self, original: &Term, left: &Term, right: &Term) -> Result<Term, Unsupported> {
        let (left_ty, left_fields) = self.fields(left)?;
        let (right_ty, right_fields) = self.fields(right)?;
        let left_name = self.fresh(original);
        let right_name = self.fresh(original);
        let mut winners: BTreeMap<Name, Name> = left_fields
            .fields
            .into_keys()
            .map(|label| (label, left_name.clone()))
            .collect();
        winners.extend(
            right_fields
                .fields
                .into_keys()
                .map(|label| (label, right_name.clone())),
        );
        let mut fields: Vec<_> = winners
            .into_iter()
            .map(|(label, owner)| (label.clone(), Term::Field(Rc::new(Term::Var(owner)), label)))
            .collect();
        fields.sort_by(|a, b| a.0.encode_utf16().cmp(b.0.encode_utf16()));
        let right = Term::Let(
            right_name,
            Some(Rc::new(Scheme::new(Vec::new(), right_ty))),
            Rc::new(self.term(right)?),
            Rc::new(Term::Record(fields.into())),
        );
        Ok(Term::Let(
            left_name,
            Some(Rc::new(Scheme::new(Vec::new(), left_ty))),
            Rc::new(self.term(left)?),
            Rc::new(right),
        ))
    }

    fn terms(&self, terms: &[Term]) -> Result<Rc<[Term]>, Unsupported> {
        terms.iter().map(|term| self.term(term)).collect()
    }

    fn arms(&self, arms: &[Arm]) -> Result<Rc<[Arm]>, Unsupported> {
        arms.iter()
            .map(|arm| {
                Ok(Arm {
                    pat: arm.pat.clone(),
                    guard: arm.guard.as_ref().map(|g| self.term(g)).transpose()?,
                    body: self.term(&arm.body)?,
                })
            })
            .collect()
    }

    fn term(&self, term: &Term) -> Result<Term, Unsupported> {
        if !subst::any(term, &|term| matches!(term, Term::Overlay(..))) {
            return Ok(term.clone());
        }
        let rc = |term: &Term| self.term(term).map(Rc::new);
        Ok(match term {
            Term::Overlay(left, right) => self.overlay(term, left, right)?,
            Term::Lam(name, body) => Term::Lam(name.clone(), rc(body)?),
            Term::App(f, a) => Term::App(rc(f)?, rc(a)?),
            Term::Let(name, sig, value, body) => {
                Term::Let(name.clone(), sig.clone(), rc(value)?, rc(body)?)
            }
            Term::LetRec(name, sig, value, body) => {
                Term::LetRec(name.clone(), sig.clone(), rc(value)?, rc(body)?)
            }
            Term::Match(value, arms) => Term::Match(rc(value)?, self.arms(arms)?),
            Term::Tuple(terms) => Term::Tuple(self.terms(terms)?),
            Term::List(terms) => Term::List(self.terms(terms)?),
            Term::Record(fields) => Term::Record(
                fields
                    .iter()
                    .map(|(label, value)| Ok((label.clone(), self.term(value)?)))
                    .collect::<Result<_, Unsupported>>()?,
            ),
            Term::Field(value, label) => Term::Field(rc(value)?, label.clone()),
            Term::Update(value, label, next) => Term::Update(rc(value)?, label.clone(), rc(next)?),
            Term::Task(body) => Term::Task(rc(body)?),
            Term::Await(body) => Term::Await(rc(body)?),
            Term::Try(body, arms) => Term::Try(rc(body)?, self.arms(arms)?),
            Term::Provide(layer, body) => Term::Provide(rc(layer)?, rc(body)?),
            Term::Scope(name, body) => Term::Scope(name.clone(), rc(body)?),
            Term::Structural(name, terms) => Term::Structural(name.clone(), self.terms(terms)?),
            _ => return Err("a spread inside an unsupported runtime term".into()),
        })
    }
}
