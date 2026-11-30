//! Closed record spread elaboration into the existing certified core.

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use crate::check::Checker;
use crate::check::trace::{Trace, key};
use crate::generate::Program;
use crate::subst;
use crate::syntax::{Arm, Name, Term};
use crate::types::{Fields, Scheme, Type, Var};

use super::Unsupported;

pub(super) fn elaborate(
    program: &Program,
    trace: &Trace,
    checker: &mut Checker<'_>,
) -> Result<Program, Unsupported> {
    let mut elaborator = Elaborator {
        trace,
        next: 0,
        checker,
        metas: HashMap::new(),
    };
    Ok(Program {
        scheme: program.scheme.clone(),
        term: elaborator.term(&program.term)?,
    })
}

struct Elaborator<'a, 'decls> {
    trace: &'a Trace,
    checker: &'a mut Checker<'decls>,
    metas: HashMap<u32, Var>,
    next: usize,
}

impl Elaborator<'_, '_> {
    fn fields(&mut self, term: &Term) -> Result<(Type, Fields), Unsupported> {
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
        let ty = self
            .checker
            .import_traced_type(&ty, &mut self.metas, &node.region_metas);
        let mut bare = &ty;
        while let Type::Captured(inner, _) | Type::Bounded(inner, _) = bare {
            bare = inner;
        }
        match bare {
            Type::Record(fields) if fields.tail.is_none() => Ok((ty.clone(), fields.clone())),
            _ => Err("a spread of an open or non-record type".into()),
        }
    }

    fn fresh(&mut self, operand: &Term) -> Name {
        let free = subst::free_vars(operand);
        loop {
            let n = self.next;
            self.next += 1;
            let name = Name::from(format!("$cert_spread_{n}"));
            if !free.contains(&name) {
                return name;
            }
        }
    }

    fn overlay(&mut self, original: &Term, left: &Term, right: &Term) -> Result<Term, Unsupported> {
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

    fn terms(&mut self, terms: &[Term]) -> Result<Rc<[Term]>, Unsupported> {
        terms.iter().map(|term| self.term(term)).collect()
    }

    fn arms(&mut self, arms: &[Arm]) -> Result<Rc<[Arm]>, Unsupported> {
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

    fn binding_scheme(&mut self, written: Option<&Rc<Scheme>>, value: &Term) -> Option<Rc<Scheme>> {
        if let Some(scheme) = written {
            return Some(scheme.clone());
        }
        let node = self.trace.get(&key(value))?;
        let scheme = node.scheme.as_ref()?;
        if scheme.vars.is_empty() && scheme.overlays.is_empty() {
            return None;
        }
        // Keep the original generalization boundary around the typed operands.
        let Type::Forall(scheme) = self.checker.import_traced_type(
            &Type::Forall(Rc::new(scheme.clone())),
            &mut self.metas,
            &node.region_metas,
        ) else {
            unreachable!("scheme import preserves forall")
        };
        Some(scheme)
    }

    fn rc(&mut self, term: &Term) -> Result<Rc<Term>, Unsupported> {
        self.term(term).map(Rc::new)
    }

    fn term(&mut self, term: &Term) -> Result<Term, Unsupported> {
        if !subst::any(term, &|term| matches!(term, Term::Overlay(..))) {
            return Ok(term.clone());
        }
        Ok(match term {
            Term::Overlay(left, right) => self.overlay(term, left, right)?,
            Term::Lam(name, body) => Term::Lam(name.clone(), self.rc(body)?),
            Term::App(f, a) => Term::App(self.rc(f)?, self.rc(a)?),
            Term::Let(name, sig, value, body) => {
                let scheme = self.binding_scheme(sig.as_ref(), value);
                Term::Let(name.clone(), scheme, self.rc(value)?, self.rc(body)?)
            }
            Term::LetRec(name, sig, value, body) => {
                let scheme = self.binding_scheme(sig.as_ref(), value);
                Term::LetRec(name.clone(), scheme, self.rc(value)?, self.rc(body)?)
            }
            Term::Match(value, arms) => Term::Match(self.rc(value)?, self.arms(arms)?),
            Term::Tuple(terms) => Term::Tuple(self.terms(terms)?),
            Term::List(terms) => Term::List(self.terms(terms)?),
            Term::Record(fields) => Term::Record(
                fields
                    .iter()
                    .map(|(label, value)| Ok((label.clone(), self.term(value)?)))
                    .collect::<Result<_, Unsupported>>()?,
            ),
            Term::Field(value, label) => Term::Field(self.rc(value)?, label.clone()),
            Term::Update(value, label, next) => {
                Term::Update(self.rc(value)?, label.clone(), self.rc(next)?)
            }
            Term::Task(body) => Term::Task(self.rc(body)?),
            Term::Await(body) => Term::Await(self.rc(body)?),
            Term::Try(body, arms) => Term::Try(self.rc(body)?, self.arms(arms)?),
            Term::Provide(layer, body) => Term::Provide(self.rc(layer)?, self.rc(body)?),
            Term::Scope(name, body) => Term::Scope(name.clone(), self.rc(body)?),
            Term::Structural(name, terms) => Term::Structural(name.clone(), self.terms(terms)?),
            _ => return Err("a spread inside an unsupported runtime term".into()),
        })
    }
}
