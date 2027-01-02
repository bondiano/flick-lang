//! A function of one revision as a term that names no definition, so that it
//! can stand in one statement with that of another revision. Neither is then
//! read with a definition, or a data type, that only shares its name.

use std::collections::BTreeSet;
use std::rc::Rc;

use flick_ir::{Expr, InstanceInfo, Item};

use crate::logic::{Ctor, Data, Def, Program, Ty};
use crate::source::Span;

use super::defs::AdmittedV2;
use super::eval::evaluate;
use super::state::{MAX_STEPS, admit_contract};
use super::term::{Arm, LangTypes, Pat, Term, TermKind};
use super::{ContractFailure, ContractSpec, Value, VerifiedContracts};

/// Its type parameters are `Int`: the domain has no operation on a value of
/// one, so two functions that agree on every `Int` there agree at every type.
#[derive(Debug, Clone)]
pub struct Closed {
    pub(super) params: Vec<(Rc<str>, Ty)>,
    pub(super) result: Ty,
    pub(super) body: Term,
    pub(super) data: Data,
}

impl Closed {
    /// `body` over the parameters of `spec`, whose clauses are not read, with
    /// `defs` put in place of their names. `data` has the types of all of them.
    /// Those that are not in the type of the function are of `revision` alone.
    pub fn new(
        spec: &ContractSpec,
        body: &Term,
        defs: &AdmittedV2,
        data: &Data,
        revision: &str,
        lang: &LangTypes,
    ) -> Result<Self, ContractFailure> {
        let mut shared = BTreeSet::new();
        for ty in spec
            .params
            .iter()
            .map(|(_, ty)| ty)
            .chain([&spec.result_ty])
        {
            reach(ty, data, &mut shared);
        }
        let mut closing = Closing {
            apart: Apart {
                shared,
                data,
                revision,
            },
            defs: Vec::new(),
            size: 0,
        };
        for (def, body) in defs.defs() {
            closing.size = 0;
            let body = closing.term(body);
            closing.defs.push((def.clone(), body, closing.size));
        }
        closing.size = 0;
        let body = closing.term(body);
        // every node takes a step of who reads it
        if closing.size > MAX_STEPS {
            let span = spec.decl_span;
            return Err(ContractFailure::Exhausted { span });
        }
        let params = spec.params.iter();
        let closed = Self {
            params: params
                .map(|(name, ty)| (name.clone(), ground(ty)))
                .collect(),
            result: ground(&spec.result_ty),
            body,
            data: closing.apart.data(),
        };
        let bare = ContractSpec {
            params: closed.params.clone(),
            result_ty: closed.result.clone(),
            requires: Vec::new(),
            ensures: Vec::new(),
            ..spec.clone()
        };
        let none = VerifiedContracts::new();
        admit_contract(&bare, &closed.body, &closed.data, &Nothing, &none, lang)?;
        Ok(closed)
    }

    /// Its body over `params`, which take the place of its own by position. It
    /// may have fewer than there are.
    pub(super) fn over(&self, params: &[(Rc<str>, Ty)]) -> Term {
        let body = self.body.clone();
        let params = params.get(..self.params.len()).unwrap_or(params);
        if self.params == params {
            return body;
        }
        let at = |kind| Term::new(kind, self.body.span);
        // applied, and not bound one by one: the names may have changed places
        let function = (self.params.iter().rev()).fold(body, |body, (name, _)| {
            at(TermKind::Lam(name.clone(), Rc::new(body)))
        });
        params.iter().fold(function, |function, (name, _)| {
            at(TermKind::App {
                func: Rc::new(function),
                arg: Rc::new(at(TermKind::Var(name.clone()))),
                arg_first: false,
            })
        })
    }

    /// What it computes from the arguments `input`: evaluated, not proved.
    pub fn at(&self, input: &[Value], lang: &LangTypes) -> Result<Value, ContractFailure> {
        let span = self.body.span;
        let names = self.params.iter().map(|(name, _)| name);
        let bound = bind(names, input, self.body.clone(), span);
        bound.map_or(Err(ContractFailure::Exhausted { span }), |term| {
            evaluate(&term, &self.data, lang)
        })
    }
}

/// `params` with a name for each: one that a revision does not name may have a
/// name in the other.
pub(super) fn named(params: &[(Rc<str>, Ty)]) -> Vec<(Rc<str>, Ty)> {
    let name = |(at, (name, ty)): (usize, &(Rc<str>, Ty))| {
        let unused = name.starts_with("$unused");
        let name = if unused { nameless(at) } else { name.clone() };
        (name, ty.clone())
    };
    params.iter().enumerate().map(name).collect()
}

/// A name for the parameter at `at` that no source can write.
pub fn nameless(at: usize) -> Rc<str> {
    format!("_{at}").into()
}

/// Whether all of `clauses` are `true`, each read only after those before it.
pub(super) fn conjunction(clauses: impl DoubleEndedIterator<Item = Term>, span: Span) -> Term {
    let at = |kind| Term::new(kind, span);
    (clauses.rev()).fold(at(TermKind::BoolLit(true)), |rest, clause| {
        at(TermKind::And(Rc::new(clause), Rc::new(rest)))
    })
}

/// `body` with each name bound to its value, or `None` if one is not
/// [complete](Value::complete).
pub(super) fn bind<'a>(
    names: impl DoubleEndedIterator<Item = &'a Rc<str>> + ExactSizeIterator,
    values: &[Value],
    body: Term,
    span: Span,
) -> Option<Term> {
    (names.zip(values).rev()).try_fold(body, |body, (name, value)| {
        let value = Rc::new(value.term(span)?);
        let bound = TermKind::Let(name.clone(), value, Rc::new(body));
        Some(Term::new(bound, span))
    })
}

/// The program of terms that name no definition. It declares no data type
/// either: one that is missing in the data of such a term is refused, and never
/// read as that of another revision.
pub(super) struct Nothing;

impl Program for Nothing {
    fn item(&self, _: &str, _: &str) -> Option<&Item> {
        None
    }

    fn instance(&self, _: &str, _: &str) -> Option<(&InstanceInfo, &[(String, Expr)])> {
        None
    }
}

type Key = (String, String);

/// Adds the data types that `ty` has values of.
fn reach(ty: &Ty, data: &Data, found: &mut BTreeSet<Key>) {
    match ty {
        Ty::Data { module, name, args } => {
            for arg in args {
                reach(arg, data, found);
            }
            let key = (module.clone(), name.clone());
            if let Some(declared) = data.get(&key)
                && found.insert(key)
            {
                let fields = declared.constructors.iter().flat_map(|(_, fields)| fields);
                fields.for_each(|field| reach(field, data, found));
            }
        }
        Ty::Fun(from, to) => {
            reach(from, data, found);
            reach(to, data, found);
        }
        Ty::Rigid(_) | Ty::Bool | Ty::Int | Ty::Refused(_) => {}
    }
}

fn ground(ty: &Ty) -> Ty {
    match ty {
        Ty::Rigid(_) => Ty::Int,
        Ty::Data { module, name, args } => Ty::Data {
            module: module.clone(),
            name: name.clone(),
            args: args.iter().map(ground).collect(),
        },
        Ty::Bool | Ty::Int | Ty::Fun(..) | Ty::Refused(_) => ty.clone(),
    }
}

struct Closing<'a> {
    apart: Apart<'a>,
    /// Each with the number of its nodes.
    defs: Vec<(Rc<Def>, Term, u64)>,
    /// The nodes of the terms closed since it was last set.
    size: u64,
}

impl Closing<'_> {
    fn term(&mut self, term: &Term) -> Term {
        self.size = self.size.saturating_add(1);
        let kind = match &term.kind {
            TermKind::Def(def) => {
                let (_, body, size) = (self.defs.iter())
                    .find(|(known, ..)| known == def)
                    .expect("a definition is admitted after those it names");
                self.size = self.size.saturating_add(*size);
                body.kind.clone()
            }
            TermKind::Con(ctor) => TermKind::Con(self.apart.ctor(ctor)),
            TermKind::Match(of, arms) => {
                let of = Rc::new(self.term(of));
                let arms = arms.iter().map(|arm| Arm {
                    pat: self.apart.pat(&arm.pat),
                    body: self.term(&arm.body),
                });
                TermKind::Match(of, arms.collect())
            }
            kind => kind.map(&mut |inner| self.term(inner)),
        };
        Term::new(kind, term.span)
    }
}

/// Gives each data type that is not `shared` a name of its `revision`.
struct Apart<'a> {
    shared: BTreeSet<Key>,
    data: &'a Data,
    revision: &'a str,
}

impl Apart<'_> {
    fn module(&self, module: &str, name: &str) -> String {
        let key = (module.to_owned(), name.to_owned());
        if self.data.get(&key).is_some() && !self.shared.contains(&key) {
            format!("{} {module}", self.revision)
        } else {
            key.0
        }
    }

    fn ctor(&self, ctor: &Ctor) -> Rc<Ctor> {
        Rc::new(Ctor {
            module: self.module(&ctor.module, &ctor.ty),
            ..ctor.clone()
        })
    }

    fn pat(&self, pat: &Pat) -> Pat {
        match pat {
            Pat::Con(ctor, fields) => {
                let fields = fields.iter().map(|field| self.pat(field));
                Pat::Con(self.ctor(ctor), fields.collect())
            }
            Pat::Wild | Pat::Bind(_) | Pat::Int(_) | Pat::Bool(_) | Pat::Unit => pat.clone(),
        }
    }

    fn ty(&self, ty: &Ty) -> Ty {
        match ty {
            Ty::Data { module, name, args } => Ty::Data {
                module: self.module(module, name),
                name: name.clone(),
                args: args.iter().map(|arg| self.ty(arg)).collect(),
            },
            Ty::Fun(from, to) => Ty::Fun(Box::new(self.ty(from)), Box::new(self.ty(to))),
            Ty::Rigid(_) | Ty::Bool | Ty::Int | Ty::Refused(_) => ty.clone(),
        }
    }

    fn data(&self) -> Data {
        let mut data = Data::new();
        for ((module, name), declared) in self.data.iter() {
            let mut declared = declared.clone();
            let fields = declared.constructors.iter_mut().flat_map(|(_, f)| f);
            fields.for_each(|field| *field = self.ty(field));
            data.insert((self.module(module, name), name.clone()), declared);
        }
        data
    }
}
