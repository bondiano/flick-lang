//! Whether two revisions of a function give the same value for the same
//! arguments. It is one statement about both bodies: that each keeps a
//! contract does not say that they agree.

use std::rc::Rc;

use crate::logic::term::tuple;
use crate::logic::{Ctor, Data, Refused, TUPLES, Ty};
use crate::source::Span;

use super::closed::{Closed, Nothing};
use super::domain::{Context, arguments, meets, promising_true, prove};
use super::term::{Arm, IntCmpOp, LangTypes, Pat, Term, TermKind};
use super::{Budgets, ContractFailure, ContractSpec, Counterexample, Value, VerifiedContracts};

/// What is known of a statement about two revisions, with a witness `W` that
/// it is false.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict<W> {
    /// The independent checker accepted a certificate.
    Proved,
    /// Evaluating both revisions confirmed the witness.
    Refuted(W),
    /// There is no certificate and no confirmed witness: it may be true.
    Unproved,
    Refused(Refused),
    Exhausted,
    /// The checker rejected a certificate: a fault of the prover.
    Invalid(String),
}

/// Arguments for which the revisions differ.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Difference {
    pub input: Vec<Value>,
    pub baseline: Value,
    /// `None` when an `Int` leaves its range on the way.
    pub candidate: Option<Value>,
}

/// Whether `new` gives the value of `old` for all arguments that meet
/// `assumed`: closed clauses over the parameters of `old`, which the engine
/// reads as it does a `require`. Both have the same type.
pub fn same_value(
    old: &Closed,
    new: &Closed,
    assumed: Vec<(Term, Span)>,
    lang: &LangTypes,
    budgets: Budgets,
) -> Verdict<Difference> {
    let Some(Statement { spec, body, data }) = statement(old, new, assumed, lang) else {
        return Verdict::Unproved;
    };
    let context = Context {
        data: &data,
        program: &Nothing,
        verified: &VerifiedContracts::new(),
        lang,
        budgets,
    };
    let found = match prove(&spec, &body, context) {
        Ok(()) => return Verdict::Proved,
        Err(ContractFailure::Refused(refused)) => return Verdict::Refused(refused),
        Err(ContractFailure::Exhausted { .. }) => return Verdict::Exhausted,
        Err(ContractFailure::Invalid { why, .. }) => return Verdict::Invalid(why),
        Err(
            ContractFailure::Postcondition { counterexample, .. }
            | ContractFailure::Precondition { counterexample, .. }
            | ContractFailure::Overflow { counterexample, .. },
        ) => counterexample,
    };
    found
        .and_then(|found| difference(old, new, &spec, &found, context))
        .map_or(Verdict::Unproved, Verdict::Refuted)
}

/// That two functions agree, as a contract that a function which compares
/// them has to keep.
pub(super) struct Statement {
    pub spec: ContractSpec,
    pub body: Term,
    pub data: Data,
}

/// `None` when their type has no equality in the domain.
pub(super) fn statement(
    old: &Closed,
    new: &Closed,
    assumed: Vec<(Term, Span)>,
    lang: &LangTypes,
) -> Option<Statement> {
    debug_assert!(old.result == new.result, "the revisions differ in type");
    let span = new.body.span;
    let mut data = new.data.clone();
    data.extend(&old.data);
    // a parameter without a name in one revision may have one in the other
    let named = |(at, (name, ty)): (usize, &(Rc<str>, Ty))| {
        let unused = name.starts_with("$unused");
        let name = if unused {
            format!("_{at}").into()
        } else {
            name.clone()
        };
        (name, ty.clone())
    };
    let spec = promising_true(&ContractSpec {
        module: String::new(),
        name: String::new(),
        decl_span: span,
        contract_span: span,
        params: old.params.iter().enumerate().map(named).collect(),
        result_ty: Ty::Bool,
        requires: assumed,
        ensures: Vec::new(),
    });
    let equal = Equal {
        data: &data,
        lang,
        span,
    };
    let body = equal.of(&old.result, old.body.clone(), applied(new, &spec.params))?;
    Some(Statement { spec, body, data })
}

/// What a solver's assignment comes to when both revisions are evaluated.
fn difference(
    old: &Closed,
    new: &Closed,
    spec: &ContractSpec,
    found: &Counterexample,
    context: Context,
) -> Option<Difference> {
    let input = arguments(spec, found, context)?;
    if !meets(spec, &input, context) {
        return None;
    }
    let baseline = old.at(&input, context.lang).ok()?;
    let candidate = match new.at(&input, context.lang) {
        Ok(value) => Some(value),
        Err(ContractFailure::Overflow { .. }) => None,
        Err(_) => return None,
    };
    (candidate.as_ref() != Some(&baseline)).then_some(Difference {
        input,
        baseline,
        candidate,
    })
}

/// The body of `new` over the parameters `params`.
fn applied(new: &Closed, params: &[(Rc<str>, Ty)]) -> Term {
    let body = new.body.clone();
    if new
        .params
        .iter()
        .zip(params)
        .all(|(own, given)| own == given)
    {
        return body;
    }
    let at = |kind| Term::new(kind, new.body.span);
    // applied, and not bound one by one: the names may have changed places
    let function = (new.params.iter().rev()).fold(body, |body, (name, _)| {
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

/// Equality of values as a term. No `Eq` instance has a say in it.
struct Equal<'a> {
    data: &'a Data,
    lang: &'a LangTypes,
    span: Span,
}

impl Equal<'_> {
    fn at(&self, kind: TermKind) -> Term {
        Term::new(kind, self.span)
    }

    fn var(&self, name: &str) -> Term {
        self.at(TermKind::Var(name.into()))
    }

    /// `old == new`, with each evaluated once, or `None` for a type that has
    /// no equality in the domain.
    fn of(&self, ty: &Ty, old: Term, new: Term) -> Option<Term> {
        if matches!(ty, Ty::Int | Ty::Bool) {
            return self.values(ty, old, new, 0);
        }
        let equal = self.values(ty, self.var("$old"), self.var("$new"), 0)?;
        let bind = |name: &str, value, body| {
            self.at(TermKind::Let(name.into(), Rc::new(value), Rc::new(body)))
        };
        Some(bind("$old", old, bind("$new", new, equal)))
    }

    /// `depth` keeps the names of the fields of one constructor apart from
    /// those of the constructor it is in.
    fn values(&self, ty: &Ty, old: Term, new: Term, depth: usize) -> Option<Term> {
        let (old, new) = (Rc::new(old), Rc::new(new));
        let (module, name, args) = match ty {
            Ty::Int => return Some(self.at(TermKind::IntCmp(IntCmpOp::Eq, old, new))),
            Ty::Bool => {
                return Some(self.at(TermKind::BoolEq {
                    eq: true,
                    lhs: old,
                    rhs: new,
                }));
            }
            Ty::Data { module, name, .. } if self.lang.is_unit(module, name) => {
                return Some(self.at(TermKind::BoolLit(true)));
            }
            Ty::Data { module, name, args } => (module, name, args),
            Ty::Rigid(_) | Ty::Fun(..) | Ty::Refused(_) => return None,
        };
        let constructors: Vec<(Rc<Ctor>, Vec<Ty>)> = if module == TUPLES {
            vec![(tuple(args.len()), args.clone())]
        } else {
            let declared = self.data.get(&(module.clone(), name.clone()))?;
            let constructor = |(constructor, fields): &(String, Vec<Ty>)| {
                let ctor = Ctor {
                    module: module.clone(),
                    ty: name.clone(),
                    name: constructor.clone(),
                    arity: fields.len(),
                };
                let fields = fields.iter();
                let fields = fields.map(|field| field.instantiate(&declared.params, args));
                (Rc::new(ctor), fields.collect())
            };
            declared.constructors.iter().map(constructor).collect()
        };
        let several = constructors.len() > 1;
        let arms = constructors.into_iter().map(|(ctor, fields)| {
            let field = |side: &str, at: usize| format!("${side}{depth}_{at}");
            let pat = |side: &str| {
                let names = (0..fields.len()).map(|at| Pat::Bind(field(side, at).into()));
                Pat::Con(ctor.clone(), names.collect())
            };
            let equal = |(at, ty): (usize, &Ty)| {
                let (old, new) = (field("old", at), field("new", at));
                self.values(ty, self.var(&old), self.var(&new), depth + 1)
            };
            let each: Option<Vec<Term>> = fields.iter().enumerate().map(equal).collect();
            let all = (each?.into_iter())
                .rev()
                .reduce(|rest, one| self.at(TermKind::And(Rc::new(one), Rc::new(rest))))
                .unwrap_or_else(|| self.at(TermKind::BoolLit(true)));
            let mut arms = vec![Arm {
                pat: pat("new"),
                body: all,
            }];
            if several {
                arms.push(Arm {
                    pat: Pat::Wild,
                    body: self.at(TermKind::BoolLit(false)),
                });
            }
            Some(Arm {
                pat: pat("old"),
                body: self.at(TermKind::Match(new.clone(), arms.into())),
            })
        });
        let arms: Option<Rc<[Arm]>> = arms.collect();
        Some(self.at(TermKind::Match(old, arms?)))
    }
}
