//! Whether a contract allows any input at all. Without one everything its
//! function promises holds and says nothing.

use std::rc::Rc;

use crate::logic::{Data, Program, Ty};

use super::eval::display_param_name;
use super::term::{LangTypes, Term, TermKind};
use super::{
    Budgets, ContractFailure, ContractSpec, Counterexample, Value, VerifiedContracts,
    prove_contract_with_budgets,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Domain {
    /// An argument for each parameter with which every `require` clause is
    /// `true`, also when its arithmetic has to stay within `Int`: the
    /// independent checker accepted it.
    Inhabited(Vec<Value>),
    /// The independent checker accepted that no input meets the clauses.
    Empty,
    /// Neither was found.
    Unknown,
}

/// What a contract is checked against.
#[derive(Clone, Copy)]
pub struct Context<'a> {
    pub data: &'a Data,
    pub program: &'a dyn Program,
    pub verified: &'a VerifiedContracts,
    pub lang: &'a LangTypes,
    pub budgets: Budgets,
}

/// Whether some input meets the `require` clauses of `spec`. A clause outside
/// the domain or a budget that ran out is a failure and never says that none does.
pub fn domain(spec: &ContractSpec, context: Context) -> Result<Domain, ContractFailure> {
    // a function that never keeps its promise meets a contract without inputs
    let never = Term::new(TermKind::BoolLit(false), spec.contract_span);
    let found = match prove(&promising_true(spec), &never, context) {
        Ok(()) => return Ok(Domain::Empty),
        Err(ContractFailure::Postcondition { counterexample, .. }) => counterexample,
        Err(failure) => return Err(failure),
    };
    let input = found.and_then(|found| arguments(spec, &found, context));
    Ok(input
        .filter(|input| meets(spec, input, context))
        .map_or(Domain::Unknown, Domain::Inhabited))
}

/// Whether the independent checker accepts that every `require` clause is
/// `true` for the arguments `input`.
pub(super) fn meets(spec: &ContractSpec, input: &[Value], context: Context) -> bool {
    let at = |kind| Term::new(kind, spec.contract_span);
    let clauses = (spec.requires.iter().rev()).fold(at(TermKind::BoolLit(true)), |rest, clause| {
        at(TermKind::And(Rc::new(clause.0.clone()), Rc::new(rest)))
    });
    let bound =
        (spec.params.iter().zip(input).rev()).try_fold(clauses, |body, ((name, _), value)| {
            let value = value.term(spec.contract_span)?;
            Some(at(TermKind::Let(
                name.clone(),
                Rc::new(value),
                Rc::new(body),
            )))
        });
    let closed = ContractSpec {
        params: Vec::new(),
        requires: Vec::new(),
        ..promising_true(spec)
    };
    bound.is_some_and(|body| prove(&closed, &body, context).is_ok())
}

/// The arguments of a solver's assignment, which leaves out what no clause
/// depends on.
fn arguments(spec: &ContractSpec, found: &Counterexample, context: Context) -> Option<Vec<Value>> {
    let argument = |(name, ty): &(Rc<str>, Ty)| {
        let shown = display_param_name(name);
        let known = found.bindings.iter().find(|(name, _)| shown == Some(name));
        let value = known.map_or(&Value::Any, |(_, value)| value);
        value.complete(ty, context.data, context.lang)
    };
    spec.params.iter().map(argument).collect()
}

/// `spec` of a function that returns a `Bool` and promises that it is `true`.
fn promising_true(spec: &ContractSpec) -> ContractSpec {
    let at = |kind| Term::new(kind, spec.contract_span);
    let result: Rc<str> = "$result".into();
    let itself = at(TermKind::Var(result.clone()));
    let promise = at(TermKind::Lam(result, Rc::new(itself)));
    ContractSpec {
        result_ty: Ty::Bool,
        ensures: vec![(promise, spec.contract_span)],
        ..spec.clone()
    }
}

fn prove(spec: &ContractSpec, body: &Term, context: Context) -> Result<(), ContractFailure> {
    let Context {
        data,
        program,
        verified,
        lang,
        budgets,
    } = context;
    prove_contract_with_budgets(spec, body, data, program, verified, lang, budgets).map(|_| ())
}
