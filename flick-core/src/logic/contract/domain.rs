//! Whether a contract allows any input at all. Without one everything its
//! function promises holds and says nothing.

use std::rc::Rc;

use crate::logic::{Data, Program, Ty};

use super::closed::{bind, conjunction};
use super::eval::display_param_name;
use super::term::{LangTypes, Term, TermKind};
use super::{
    Budgets, ContractFailure, ContractSpec, Counterexample, Value, VerifiedContracts,
    prove_contract_with_budgets,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Domain {
    /// An argument for each parameter with which every `require` clause is
    /// `true`: the independent checker accepted it.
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
pub fn meets(spec: &ContractSpec, input: &[Value], context: Context) -> bool {
    let clauses = spec.requires.iter().map(|(clause, _)| clause.clone());
    let all = conjunction(clauses, spec.contract_span);
    holds(spec, input, all, context)
}

/// The same of `clause`, over the parameters of `spec`. It is read as a clause
/// of a contract: over the integers, where a function that it calls may not
/// compute.
pub(super) fn holds(spec: &ContractSpec, input: &[Value], clause: Term, context: Context) -> bool {
    let names = spec.params.iter().map(|(name, _)| name);
    bind(names, input, clause, spec.contract_span).is_some_and(|clause| {
        let closed = ContractSpec {
            params: Vec::new(),
            requires: Vec::new(),
            ..promising(spec, [clause])
        };
        let body = Term::new(TermKind::BoolLit(true), spec.contract_span);
        prove(&closed, &body, context).is_ok()
    })
}

/// The arguments of a solver's assignment, which leaves out what no clause
/// depends on.
pub(super) fn arguments(
    spec: &ContractSpec,
    found: &Counterexample,
    context: Context,
) -> Option<Vec<Value>> {
    let argument = |(name, ty): &(Rc<str>, Ty)| {
        let shown = display_param_name(name);
        let known = found.bindings.iter().find(|(name, _)| shown == Some(name));
        let value = known.map_or(&Value::Any, |(_, value)| value);
        value.complete(ty, context.data, context.lang)
    };
    spec.params.iter().map(argument).collect()
}

/// `spec` of a function that returns a `Bool` and promises that it is `true`.
pub(super) fn promising_true(spec: &ContractSpec) -> ContractSpec {
    let itself = Term::new(TermKind::Var(RESULT.into()), spec.contract_span);
    promising(spec, [itself])
}

/// `spec` of a function that returns a `Bool` and promises `clauses`, which are
/// over its parameters.
pub(super) fn promising(
    spec: &ContractSpec,
    clauses: impl IntoIterator<Item = Term>,
) -> ContractSpec {
    let promise = |clause: Term| {
        let span = clause.span;
        let promise = TermKind::Lam(RESULT.into(), Rc::new(clause));
        (Term::new(promise, span), span)
    };
    ContractSpec {
        result_ty: Ty::Bool,
        ensures: clauses.into_iter().map(promise).collect(),
        ..spec.clone()
    }
}

const RESULT: &str = "$result";

/// Whether the independent checker accepts that `body` keeps `spec`.
pub fn prove(spec: &ContractSpec, body: &Term, context: Context) -> Result<(), ContractFailure> {
    let Context {
        data,
        program,
        verified,
        lang,
        budgets,
    } = context;
    let proof = prove_contract_with_budgets(spec, body, data, program, verified, lang, budgets);
    #[cfg(all(test, feature = "native-project"))]
    super::asked::keep(spec, body, data, &proof);
    proof.map(|_| ())
}
