//! Whether clauses of a contract follow from others, as those of one revision
//! from those of the other. No body has a say in it: one that keeps both
//! contracts does not show that a caller may still rely on the old one.

use std::rc::Rc;

use super::closed::{Closed, Nothing, conjunction, named};
use super::domain::{Context, arguments, holds, meets, promising, prove};
use super::equality::Statement;
use super::term::{LangTypes, Term, TermKind};
use super::{Budgets, ContractFailure, ContractSpec, Ty, Value, Verdict, VerifiedContracts};

/// Whether each of `shown` is `true` for all arguments for which all of
/// `given` are, over the integers as in every contract. The arguments are
/// those of `shown`; one of `given` may be over the first of them alone. A
/// witness meets `given` and makes one of `shown` false.
pub fn follow(
    given: &[Closed],
    shown: &[Closed],
    lang: &LangTypes,
    budgets: Budgets,
) -> Verdict<Vec<Value>> {
    let Some(statement) = statement(given, shown) else {
        return Verdict::Proved;
    };
    let Statement { spec, body, data } = &statement;
    let context = Context {
        data,
        program: &Nothing,
        verified: &VerifiedContracts::new(),
        lang,
        budgets,
    };
    Verdict::of(prove(spec, body, context), |found| {
        let input = arguments(spec, found, context)?;
        let all = shown.iter().map(|clause| clause.over(&spec.params));
        let broken = TermKind::Not(Rc::new(conjunction(all, spec.contract_span)));
        let broken = Term::new(broken, spec.contract_span);
        (meets(spec, &input, context) && holds(spec, &input, broken, context)).then_some(input)
    })
}

/// Whether the independent checker accepts that reading the clauses that `spec`
/// requires never fails for arguments that meet `given`. The arguments are
/// those of `spec`, as in [`follow`].
pub fn assume(
    spec: &ContractSpec,
    given: &[Closed],
    context: Context,
) -> Result<(), ContractFailure> {
    let mut data = context.data.clone();
    for closed in given {
        data.extend(&closed.data);
    }
    let given = (given.iter()).map(|clause| (clause.over(&spec.params), clause.body.span));
    let checked = ContractSpec {
        requires: given.chain(spec.requires.iter().cloned()).collect(),
        ..promising(spec, [])
    };
    let body = Term::new(TermKind::BoolLit(true), spec.contract_span);
    let data = &data;
    prove(&checked, &body, Context { data, ..context })
}

/// The implication as the contract of a function that computes nothing, or
/// `None` when there is nothing to show.
pub(super) fn statement(given: &[Closed], shown: &[Closed]) -> Option<Statement> {
    let first = shown.first()?;
    let span = first.body.span;
    let params = named(&first.params);
    let mut data = first.data.clone();
    for closed in given.iter().chain(shown) {
        data.extend(&closed.data);
    }
    let bare = ContractSpec {
        module: String::new(),
        name: String::new(),
        decl_span: span,
        contract_span: span,
        params,
        result_ty: Ty::Bool,
        requires: Vec::new(),
        ensures: Vec::new(),
    };
    let over = |clause: &Closed| clause.over(&bare.params);
    let requires = given.iter().map(|clause| (over(clause), clause.body.span));
    let spec = ContractSpec {
        requires: requires.collect(),
        ..promising(&bare, shown.iter().map(over))
    };
    let body = Term::new(TermKind::BoolLit(true), span);
    Some(Statement { spec, body, data })
}
