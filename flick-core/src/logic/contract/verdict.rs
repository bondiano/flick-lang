//! What an obligation of a comparison comes to, and whether a function meets
//! its own contract, which every other one rests on.

use crate::logic::Refused;

use super::closed::Closed;
use super::domain::{Context, arguments, meets};
use super::{ContractFailure, ContractSpec, Counterexample, Value};

/// What is known of a statement about a revision or two, with a witness `W`
/// that it is false.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict<W> {
    /// The independent checker accepted a certificate.
    Proved,
    /// Evaluating the functions confirmed the witness.
    Refuted(W),
    /// There is no certificate and no confirmed witness: it may be true.
    Unproved,
    Refused(Refused),
    Exhausted,
    /// The checker rejected a certificate: a fault of the prover.
    Invalid(String),
}

impl<W> Verdict<W> {
    /// Of a proof that came to `result`. The assignment a failed one names is
    /// a witness only if `confirm` finds that it is.
    pub fn of(
        result: Result<(), ContractFailure>,
        confirm: impl FnOnce(&Counterexample) -> Option<W>,
    ) -> Self {
        match result {
            Ok(()) => Self::Proved,
            Err(ContractFailure::Refused(refused)) => Self::Refused(refused),
            Err(ContractFailure::Exhausted { .. }) => Self::Exhausted,
            Err(ContractFailure::Invalid { why, .. }) => Self::Invalid(why),
            Err(
                ContractFailure::Postcondition { counterexample, .. }
                | ContractFailure::Precondition { counterexample, .. }
                | ContractFailure::Overflow { counterexample, .. },
            ) => (counterexample.as_ref())
                .and_then(confirm)
                .map_or(Self::Unproved, Self::Refuted),
        }
    }
}

/// Arguments that the contract of a function allows and with which it does
/// not do what the contract says.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Breach {
    pub input: Vec<Value>,
    /// What it returns and did not promise, or `None` when an `Int` leaves
    /// its range on the way.
    pub value: Option<Value>,
}

/// What the assignment of a proof that failed comes to for a function with the
/// contract `spec`: `ensures` are its clauses over the parameters and the
/// result.
//
// shortcut: a call outside the contract of the function it calls has no
// witness, so it leaves the verdict open; evaluate the clauses at each call
// once a report has to show it.
pub fn breach(
    spec: &ContractSpec,
    found: &Counterexample,
    body: &Closed,
    ensures: &[Closed],
    context: Context,
) -> Option<Breach> {
    let input = arguments(spec, found, context)?;
    if !meets(spec, &input, context) {
        return None;
    }
    let value = match body.at(&input, context.lang) {
        Err(ContractFailure::Overflow { .. }) => return Some(Breach { input, value: None }),
        value => value.ok()?,
    };
    let given: Vec<Value> = input.iter().chain([&value]).cloned().collect();
    let broken = |clause: &Closed| clause.at(&given, context.lang) == Ok(Value::Bool(false));
    ensures.iter().any(broken).then_some(Breach {
        input,
        value: Some(value),
    })
}
