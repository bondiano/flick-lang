//! Concrete counterexamples from Omega models.

use crate::logic::Ty;

use super::super::state::{BoolFormula, PathState, SymId, SymVal, lin_var};
use super::super::{Counterexample, Value};

/// Reads a real Omega model as parameter bindings in declaration order,
/// stripping lowering suffixes (`x$1` -> `x`) and including any relevant call
/// result witnesses.
pub(super) fn format_counterexample(
    state: &PathState,
    model: &[i128],
    bool_override: Option<(SymId, bool)>,
) -> Counterexample {
    let mut bindings = Vec::new();
    for (raw_name, val) in &state.param_vals {
        let Some(name) = display_param_name(raw_name) else {
            continue;
        };
        let value = value(val, state, model, bool_override);
        if value != Value::Any {
            bindings.push((name.to_owned(), value));
        }
    }
    for (label, var) in &state.call_results {
        if let Some(val) = lin_var(*var).eval(model) {
            bindings.push((label.clone(), Value::Int(val)));
        }
    }
    Counterexample { bindings }
}

pub(in crate::logic::contract) fn display_param_name(raw: &str) -> Option<&str> {
    if raw.starts_with("$unused") {
        return None;
    }
    if let Some((base, suffix)) = raw.rsplit_once('$')
        && !base.is_empty()
        && !suffix.is_empty()
        && suffix.chars().all(|c| c.is_ascii_digit())
    {
        return Some(base);
    }
    Some(raw)
}

/// What `model` says of `val`: [`Value::Any`] where it says nothing.
pub(super) fn value(
    val: &SymVal,
    state: &PathState,
    model: &[i128],
    bool_override: Option<(SymId, bool)>,
) -> Value {
    match state.whnf(val.clone()) {
        SymVal::Int(lin) => lin.eval(model).map_or(Value::Any, Value::Int),
        SymVal::Bool(b) => Value::Bool(b),
        SymVal::BoolExpr(BoolFormula::Atom(id)) | SymVal::Sym(id, Ty::Bool) => {
            let b = bool_override
                .filter(|(oid, _)| *oid == id)
                .map(|(_, b)| b)
                .or_else(|| state.bool_fact(id))
                .unwrap_or(false);
            Value::Bool(b)
        }
        SymVal::Unit => Value::Unit,
        SymVal::Con(ctor, fields) => {
            let field = |f| value(f, state, model, bool_override);
            Value::Con((*ctor).clone(), fields.iter().map(field).collect())
        }
        _ => Value::Any,
    }
}
