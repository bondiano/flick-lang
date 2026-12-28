//! The conversion evidence of `same_type A B` over computed types. The
//! checker keeps both sides as written and gives the kernel three things:
//! the equations of the `type let`s their reduction runs, each with a digest
//! of its body; the aliases the checker sees through;
//! and the trace of its own reduction. The kernel reduces both sides again
//! with its own reducer (`reduce`), over those equations alone. It accepts
//! `refl` only when its steps are the evidence's steps, one for one, and
//! the two normal forms are the same type. A changed equation, branch,
//! operation or primitive in the evidence is no certificate. A reduction
//! that stops outside a primitive's domain is outside the domain, one that
//! runs out of budget proves nothing, and two calls that wait are the same
//! only when they are the same call.

#[cfg(test)]
#[path = "conversion/induction.rs"]
mod induction;
#[path = "conversion/reduce.rs"]
mod reduce;
#[path = "conversion/rows.rs"]
mod rows;
#[path = "conversion/text.rs"]
mod text;
#[path = "conversion/values.rs"]
mod values;

use std::fmt;
use std::sync::Arc;

use flick_ir::Lang;

use super::{Failure, Refused};
use crate::source::Span;
use crate::types::{Body, Index, Op, Type};
use reduce::{Kernel, Stop};

/// What a `same_type` goal over computed types gives the kernel.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Conversion {
    /// The two sides as written, not reduced.
    pub sides: [Type; 2],
    /// The two sides shown as written, for messages.
    pub shown: [String; 2],
    pub equations: Vec<Equation>,
    pub aliases: Vec<Alias>,
    /// The checker's reduction of each side, step by step.
    pub trace: [Vec<Step>; 2],
}

/// The checked body of a `type let`, by its module and name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Equation {
    pub module: String,
    pub name: String,
    pub body: Arc<Body>,
    /// The [`digest`] of the body the checker reduced with.
    pub digest: String,
}

/// An alias the checker sees through, which the kernel unfolds too.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Alias {
    pub module: String,
    pub name: String,
    pub params: Vec<String>,
    pub body: Type,
}

/// One step of a reduction, in the order it is taken.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Step {
    /// A call of a `type let` runs its equation.
    Call { module: String, name: String },
    /// A `match` takes its arm of this place.
    Arm(usize),
    /// An `if` takes its `then` branch, or its `else` one.
    Branch(bool),
    /// An operator gives this value.
    Op(Op, Type),
    /// An operation of the core library gives this value.
    Prim(Lang, Type),
}

impl fmt::Display for Step {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Step::Call { module, name } => write!(f, "a call of `{module}.{name}`"),
            Step::Arm(i) => write!(f, "arm {} of a `match`", i + 1),
            Step::Branch(yes) => write!(
                f,
                "the `{}` branch of an `if`",
                if *yes { "then" } else { "else" }
            ),
            Step::Op(op, value) => write!(f, "`{op:?}` giving {value:?}"),
            Step::Prim(lang, value) => write!(f, "`{lang:?}` giving {value:?}"),
        }
    }
}

/// The digest of a checked body: equal digests are equal bodies.
#[must_use]
pub fn digest(body: &Body) -> String {
    let text = format!("{:?}", (&body.params, &body.term));
    let hash = text.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
    });
    format!("{hash:016x}")
}

/// Whether `refl` proves the two sides of `conversion` the same type.
pub(super) fn check(conversion: &Conversion, span: Span) -> Result<(), Failure> {
    let invalid = |why: String| Failure::Invalid { span, why };
    for equation in &conversion.equations {
        if digest(&equation.body) != equation.digest {
            return Err(invalid(format!(
                "the equation of `{}.{}` is not the one its digest names",
                equation.module, equation.name
            )));
        }
    }
    let mut kernel = Kernel::new(
        (conversion.equations.iter()).map(|e| (e.module.as_str(), e.name.as_str(), &*e.body)),
        (conversion.aliases.iter()).map(|a| {
            (
                a.module.as_str(),
                a.name.as_str(),
                a.params.as_slice(),
                &a.body,
            )
        }),
        span.file,
    );
    let mut normal = Vec::with_capacity(2);
    for (side, evidence) in conversion.sides.iter().zip(&conversion.trace) {
        kernel.trace.clear();
        let reduced = match kernel.normal(side) {
            Ok(reduced) => reduced,
            Err(Stop::Stuck) => side.clone(),
            Err(Stop::Budget | Stop::Limit(_)) => return Err(Failure::Exhausted { span }),
            Err(Stop::Domain(why) | Stop::Outside(why)) => {
                return Err(Failure::Refused(Refused { span, why }));
            }
        };
        if let Some(at) = (0..kernel.trace.len().max(evidence.len()))
            .find(|&i| kernel.trace.get(i) != evidence.get(i))
        {
            let show = |step: Option<&Step>| {
                step.map_or_else(|| "no step".to_owned(), ToString::to_string)
            };
            return Err(invalid(format!(
                "the conversion evidence disagrees with the kernel at step {}: the kernel takes {}, the evidence {}",
                at + 1,
                show(kernel.trace.get(at)),
                show(evidence.get(at))
            )));
        }
        normal.push(kernel.canonical(&reduced));
    }
    if normal[0] == normal[1] {
        return Ok(());
    }
    let [left, right] = conversion.shown.clone();
    Err(if both_data(&normal[0], &normal[1]) {
        Failure::Disproved {
            span,
            left,
            right,
            kind: "types",
        }
    } else {
        Failure::Unproved {
            span,
            left,
            right,
            note: Some("a computed type equals another only once it reduces".to_owned()),
        }
    })
}

/// Whether both normal forms are data that no other type equals unless it
/// is written alike: then different ones differ for good. A part that waits,
/// a projection of a row, a function with effects or a type with captures
/// is equal to others only by laws the kernel leaves to the checker.
fn both_data(a: &Type, b: &Type) -> bool {
    let other = |t: &Type| {
        t.contains(&mut |p| match p {
            Type::Index(i) => matches!(**i, Index::Apply { .. }),
            Type::Con { .. } => [
                Lang::Errors,
                Lang::ServiceImpl,
                Lang::ServiceImplIn,
                Lang::Field,
            ]
            .iter()
            .any(|&l| p.is_lang(l)),
            Type::Fun { effects, .. } => effects.is_some(),
            Type::App { .. }
            | Type::Tuple(_)
            | Type::Symbol(_)
            | Type::Record(_)
            | Type::Row(_) => false,
            _ => true,
        })
    };
    !other(a) && !other(b)
}

#[cfg(test)]
#[path = "conversion/tests.rs"]
mod tests;
