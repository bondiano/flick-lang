//! The kernel accepts `refl` over computed types only on evidence it
//! retraces: a forged branch, operation, primitive or equation is no
//! certificate, a stop outside a domain or past the budget proves nothing,
//! and two calls that wait are the same only when they are the same call.

use std::iter;
use std::sync::Arc;

use super::reduce::Kernel;
use super::{Conversion, Equation, Step, check, digest};
use crate::iface::Namespace;
use crate::ir::tests::check_text;
use crate::logic::Failure;
use crate::source::{SourceMap, Span};
use flick_ir::Lang;

use crate::types::{Builtin, Elem, Form, Fun, Index, Op, Row, Type};

const DEFS: &str = "module App.Defs exposing (..)\n\
                    import Row exposing (Some, None)\n\
                    kind Truth = Yes | No\n\
                    type Not : Truth -> Truth\n\
                    type let Not t = if t then No else Yes\n\
                    type Pick : Nat -> Truth\n\
                    type let Pick n =\n  match n with\n  | 0 -> No\n  | _ -> Yes\n\
                    type Add : Nat -> Nat -> Nat\n\
                    type let Add a b = a + b\n\
                    type Pred : Nat -> Nat\n\
                    type let Pred n = n - 1\n\
                    type Count : Nat -> Nat\n\
                    type let rec Count n =\n  match n with\n  | 0 -> 0\n  | Succ m -> Count m\n\
                    type First : Symbol -> Option Char\n\
                    type let First s =\n  match Symbol.Uncons s with\n  | None -> None\n  | Some (c, _) -> Some c\n\
                    type Id : forall k. k -> k\n\
                    type let Id x = x\n";

fn span() -> Span {
    Span::new(SourceMap::default().add("t.fl", ""), 0, 0)
}

/// The checked equations of `DEFS`.
fn equations() -> Vec<Equation> {
    let (_, interface) = check_text("App.Defs", DEFS).expect("the definitions check");
    (interface.exports.iter())
        .filter(|e| e.entity.namespace == Namespace::Type)
        .filter_map(|e| match &e.definition.as_ref()?.form {
            Form::TypeLet {
                body: Some(body), ..
            } => Some(Equation {
                module: e.entity.module.clone(),
                name: e.entity.name.clone(),
                digest: digest(body),
                body: Arc::clone(body),
            }),
            _ => None,
        })
        .collect()
}

fn call(name: &str, args: Vec<Type>) -> Type {
    Type::Index(Box::new(Index::Apply {
        fun: Fun::Let {
            module: "App.Defs".into(),
            name: name.into(),
        },
        args,
    }))
}

fn con(name: &str) -> Type {
    Type::con("App.Defs", name)
}

fn nat(n: i128) -> Type {
    Type::Index(Box::new(Index::Int(n)))
}

/// The evidence the kernel's own reduction gives: what an honest checker
/// sends.
fn honest(a: Type, b: Type) -> Conversion {
    let equations = equations();
    let mut trace = [Vec::new(), Vec::new()];
    for (side, steps) in [&a, &b].into_iter().zip(&mut trace) {
        let mut kernel = Kernel::new(
            (equations.iter()).map(|e| (e.module.as_str(), e.name.as_str(), &*e.body)),
            iter::empty(),
            span().file,
        );
        let _ = kernel.normal(side);
        *steps = kernel.trace;
    }
    Conversion {
        shown: [format!("{a:?}"), format!("{b:?}")],
        sides: [a, b],
        equations,
        aliases: Vec::new(),
        trace,
    }
}

fn invalid(conversion: &Conversion) -> String {
    match check(conversion, span()) {
        Err(Failure::Invalid { why, .. }) => why,
        other => panic!("no certificate expected: {other:?}"),
    }
}

#[test]
fn the_evidence_of_a_reduction_proves_its_answer() {
    let not_yes = honest(call("Not", vec![con("Yes")]), con("No"));
    assert_eq!(check(&not_yes, span()), Ok(()));
    let wrong = honest(call("Not", vec![con("Yes")]), con("Yes"));
    assert!(matches!(
        check(&wrong, span()),
        Err(Failure::Disproved { .. })
    ));
    let sum = honest(call("Add", vec![nat(3), nat(4)]), nat(7));
    assert_eq!(check(&sum, span()), Ok(()));
}

#[test]
fn a_forged_branch_operation_or_primitive_is_no_certificate() {
    let mut branch = honest(call("Not", vec![con("Yes")]), con("No"));
    branch.trace[0] = (branch.trace[0].iter())
        .map(|s| match s {
            Step::Branch(b) => Step::Branch(!b),
            other => other.clone(),
        })
        .collect();
    assert!(invalid(&branch).contains("disagrees with the kernel"));
    let mut arm = honest(call("Pick", vec![nat(3)]), con("Yes"));
    for step in &mut arm.trace[0] {
        if let Step::Arm(i) = step {
            *i = 0;
        }
    }
    assert!(invalid(&arm).contains("arm"));
    let mut op = honest(call("Add", vec![nat(3), nat(4)]), nat(7));
    for step in &mut op.trace[0] {
        if let Step::Op(Op::Add, value) = step {
            *value = nat(8);
        }
    }
    assert!(invalid(&op).contains("disagrees"));
    let mut prim = honest(call("First", vec![Type::Symbol("ab".into())]), Type::Error);
    prim.sides[1] = prim.sides[0].clone();
    prim.trace[1] = prim.trace[0].clone();
    for step in &mut prim.trace[0] {
        if let Step::Prim(_, value) = step {
            *value = Type::Error;
        }
    }
    assert!(invalid(&prim).contains("disagrees"));
}

#[test]
fn a_changed_equation_is_not_the_one_its_digest_names() {
    let mut forged = honest(call("Not", vec![con("Yes")]), con("No"));
    let not = (forged.equations.iter_mut())
        .find(|e| e.name == "Not")
        .expect("an equation");
    let pick = equations()
        .into_iter()
        .find(|e| e.name == "Pick")
        .expect("an equation");
    not.body = pick.body;
    assert!(invalid(&forged).contains("is not the one its digest names"));
    let mut stale = honest(call("Not", vec![con("Yes")]), con("No"));
    stale.equations[0].digest = "0000000000000000".into();
    assert!(invalid(&stale).contains("digest"));
}

#[test]
fn a_stop_proves_nothing() {
    // outside a primitive's domain, before any reflexivity
    let below = honest(call("Pred", vec![nat(0)]), call("Pred", vec![nat(0)]));
    assert!(matches!(check(&below, span()), Err(Failure::Refused(_))));
    // past the budget, even on two equal sides
    let slow = honest(
        call("Count", vec![nat(10_000_000)]),
        call("Count", vec![nat(10_000_000)]),
    );
    assert!(matches!(
        check(&slow, span()),
        Err(Failure::Exhausted { .. })
    ));
}

#[test]
fn two_calls_that_wait_are_the_same_only_when_they_are_the_same_call() {
    let rigid = || Type::Skolem(0);
    let same = honest(call("Not", vec![rigid()]), call("Not", vec![rigid()]));
    assert_eq!(check(&same, span()), Ok(()));
    // `Id x ~ x` holds of every `x`, but only reduction shows it, and
    // `Not x ~ x` holds of none
    let open = honest(call("Not", vec![rigid()]), rigid());
    assert!(matches!(
        check(&open, span()),
        Err(Failure::Unproved { .. })
    ));
    let id = honest(call("Id", vec![rigid()]), rigid());
    assert_eq!(check(&id, span()), Ok(()));
}

#[test]
fn a_body_is_only_an_equation_the_kernel_was_given() {
    let mut missing = honest(call("Not", vec![con("Yes")]), con("No"));
    missing.equations.clear();
    assert!(invalid(&missing).contains("disagrees"));
}

#[test]
fn a_forged_row_answer_is_no_certificate() {
    let record = Type::Record(Row::closed(vec![(
        Elem::Named("a".into()),
        Type::lang(Lang::Int),
    )]));
    let has_key = Type::Index(Box::new(Index::Apply {
        fun: Fun::Builtin(Builtin::Row(Lang::RowHasKey)),
        args: vec![Type::Symbol("a".into()), record],
    }));
    let honest_key = honest(has_key, Type::lang(Lang::RowYes));
    assert_eq!(check(&honest_key, span()), Ok(()));
    let mut forged = honest_key;
    for step in &mut forged.trace[0] {
        if let Step::Prim(_, value) = step {
            *value = Type::lang(Lang::RowNo);
        }
    }
    assert!(invalid(&forged).contains("disagrees"));
}

#[test]
fn a_law_left_to_the_checker_proves_nothing_either_way() {
    // `Errors {; Timeout}` is `Timeout` by a projection of the checker
    let errors = Type::app(
        Type::lang(Lang::Errors),
        Type::Row(Row::closed(vec![(
            Elem::Named("App.Defs.Timeout".into()),
            con("Timeout"),
        )])),
    );
    let projected = honest(errors, con("Timeout"));
    assert!(matches!(
        check(&projected, span()),
        Err(Failure::Unproved { .. })
    ));
}

#[test]
fn a_forged_case_or_a_cut_pair_is_no_proof() {
    let primitive = |op: Lang, args: Vec<Type>| {
        Type::Index(Box::new(Index::Apply {
            fun: Fun::Builtin(Builtin::Row(op)),
            args,
        }))
    };
    let upper = || primitive(Lang::SymbolUpper, vec![Type::Symbol("straße".into())]);
    let honest_upper = honest(upper(), Type::Symbol("STRASSE".into()));
    assert_eq!(check(&honest_upper, span()), Ok(()));
    let mut forged = honest_upper;
    for step in &mut forged.trace[0] {
        if let Step::Prim(_, value) = step {
            *value = Type::Symbol("STRAßE".into());
        }
    }
    assert!(invalid(&forged).contains("disagrees"));
    // a slice inside a surrogate pair is outside the domain, before refl
    let nat = |n| Type::Index(Box::new(Index::Int(n)));
    let cut = || {
        primitive(
            Lang::SymbolSlice,
            vec![nat(0), nat(1), Type::Symbol("🙂".into())],
        )
    };
    let refused = honest(cut(), cut());
    assert!(matches!(check(&refused, span()), Err(Failure::Refused(_))));
}
