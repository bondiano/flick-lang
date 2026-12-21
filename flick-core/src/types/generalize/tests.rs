use super::*;
use crate::types::Ownership;
use crate::types::ParamName;
use crate::types::ty::{ArrowStage, Effects, Row};

fn row(tail: Type) -> Row {
    Row {
        tail: Some(Box::new(tail)),
        ..Row::default()
    }
}

fn kinds(ty: &Type, params: &dyn Fn(&Type) -> Vec<Kind>) -> Vec<Kind> {
    let evidence = kinds_of(ty, params);
    metas_of(ty)
        .into_iter()
        .map(|root| evidence.get(&root).cloned().unwrap_or(Kind::Type))
        .collect()
}

#[test]
fn evidence_keeps_first_root_order_and_last_kind_in_preorder() {
    let [first, second, third, fourth] = [9, 5, 2, 8].map(Type::meta);
    let ty = Type::Tuple(vec![
        first.clone(),
        Type::Fun {
            param_name: ParamName::none(),
            param: Box::new(second.clone()),
            effects: Some(Box::new(Effects::new(
                Type::Union(Box::new(first.clone()), Box::new(second.clone())),
                Type::Union(Box::new(second.clone()), Box::new(third.clone())),
            ))),
            stage: ArrowStage::Pure,
            result: Box::new(third),
        },
        Type::Bounded {
            ty: Box::new(fourth),
            captures: Box::new(Type::Row(row(first))),
        },
        Type::Record(row(second)),
    ]);
    assert_eq!(metas_of(&ty), [9, 5, 2, 8]);
    assert_eq!(
        kinds(&ty, &|_| vec![]),
        [
            Kind::CaptureRow,
            Kind::Row(Box::new(Kind::Type)),
            Kind::ErrorRow,
            Kind::Type,
        ]
    );
}

#[test]
fn a_root_in_both_effect_rows_keeps_the_service_kind() {
    let [service, shared, error] = [5, 9, 2].map(Type::meta);
    let ty = Type::Fun {
        param_name: ParamName::none(),
        param: Box::new(Type::Var("a".into())),
        effects: Some(Box::new(Effects::new(
            Type::Union(Box::new(service), Box::new(shared.clone())),
            Type::Union(Box::new(shared), Box::new(error)),
        ))),
        stage: ArrowStage::Pure,
        result: Box::new(Type::Var("b".into())),
    };
    // Nothing after this arrow may overwrite its evidence: reversing the
    // two row updates must change the middle root and fail this assertion.
    assert_eq!(
        kinds(&ty, &|_| vec![]),
        [Kind::ServiceRow, Kind::ServiceRow, Kind::ErrorRow]
    );
}

#[test]
fn evidence_from_application_prefixes_and_shared_effect_rows_is_stable() {
    let [shared, nested, unresolved, plain] = [5, 9, 2, 8].map(Type::meta);
    let row = Type::Without {
        row: Box::new(Type::Row(row(nested.clone()))),
        gone: Vec::new(),
    };
    let head = Type::con("Demo", "Constructor");
    let partial = Type::app(head.clone(), row);
    let app = Type::apps(head.clone(), [shared.clone(), nested.clone(), unresolved]);
    let ty = Type::Tuple(vec![
        Type::Fun {
            param_name: ParamName::none(),
            param: Box::new(shared.clone()),
            effects: Some(Box::new(Effects::new(shared.clone(), shared))),
            stage: ArrowStage::Pure,
            result: Box::new(plain),
        },
        app,
        partial,
    ]);
    let params = |t: &Type| {
        if t == &head {
            vec![Kind::ServiceRow, Kind::ErrorRow, Kind::meta(0)]
        } else {
            Vec::new()
        }
    };
    assert_eq!(
        kinds(&ty, &params),
        [Kind::ServiceRow, Kind::Type, Kind::ServiceRow, Kind::Type]
    );
}

#[test]
fn generalized_binders_and_written_signature_follow_appearance_order() {
    use crate::types::unify::test_checker::with_checker;

    with_checker(|checker| {
        checker.store.level += 1;
        let a = checker.store.fresh();
        let row_tail = checker.store.fresh();
        let b = checker.store.fresh();
        checker.store.level -= 1;
        let ty = Type::Tuple(vec![b.clone(), Type::Record(row(row_tail)), a, b]);
        let expected = Type::Tuple(vec![
            Type::Var("a".into()),
            Type::Record(row(Type::Var("b".into()))),
            Type::Var("c".into()),
            Type::Var("a".into()),
        ]);
        assert_eq!(checker.signature_of(&ty), expected);
        assert_eq!(
            checker.generalize(&ty, (0, 0)),
            Type::Forall {
                vars: vec![
                    Binder {
                        name: "a".into(),
                        kind: Kind::Type,
                        ownership: Ownership::Unrestricted,
                    },
                    Binder {
                        name: "b".into(),
                        kind: Kind::Row(Box::new(Kind::Type)),
                        ownership: Ownership::Unrestricted,
                    },
                    Binder {
                        name: "c".into(),
                        kind: Kind::Type,
                        ownership: Ownership::Unrestricted,
                    },
                ],
                constraints: vec![],
                body: Box::new(expected),
            }
        );
    });
}

#[test]
fn type_evidence_resets_a_previous_row_kind() {
    let root = Type::meta(7);
    let constructor = Type::con("Demo", "Plain");
    let ty = Type::Tuple(vec![
        Type::Record(row(root.clone())),
        Type::app(constructor.clone(), root),
    ]);
    let parameter = |head: &Type| {
        if head == &constructor {
            vec![Kind::Type]
        } else {
            Vec::new()
        }
    };
    assert_eq!(kinds(&ty, &parameter), [Kind::Type]);
}

#[test]
fn pending_hold_lowers_unbounded_captures_but_not_capture_free_bounded_args() {
    use crate::source::{FileId, Span};
    use crate::types::regions::{Hold, Visible};
    use crate::types::unify::test_checker::with_checker;

    with_checker(|checker| {
        checker.store.level += 1;
        let bounded_arg = checker.store.fresh();
        let unbounded_arg = checker.store.fresh();
        let bounded_val = Type::Bounded {
            ty: Box::new(Type::apps(
                Type::con("Prelude", "Result"),
                [bounded_arg.clone(), Type::con("Prelude", "Int")],
            )),
            captures: Box::new(Type::empty_row()),
        };
        let unbounded_val = Type::app(Type::con("Prelude", "Option"), unbounded_arg.clone());
        let span = Span::new(FileId::new(0), 0, 0);
        checker.hold(Hold {
            held: vec![(None, bounded_val)],
            visible: Visible::Now(Vec::new()),
            bound: Type::empty_row(),
            expected: None,
            written: false,
            what: "value",
            span,
        });
        checker.hold(Hold {
            held: vec![(None, unbounded_val)],
            visible: Visible::Now(Vec::new()),
            bound: Type::empty_row(),
            expected: None,
            written: false,
            what: "value",
            span,
        });
        checker.store.level -= 1;

        let generalized = checker.generalize(
            &Type::Tuple(vec![bounded_arg, unbounded_arg.clone()]),
            (0, 0),
        );
        // `bounded_arg` is capture-free under `^{none}` and generalizes to `a`;
        // `unbounded_arg` is still captured by the second hold and stays monomorphic.
        assert_eq!(
            generalized,
            Type::Forall {
                vars: vec![Binder {
                    name: "a".into(),
                    kind: Kind::Type,
                    ownership: Ownership::Unrestricted,
                }],
                constraints: vec![],
                body: Box::new(Type::Tuple(vec![Type::Var("a".into()), unbounded_arg])),
            }
        );
    });
}

#[test]
fn signature_of_promotes_capture_row_entry_to_tail() {
    use crate::types::unify::test_checker::with_checker;
    use crate::types::{Atom, Elem, Elided, show_type};

    with_checker(|checker| {
        let a = checker.store.fresh();
        let c = checker.store.fresh();
        let ty = Type::pure_fun(
            Type::Bounded {
                ty: Box::new(a.clone()),
                captures: Box::new(c.clone()),
            },
            Type::Captured {
                ty: Box::new(Type::app(Type::con("Prelude", "Option"), a)),
                captures: Box::new(Type::Row(Row {
                    entries: vec![(Elem::Capture(Atom::of(&c).expect("meta atom")), c)],
                    ..Row::default()
                })),
                value: false,
                elided: Elided::default(),
            },
        );
        let sig = checker.signature_of(&ty);
        assert_eq!(show_type(&sig), "a^b -> (Option a)^b");
    });
}

#[test]
fn generalized_list_map_accessor_and_option_discharge_ownership() {
    use crate::diagnostics::Severity;
    use crate::source::SourceMap;
    let src = r#"module App.Repro exposing (f, g)
import List
f : Unit -> List (Option String)
let f () =
  let streets = List.map .address.?street.name
  streets [{ address = None }, { address = Some { street = { name = "ok" } } }]
g : Unit -> List (Option String, Int)
let g () =
  let expected = List.map (None, _ + 1) [1, 2]
  expected
"#;
    let mut map = SourceMap::default();
    let file = map.add("App/Repro.fl", src);
    let diags: Vec<_> = crate::check(&map, file)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(diags.is_empty(), "{diags:?}");
}
