use crate::types::Ownership;
use crate::types::lang::Lang;
use crate::types::regions::owner_entry;
use crate::types::ty::{Binder, Norm, Row, Type};
use crate::types::unify::test_checker::with_source;
use crate::types::{Atom, Elem, Elided, Kind};

#[test]
fn recursive_opaque_fields_preserve_exported_storage_information() {
    use crate::iface::Namespace;
    use crate::ir::tests::check_text;
    use crate::types::Form;

    let (_, interface) = check_text(
        "Storage",
        "module Storage exposing (Plain, WithCallback)
opaque type alias Links a = (Links a, a)
opaque type Plain = Plain (Links Int)
opaque type WithCallback = WithCallback (Links (Int -> Int))
",
    )
    .expect("recursive fields can be exported");
    for (name, expected) in [("Plain", false), ("WithCallback", true)] {
        let definition = interface
            .find(Namespace::Type, name)
            .and_then(|export| export.definition.as_ref())
            .expect("exported data type");
        let Form::Nominal { hidden, .. } = definition.typing() else {
            panic!("expected {name} to export a nominal type");
        };
        assert_eq!(*hidden, expected, "{name}");
    }
}

#[test]
fn publication_preserves_capture_binders_exclusions_and_unknown_atoms() {
    with_source("module Probe exposing ()\n", |checker, _| {
        let label = Elem::Capture(Atom::Var("s".into()));
        let tail = Type::Without {
            row: Box::new(Type::Var("c".into())),
            gone: vec![label.clone()],
        };
        let captures = Type::Row(Row {
            entries: vec![(label, Type::Var("s".into()))],
            tail: Some(Box::new(tail.clone())),
            ..Row::default()
        });
        let union = Type::Union(Box::new(captures.clone()), Box::new(tail));
        assert_eq!(checker.exported_capture_bound(&union), union);
        let input = Type::Forall {
            vars: vec![
                Binder {
                    name: "a".into(),
                    kind: Kind::Type,
                    ownership: Ownership::Unrestricted,
                },
                Binder {
                    name: "c".into(),
                    kind: Kind::CaptureRow,
                    ownership: Ownership::Unrestricted,
                },
                Binder {
                    name: "s".into(),
                    kind: Kind::Region,
                    ownership: Ownership::Unrestricted,
                },
            ],
            constraints: Vec::new(),
            body: Box::new(Type::Bounded {
                ty: Box::new(Type::Var("a".into())),
                captures: Box::new(captures),
            }),
        };
        assert_eq!(checker.exported(&input), input);
        let hole = checker.fresh();
        let unknown = Type::Row(Row::closed(vec![(
            Elem::Capture(Atom::meta(hole.meta_root().expect("fresh variable"))),
            hole,
        )]));
        assert_eq!(checker.exported_capture_bound(&unknown), unknown);
    });
}

#[test]
fn published_capture_rows_follow_resolved_record_payloads() {
    with_source("module Probe exposing ()\n", |checker, _| {
        for scoped in [false, true] {
            let field = if scoped {
                let callback = Type::Captured {
                    ty: Box::new(Type::pure_fun(
                        Type::lang(Lang::Unit),
                        Type::lang(Lang::Int),
                    )),
                    captures: Box::new(Type::Row(Row::closed(vec![(
                        Elem::Capture(Atom::Var("s".into())),
                        Type::Var("s".into()),
                    )]))),
                    value: false,
                    elided: Elided::default(),
                };
                Type::app(Type::lang(Lang::Ref), callback)
            } else {
                Type::lang(Lang::Int)
            };
            let record = Type::Record(Row::closed(vec![(Elem::named("value"), field)]));
            let hole = checker.fresh();
            let captures = Type::Row(Row::closed(vec![(
                Elem::Capture(Atom::meta(hole.meta_root().expect("fresh variable"))),
                hole.clone(),
            )]));
            checker.unify(&hole, &record).expect("record solution");
            let mut expected = Norm::default();
            checker.capture_row(&captures, &mut expected);
            let expected = expected.into_type();
            // a cell is storage only its owner may use
            let expected_capture = if scoped {
                Type::Row(Row::closed(vec![
                    owner_entry(),
                    (Elem::Capture(Atom::Var("s".into())), Type::Var("s".into())),
                ]))
            } else {
                Type::empty_row()
            };
            assert_eq!(expected, expected_capture);
            for bounded in [false, true] {
                let input = if bounded {
                    Type::Bounded {
                        ty: Box::new(record.clone()),
                        captures: Box::new(captures.clone()),
                    }
                } else {
                    Type::Captured {
                        ty: Box::new(record.clone()),
                        captures: Box::new(captures.clone()),
                        value: false,
                        elided: Elided::default(),
                    }
                };
                let published = checker.exported(&input);
                let (Type::Bounded { captures, .. } | Type::Captured { captures, .. }) = published
                else {
                    panic!("capture wrapper remains explicit");
                };
                assert_eq!(*captures, expected, "scoped={scoped}, bounded={bounded}");
            }
        }
    });
}
