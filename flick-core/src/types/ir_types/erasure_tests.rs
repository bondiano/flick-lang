use super::IrTypeLower;
use crate::types::env::{Form, TypeDef};
use crate::types::lang::Lang;
use crate::types::ty::Binder;
use crate::types::unify::test_checker::with_checker;
use crate::types::{Elided, Kind, Type};

#[test]
fn non_layout_kinds_erase_both_the_binder_and_its_constructor_argument() {
    with_checker(|checker| {
        for kind in [
            Kind::Service,
            Kind::ServiceRow,
            Kind::ErrorRow,
            Kind::CaptureRow,
            Kind::Region,
            Kind::Symbol,
            Kind::Constraint,
            Kind::Row(Box::new(Kind::Symbol)),
            Kind::arrow(Kind::Type, Kind::Constraint),
            Kind::Type,
        ] {
            // In `Tag p a`, change only the kind of the first parameter.
            checker.env.define_type(
                "Tag",
                TypeDef::of(
                    Kind::arrow(kind.clone(), Kind::arrow(Kind::Type, Kind::Type)),
                    Form::Nominal {
                        literals: vec![],
                        hidden: false,
                    },
                ),
            );
            let scheme = Type::Forall {
                vars: vec![
                    Binder {
                        name: "p".into(),
                        kind: kind.clone(),
                    },
                    Binder {
                        name: "a".into(),
                        kind: Kind::Type,
                    },
                ],
                constraints: vec![],
                body: Box::new(Type::apps(
                    Type::con("Probe", "Tag"),
                    [Type::Var("p".into()), Type::Var("a".into())],
                )),
            };
            let (params, constraints, body) = IrTypeLower::new(checker)
                .lower_scheme(&scheme)
                .expect("closed scheme");
            assert!(constraints.is_empty());
            if kind == Kind::Type {
                assert_eq!(params, ["p", "a"]);
                assert_eq!(body.to_string(), "Probe.Tag p a");
            } else {
                assert_eq!(params, ["a"], "{kind}");
                assert_eq!(body.to_string(), "Probe.Tag a", "{kind}");
            }
        }
    });
}

#[test]
fn capture_qualifiers_bounds_and_static_constraints_share_the_bare_layout() {
    with_checker(|checker| {
        let a = Type::Var("a".into());
        let bounded = Type::Bounded {
            ty: Box::new(a.clone()),
            captures: Box::new(Type::empty_row()),
        };
        let captured = Type::Captured {
            ty: Box::new(a.clone()),
            captures: Box::new(Type::empty_row()),
            value: false,
            elided: Elided::default(),
        };
        let scheme = |param: Type, constraints: Vec<Type>| Type::Forall {
            vars: vec![Binder {
                name: "a".into(),
                kind: Kind::Type,
            }],
            constraints,
            body: Box::new(Type::pure_fun(param, Type::lang(Lang::Unit))),
        };
        let bare = scheme(a.clone(), vec![]);
        let mut lower = IrTypeLower::new(checker);
        let layout = lower.lower_scheme(&bare).expect("closed scheme");
        assert_eq!(layout.0, ["a"]);
        assert!(layout.1.is_empty());
        assert_eq!(layout.2.to_string(), "a -> Prelude.Unit");
        let equality = Type::apps(Type::lang(Lang::TypeEq), [a.clone(), Type::lang(Lang::Int)]);
        for qualified in [
            scheme(bounded, vec![]),
            scheme(captured, vec![]),
            scheme(a, vec![equality]),
        ] {
            assert_ne!(qualified, bare);
            assert_eq!(
                lower.lower_scheme(&qualified).as_ref(),
                Some(&layout),
                "{qualified:?}"
            );
        }
    });
}
