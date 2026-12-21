use super::IrTypeLower;
use crate::ir::tests::lower_text;
use crate::types::Ownership;
use crate::types::env::{Form, TypeDef};
use crate::types::lang::Lang;
use crate::types::ty::Binder;
use crate::types::unify::test_checker::{with_checker, with_source};
use crate::types::{ArrowStage, Effects, Elem, Elided, Kind, ParamName, Row, Type};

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
            Kind::Named {
                module: "Row".into(),
                name: "Truth".into(),
            },
            Kind::Named {
                module: "Row".into(),
                name: "FieldType".into(),
            },
            Kind::Named {
                module: "Row".into(),
                name: "Keys".into(),
            },
            Kind::List(Box::new(Kind::Symbol)),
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
                        ownership: Ownership::Unrestricted,
                    },
                    Binder {
                        name: "a".into(),
                        kind: Kind::Type,
                        ownership: Ownership::Unrestricted,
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
                ownership: Ownership::Unrestricted,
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

#[test]
fn substituted_row_functions_lower_to_their_records_and_open_shapes_wait() {
    let source = "module Probe exposing (..)\n\
                  type Patch : Type -> Type\n\
                  type let Patch r = Row.MapTypes Option r\n\
                  type alias Alias r = Patch r\n";
    with_source(source, |checker, tree| {
        checker.module(tree);
        assert!(checker.diagnostics.is_empty(), "{:?}", checker.diagnostics);
        let input = Type::Var("r".into());
        let record = |field| Type::Record(Row::closed(vec![(Elem::named("id"), field)]));
        let applied = |r| Type::app(Type::con("Probe", "Alias"), r);
        let int = Type::lang(Lang::Int);
        let mut lower = IrTypeLower::new(checker);
        let expected = lower
            .lower(&record(Type::app(Type::lang(Lang::Option), int.clone())))
            .expect("a closed record has a layout");
        assert_eq!(lower.lower(&applied(record(int))), Some(expected));
        // an open shape waits: a value of it takes the call's answer as a
        // hidden type parameter, which the call names
        let open = lower.lower(&applied(input)).map(|t| t.to_string());
        assert_eq!(open.as_deref(), Some("Row.MapTypes Option r"));
        assert_eq!(lower.lower(&Type::lang(Lang::RowMapTypes)), None);
    });
}

#[test]
fn local_helper_retains_its_owner_at_declaration_and_instantiation() {
    with_checker(|checker| {
        let local = Type::Var("s".into());
        let int = Type::lang(Lang::Int);
        let fresh = checker.store.skolem("s");
        let Type::Skolem(id) = fresh else {
            unreachable!()
        };
        let mut lower = IrTypeLower::new(checker);
        lower.storage_regions.insert(id, "mut@42".into());
        let region = |name: &str| Binder {
            name: name.into(),
            kind: Kind::Region,
            ownership: Ownership::Unrestricted,
        };
        for body in [
            Type::apps(Type::lang(Lang::LocalStorage), [local.clone(), int.clone()]),
            Type::Fun {
                param_name: ParamName::none(),
                param: Box::new(int.clone()),
                effects: Some(Box::new(Effects::local(local.clone()))),
                stage: ArrowStage::Pure,
                result: Box::new(int.clone()),
            },
        ] {
            let scheme = Type::Forall {
                vars: vec![region("p"), region("s")],
                constraints: vec![],
                body: Box::new(body),
            };
            let (params, _, _) = lower.lower_scheme(&scheme).expect("helper scheme");
            assert_eq!(params, ["s"]);
            let args = [
                (Kind::Region, Type::Var("unused".into())),
                (Kind::Region, fresh.clone()),
            ];
            let lowered = lower
                .lower_instantiation(&args, || Some(&scheme))
                .expect("helper call");
            assert_eq!(lowered, [lower.interner.var("mut@42")]);
        }
    });
}

/// The value types of a module's items and the type of each expression in
/// them, in order: its typed IR without spans and local names.
fn typed_shapes(module: &flick_ir::Module) -> Vec<String> {
    fn walk(e: &flick_ir::Expr, out: &mut Vec<String>) {
        out.push(e.ty.as_ref().map_or_else(String::new, ToString::to_string));
        e.each_child(&mut |child| walk(child, out));
    }
    let mut out = Vec::new();
    for item in &module.items {
        if let flick_ir::ItemKind::Value {
            name,
            type_params,
            ty,
            ..
        } = &item.kind
        {
            let ty = ty.as_ref().map_or_else(String::new, ToString::to_string);
            out.push(format!("{name} {type_params:?} {ty}"));
        }
        item.each_body(&mut |body| walk(body, &mut out));
    }
    out.extend(module.types.iter().map(|d| format!("{d:?}")));
    out
}

/// A record computed by `Patch` and the same record written by hand give
/// the same typed IR: no type-level function, closure or traversal of the
/// schema is left in it. An open record keeps its tail, and a computed
/// record that differs gives another IR.
#[test]
fn a_computed_record_lowers_as_the_written_one() {
    let shapes = |data: &str| {
        let source = format!(
            "module App.Patch exposing (read, open_read)\n\
             type Patch : Type -> Type\n\
             type let Patch = Row.MapTypes Option\n\
             type alias Data = {data}\n\
             read : Data -> Option Int\n\
             let read d = d.id\n\
             open_read : {{ id : Option Int | r }} -> Option Int\n\
             let open_read d = d.id\n"
        );
        let module = lower_text("App.Patch", &source).expect("compiles");
        typed_shapes(&module)
    };
    let written = shapes("{ id : Option Int; name : Option String }");
    assert_eq!(shapes("Patch { id : Int; name : String }"), written);
    assert!(
        written.iter().any(|s| s.contains("| r")),
        "the open record keeps its tail: {written:?}"
    );
    assert_ne!(shapes("Patch { id : Int; name : Int }"), written);
}

#[test]
fn record_lowering_and_instantiation_peel_without_tails() {
    with_checker(|checker| {
        let int = Type::lang(Lang::Int);
        let bool_ty = Type::lang(Lang::Bool);
        let without_var = Type::Without {
            row: Box::new(Type::Var("r".into())),
            gone: vec![Elem::named("lead")],
        };
        let rec = Type::Record(Row {
            entries: vec![
                (Elem::named("id"), int.clone()),
                (Elem::named("lead"), bool_ty.clone()),
            ],
            tail: Some(Box::new(without_var.clone())),
            ..Row::default()
        });
        let scheme = Type::Forall {
            vars: vec![Binder {
                name: "r".into(),
                kind: Kind::Row(Box::new(Kind::Type)),
                ownership: Ownership::Unrestricted,
            }],
            constraints: vec![],
            body: Box::new(Type::pure_fun(rec.clone(), rec)),
        };

        let meta = checker.store.fresh();
        let without_meta = Type::Without {
            row: Box::new(meta),
            gone: vec![Elem::named("lead")],
        };
        let meta_rec = Type::Record(Row {
            entries: vec![(Elem::named("id"), int)],
            tail: Some(Box::new(without_meta.clone())),
            ..Row::default()
        });

        let mut lower = IrTypeLower::new(checker);
        let (params, _, body) = lower
            .lower_scheme(&scheme)
            .expect("open record scheme with Without tail lowers");
        assert_eq!(params, ["r"]);
        assert_eq!(
            body.to_string(),
            "{id : Prelude.Int, lead : Prelude.Bool | r} -> {id : Prelude.Int, lead : Prelude.Bool | r}"
        );
        assert_eq!(
            lower.lower(&meta_rec),
            None,
            "unresolved meta under Without must still erase"
        );

        let row_kind = Kind::Row(Box::new(Kind::Type));
        let lowered_args = lower
            .lower_instantiation(&[(row_kind.clone(), without_var)], || Some(&scheme))
            .expect("Without row argument lowers");
        assert_eq!(lowered_args, [lower.interner.var("r")]);
        assert_eq!(
            lower.lower_instantiation(&[(row_kind, without_meta)], || Some(&scheme)),
            None,
            "unresolved meta row arg under Without must erase"
        );
    });
}
