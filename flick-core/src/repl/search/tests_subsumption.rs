use super::{
    bool_ty, eff_fun, export_class, export_val, forall, iface_with, int_ty, string_ty, unit_ty,
};
use crate::iface::Interface;
use crate::repl::Session;
use crate::repl::search::{
    MatchDistance, MatchKind, ModuleOrigin, SearchHitKind, SearchIndex, SearchLimit,
};
use crate::source::FileId;
use crate::types::{ArrowStage, Atom, Effects, Elem, Elided, Instance, ParamName, Row, Type};

fn constraint_test_iface() -> Interface {
    let show_a = Type::app(Type::con("Prelude", "Show"), Type::Var("a".into()));
    let eq_a = Type::app(Type::con("Prelude", "Eq"), Type::Var("a".into()));
    let ord_a = Type::app(Type::con("Prelude", "Ord"), Type::Var("a".into()));
    let num_a = Type::app(Type::con("Prelude", "Numeric"), Type::Var("a".into()));

    iface_with(
        "Cls",
        vec![
            export_class("Prelude", "Eq", vec!["a"], vec![]),
            export_class("Prelude", "Ord", vec!["a"], vec![eq_a.clone()]),
            export_val(
                "Cls",
                "my_show",
                forall(
                    &["a"],
                    vec![show_a],
                    Type::pure_fun(Type::Var("a".into()), string_ty()),
                ),
            ),
            export_val(
                "Cls",
                "my_eq",
                forall(
                    &["a"],
                    vec![eq_a],
                    Type::pure_fun(
                        Type::Var("a".into()),
                        Type::pure_fun(Type::Var("a".into()), bool_ty()),
                    ),
                ),
            ),
            export_val(
                "Cls",
                "my_lt",
                forall(
                    &["a"],
                    vec![ord_a],
                    Type::pure_fun(
                        Type::Var("a".into()),
                        Type::pure_fun(Type::Var("a".into()), bool_ty()),
                    ),
                ),
            ),
            export_val(
                "Cls",
                "my_add",
                forall(
                    &["a"],
                    vec![num_a],
                    Type::pure_fun(
                        Type::Var("a".into()),
                        Type::pure_fun(Type::Var("a".into()), Type::Var("a".into())),
                    ),
                ),
            ),
        ],
        vec![Instance {
            implicit: false,
            module: "Cls".to_owned(),
            name: "Show_Int".to_owned(),
            vars: vec![],
            context: vec![],
            head: Type::app(Type::con("Prelude", "Show"), int_ty()),
        }],
    )
}

#[test]
fn constraint_subsumption_superclasses_and_ground_unsatisfiability() {
    let mod_iface = constraint_test_iface();
    let index = SearchIndex::from_interfaces([&mod_iface]);
    let f = FileId::new(0);

    let q1 = index
        .search("Show a => a -> String", f, SearchLimit::Default)
        .expect("q1");
    assert_eq!(q1.hits.len(), 1);
    assert!(matches!(
        q1.hits[0].match_kind,
        SearchHitKind::Type(MatchDistance {
            kind: MatchKind::Exact,
            extra_constraints: 0,
            ..
        })
    ));

    // Superclass subsumption: `Ord a => ...` satisfies `Eq a => ...`.
    let q2 = index
        .search("Ord a => a -> a -> Bool", f, SearchLimit::Default)
        .expect("q2");
    assert_eq!(q2.hits.len(), 2);
    assert!(q2.hits.iter().all(|h| matches!(
        h.match_kind,
        SearchHitKind::Type(MatchDistance {
            extra_constraints: 0,
            ..
        })
    )));

    // Missing stronger constraint: `Eq a => ...` ranks `my_lt` as ExtraConstraints.
    let q3 = index
        .search("Eq a => a -> a -> Bool", f, SearchLimit::Default)
        .expect("q3");
    assert_eq!(q3.hits[0].name, "my_eq");
    assert_eq!(q3.hits[1].name, "my_lt");
    assert!(matches!(
        q3.hits[1].match_kind,
        SearchHitKind::Type(MatchDistance {
            kind: MatchKind::ExtraConstraints,
            extra_constraints: 1,
            ..
        })
    ));

    // Ground unsatisfiable constraint (`Numeric String`) is rejected.
    let q4 = index
        .search("String -> String -> String", f, SearchLimit::Default)
        .expect("q4");
    assert!(q4.hits.is_empty(), "expected Numeric String rejected");

    // Ground satisfied constraint (`Show Int`) matches as Instantiation.
    let q5 = index
        .search("Int -> String", f, SearchLimit::Default)
        .expect("q5");
    assert_eq!(q5.hits.len(), 1);
    assert!(matches!(
        q5.hits[0].match_kind,
        SearchHitKind::Type(MatchDistance {
            kind: MatchKind::Instantiation,
            extra_constraints: 0,
            ..
        })
    ));
}

fn handle_fn(ret: Type) -> Type {
    forall(
        &["s", "t"],
        vec![],
        Type::pure_fun(
            Type::app(Type::con("EffDemo", "Handle"), Type::Var("s".into())),
            Type::pure_fun(
                Type::app(Type::con("EffDemo", "Handle"), Type::Var("t".into())),
                ret,
            ),
        ),
    )
}

fn effect_capture_test_iface() -> Interface {
    let cap_s = Type::Row(Row::closed(vec![(
        Elem::Capture(Atom::Var("s".into())),
        Type::Var("s".into()),
    )]));
    let cap_st = Type::Row(Row::closed(vec![
        (Elem::Capture(Atom::Var("s".into())), Type::Var("s".into())),
        (Elem::Capture(Atom::Var("t".into())), Type::Var("t".into())),
    ]));

    iface_with(
        "EffDemo",
        vec![
            export_val("EffDemo", "pure_fn", Type::pure_fun(string_ty(), unit_ty())),
            export_val(
                "EffDemo",
                "console_fn",
                eff_fun(string_ty(), &["Host.Console"], &[], unit_ty()),
            ),
            export_val(
                "EffDemo",
                "async_console_fn",
                eff_fun(
                    string_ty(),
                    &["Prelude.Async", "Host.Console"],
                    &[],
                    unit_ty(),
                ),
            ),
            export_val(
                "EffDemo",
                "swappable_eff",
                Type::pure_fun(
                    int_ty(),
                    eff_fun(string_ty(), &["Host.Console"], &[], unit_ty()),
                ),
            ),
            export_val("EffDemo", "cap_none_fn", handle_fn(string_ty())),
            export_val(
                "EffDemo",
                "cap_s_fn",
                handle_fn(Type::Captured {
                    ty: Box::new(string_ty()),
                    captures: Box::new(cap_s),
                    value: false,
                    elided: Elided::default(),
                }),
            ),
            export_val(
                "EffDemo",
                "cap_st_fn",
                handle_fn(Type::Captured {
                    ty: Box::new(string_ty()),
                    captures: Box::new(cap_st),
                    value: false,
                    elided: Elided::default(),
                }),
            ),
        ],
        vec![],
    )
}

#[test]
fn effect_row_and_capture_subsumption() {
    let mod_iface = effect_capture_test_iface();
    let index = SearchIndex::from_interfaces([&mod_iface]);
    let f = FileId::new(0);

    let names_of = |q: &str| -> Vec<String> {
        index
            .search(q, f, SearchLimit::Default)
            .expect(q)
            .hits
            .into_iter()
            .map(|h| h.name)
            .collect()
    };

    assert_eq!(names_of("String -> Unit"), vec!["pure_fn"]);
    assert_eq!(
        names_of("String ->{Console} Unit"),
        vec!["console_fn", "pure_fn"]
    );
    let wide = names_of("String ->{Async, Console} Unit");
    assert_eq!(wide[0], "async_console_fn");
    assert!(wide.contains(&"console_fn".to_owned()));
    assert!(wide.contains(&"pure_fn".to_owned()));

    let perm_eff = index
        .search("String -> Int ->{Console} Unit", f, SearchLimit::Default)
        .expect("perm_eff");
    assert_eq!(perm_eff.hits.len(), 1);
    assert_eq!(perm_eff.hits[0].name, "swappable_eff");
    assert!(matches!(
        perm_eff.hits[0].match_kind,
        SearchHitKind::Type(MatchDistance {
            kind: MatchKind::Permutation,
            ..
        })
    ));

    assert_eq!(
        names_of("Handle s -> Handle t -> String^{s}"),
        vec!["cap_s_fn", "cap_none_fn"]
    );
    assert_eq!(
        names_of("Handle s -> Handle t -> String"),
        vec!["cap_none_fn"]
    );
}

/// A session whose project exports `App.Util.map_eff`, a `map` over one
/// polymorphic service row `r`.
fn map_eff_session() -> Session {
    let row_r = Type::Row(Row {
        entries: vec![],
        tail: Some(Box::new(Type::Var("r".into()))),
        ..Row::default()
    });
    let cb = Type::Fun {
        param_name: ParamName::none(),
        param: Box::new(Type::Var("a".into())),
        effects: Some(Box::new(Effects::new(row_r.clone(), Type::empty_row()))),
        stage: ArrowStage::Pure,
        result: Box::new(Type::Var("b".into())),
    };
    let map_eff = forall(
        &["a", "b", "r"],
        vec![],
        Type::pure_fun(
            cb,
            Type::Fun {
                param_name: ParamName::none(),
                param: Box::new(Type::app(
                    Type::con("Prelude", "List"),
                    Type::Var("a".into()),
                )),
                effects: Some(Box::new(Effects::new(row_r, Type::empty_row()))),
                stage: ArrowStage::Pure,
                result: Box::new(Type::app(
                    Type::con("Prelude", "List"),
                    Type::Var("b".into()),
                )),
            },
        ),
    );
    let proj = iface_with(
        "App.Util",
        vec![export_val("App.Util", "map_eff", map_eff)],
        vec![],
    );

    let mut session = Session::with_target("vm");
    session.set_extra_interfaces(vec![(proj, ModuleOrigin::Project)]);
    session
}

#[test]
fn polymorphic_effect_row_and_session_extra_interfaces() {
    let mut session = map_eff_session();

    let matched = session
        .search(
            "(Int ->{Console} String) -> List Int ->{Console} List String",
            SearchLimit::Default,
        )
        .expect("matching poly eff");
    assert!(
        matched
            .hits
            .iter()
            .any(|h| h.display_name == "App.Util.map_eff"),
        "expected App.Util.map_eff in {:?}",
        matched.hits
    );

    let mismatched = session
        .search(
            "(Int ->{Console} String) -> List Int ->{Async} List String",
            SearchLimit::Default,
        )
        .expect("mismatched poly eff");
    assert!(
        !mismatched
            .hits
            .iter()
            .any(|h| h.display_name == "App.Util.map_eff"),
        "mismatched effect rows should not match App.Util.map_eff"
    );

    session.set_extra_interfaces(Vec::new());
    session.invalidate_search_cache();
    let after_clear = session
        .search("App.Util.map_eff", SearchLimit::Default)
        .expect("after clear");
    assert!(
        !after_clear
            .hits
            .iter()
            .any(|h| h.display_name == "App.Util.map_eff")
    );
}

#[test]
fn pure_query_matches_an_effect_polymorphic_function() {
    let mut session = map_eff_session();

    // A pure query instantiates the effect row to empty: an exact match.
    let pure = session
        .search("(a -> b) -> List a -> List b", SearchLimit::Default)
        .expect("pure query");
    let pure_hit = pure
        .hits
        .iter()
        .find(|h| h.display_name == "App.Util.map_eff")
        .unwrap_or_else(|| panic!("expected App.Util.map_eff in {:?}", pure.hits));
    assert!(matches!(
        pure_hit.match_kind,
        SearchHitKind::Type(MatchDistance {
            kind: MatchKind::Exact,
            ..
        })
    ));

    // An effectful callback makes the result effectful too, so a pure result does not match.
    let hidden = session
        .search(
            "(Int ->{Console} String) -> List Int -> List String",
            SearchLimit::Default,
        )
        .expect("effectful callback, pure result");
    assert!(
        !hidden
            .hits
            .iter()
            .any(|h| h.display_name == "App.Util.map_eff"),
        "an effectful callback should not match a pure result: {:?}",
        hidden.hits
    );
}
