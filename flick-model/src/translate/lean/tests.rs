//! The generated `PreludeSchemes.lean` and `StdSchemes.lean`, and the
//! translation of single schemes.

use std::{env, fs};

use flick_core::types::{self as fc, Binder, Effects, Kind};

use super::{Group, LANGUAGE, STD};

fn var(v: &str) -> fc::Type {
    fc::Type::Var(v.into())
}

fn arrow(param: fc::Type, effects: Option<(fc::Type, fc::Type)>, result: fc::Type) -> fc::Type {
    fc::Type::Fun {
        param: Box::new(param),
        effects: effects.map(|(s, e)| Box::new(Effects::new(s, e))),
        result: Box::new(result),
    }
}

fn forall(vars: &[(&str, Kind)], body: fc::Type) -> fc::Type {
    fc::Type::Forall {
        vars: vars
            .iter()
            .map(|(name, kind)| Binder::new((*name).into(), kind.clone()))
            .collect(),
        constraints: Vec::new(),
        body: Box::new(body),
    }
}

#[test]
fn a_parameter_of_rank_two_is_a_binder() {
    let param = forall(&[("a", Kind::Type)], arrow(var("a"), None, var("a")));
    let scheme = arrow(param, None, fc::Type::con("Prelude", "Int"));
    let text = super::def("M", "apply_twice", &scheme, None, false).expect("translated");
    assert!(
        text.contains("⟨0, [],\n    .arr .P (.all 1 (.arr .P (.var 0) (.var 0) .cnil)) (.con int) .cnil, .cnil, []⟩"),
        "{text}"
    );
}

#[test]
fn scope_run_takes_its_region_as_a_binder() {
    let owner = fc::Type::app(fc::Type::con("Scope", "Owner"), var("s"));
    let services = fc::Type::Row(fc::Row {
        entries: vec![(
            "Scope".into(),
            fc::Type::app(fc::Type::con("Scope", "Scope"), var("s")),
        )],
        tail: Some(Box::new(var("r"))),
        ..fc::Row::default()
    });
    let param = forall(
        &[("s", Kind::Region)],
        arrow(owner, Some((services, var("e"))), var("a")),
    );
    let scheme = forall(
        &[
            ("r", Kind::ServiceRow),
            ("e", Kind::ErrorRow),
            ("a", Kind::Type),
        ],
        arrow(param, Some((var("r"), var("e"))), var("a")),
    );
    let text = super::def("Scope", "run", &scheme, None, false).expect("translated");
    assert!(
        text.contains(".all 1 (.arr (.R (.run (.cun (.var 0) .cnil) (.run (.rnm scope"),
        "{text}"
    );
}

/// Rule 1: a bound on a variable of the scheme is a bound of the
/// scheme; one over a variable of a `∀` of a parameter is skipped.
#[test]
fn a_value_bound_is_a_bound_of_the_scheme() {
    let bounded = |a: &str, c: &str| fc::Type::Bounded {
        ty: Box::new(var(a)),
        captures: Box::new(var(c)),
    };
    let vars = [("a", Kind::Type), ("c", Kind::CaptureRow)];
    let scheme = forall(&vars, arrow(bounded("a", "c"), None, var("a")));
    let text = super::def("M", "keep", &scheme, None, false).expect("translated");
    assert!(
        text.contains("⟨2, [],\n    .arr .P (.var 0) (.var 0) .cnil, .cnil, [(.var 0, .var 1)]⟩"),
        "{text}"
    );
    let param = forall(
        &[("u", Kind::Type)],
        arrow(bounded("u", "c"), None, var("u")),
    );
    let scheme = forall(&vars, arrow(param, None, var("a")));
    assert!(matches!(
        super::def("M", "inner", &scheme, None, false),
        Err(super::Skip::Other(why)) if why.contains("`∀` of a parameter")
    ));
}

#[test]
fn a_constraint_on_a_parameter_is_skipped() {
    let fc::Type::Forall { vars, body, .. } =
        forall(&[("a", Kind::Type)], arrow(var("a"), None, var("a")))
    else {
        unreachable!()
    };
    let param = fc::Type::Forall {
        vars,
        constraints: vec![fc::Type::app(fc::Type::con("Prelude", "Show"), var("a"))],
        body,
    };
    let scheme = arrow(param, None, fc::Type::con("Prelude", "String"));
    assert!(matches!(
        super::def("M", "f", &scheme, None, false),
        Err(super::Skip::Rank)
    ));
}

/// Each committed file is what the checker's modules of its package give,
/// and each export is in it, a `def` or a skipped line; with
/// `FLICK_FORMAL_SCHEMES` set the test writes them.
#[test]
fn prelude_schemes_are_generated() {
    let files: [(&str, String, &Group); 2] = [
        ("PreludeSchemes", super::prelude_schemes(), &LANGUAGE),
        ("StdSchemes", super::std_schemes(), &STD),
    ];
    for (file, text, group) in files {
        let path = format!(
            "{}/../formal/Formal/Elab/{file}.lean",
            env!("CARGO_MANIFEST_DIR")
        );
        if env::var_os("FLICK_FORMAL_SCHEMES").is_some() {
            fs::write(&path, &text).expect("write the schemes");
        }
        let committed = fs::read_to_string(&path).unwrap_or_default();
        assert!(
            committed == text,
            "{file}.lean is stale: run `just formal-schemes`"
        );
        for (module, e) in super::exports(group) {
            let name = &e.entity.name;
            let def = format!("\ndef {} ", super::lean_name(module, name));
            let skip = format!("\n-- skip {module}.{name} (");
            assert!(
                committed.contains(&def) || committed.contains(&skip),
                "{module}.{name} is neither a `def` nor skipped"
            );
        }
    }
}

/// A module that is not its group's package's is no export of the group:
/// the generator reads the packages, not bare module names.
#[test]
#[should_panic(expected = "`Seq` is not a module of the language package")]
fn a_group_takes_only_its_packages_modules() {
    let group = Group {
        modules: &["Seq"],
        ..LANGUAGE
    };
    let _ = super::exports(&group).count();
}
