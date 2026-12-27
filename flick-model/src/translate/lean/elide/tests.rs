//! The generated `ElideSchemes.lean` and rule 1 of the scheme translation.

use std::{env, fs};

/// `ElideSchemes.lean` and `ElideStdSchemes.lean` are what the model
/// generates; with `FLICK_FORMAL_SCHEMES` set the test writes them.
#[test]
fn elide_schemes_are_generated() {
    let files = [
        ("ElideSchemes", super::elide_schemes()),
        ("ElideStdSchemes", super::elide_std_schemes()),
    ];
    for (file, text) in files {
        let path = format!(
            "{}/../formal/Formal/Live/{file}.lean",
            env!("CARGO_MANIFEST_DIR")
        );
        if env::var_os("FLICK_FORMAL_SCHEMES").is_some() {
            fs::write(&path, &text).expect("write the elided schemes");
        }
        let committed = fs::read_to_string(&path).unwrap_or_default();
        assert!(
            committed == text,
            "{file}.lean is stale: run `just formal-schemes`"
        );
    }
}

/// Rule 1 reads a bound on a variable of the scheme as a fact; a bound
/// it cannot read so is skipped with its reason.
#[test]
fn a_value_bound_is_a_fact_of_the_scheme() {
    use std::rc::Rc;

    use crate::types::{Caps, Kind, Row, Scheme, Stage, Type, Var};

    let var = |n: &str| Var::Named(n.into());
    let a = Rc::new(Type::Var(var("a")));
    let unit = || Rc::new(Type::Tuple(Rc::new([])));
    let bounded = |t: Rc<Type>| Rc::new(Type::Bounded(t, Caps::atom(var("c"))));
    let scheme = |param: Rc<Type>, stage: Stage| {
        Scheme::new(
            vec![("a".into(), Kind::Type), ("c".into(), Kind::Captures)],
            Type::Fun(param, stage, unit()),
        )
    };
    let theorem = |s: &Scheme| super::theorem("t", "t", (s, s), None);
    let pure = theorem(&scheme(bounded(a.clone()), Stage::Pure)).expect("a fact");
    assert!(pure.contains("Scheme.elide (fun x => x = .v 1) ⟨2, Facts.bnd 0 (fun x => x = .v 1),"));
    let runtime = Stage::Runtime(Row::none(), Row::none());
    assert_eq!(
        theorem(&scheme(bounded(a), runtime)),
        Err("a value bound in a scheme with a runtime stage".into())
    );
    assert_eq!(
        theorem(&scheme(bounded(unit()), Stage::Pure)),
        Err("a value bound on a type that is not a variable".into())
    );
    let opt = Rc::new(Type::App(
        Rc::new(Type::con("Prelude", "Option")),
        Rc::new(Type::Var(var("a"))),
    ));
    let cap_opt = Rc::new(Type::Captured(opt, Caps::var(var("c"))));
    assert_eq!(
        theorem(&scheme(cap_opt, Stage::Runtime(Row::none(), Row::none()))),
        Err("a value bound in a scheme with a runtime stage".into())
    );
}

/// A row the model substitutes for a row parameter (`Failure e`) is written
/// as the core instantiates the parameter, `.row`, so the instance of
/// `Failure (.tvar 0)` at `[.row r]` is the type written; `Errors e` given to
/// a type parameter (`Result (Errors e) a`) stays the type `.errors`.
#[test]
fn a_row_given_to_a_row_parameter_is_its_instance() {
    use std::collections::HashMap;
    use std::rc::Rc;

    use crate::check::{Inst, substitute};
    use crate::syntax::Path;
    use crate::types::{Kind, Row, Type, Var};

    let app = |name: &str, a: Type| Type::App(Rc::new(Type::con("Prelude", name)), Rc::new(a));
    let e = || Type::Var(Var::Named("e".into()));
    let at = HashMap::from([("e".into(), Inst::Row(Row::none()))]);
    let env = super::Env {
        types: Some(Rc::new(super::Types {
            params: HashMap::from([
                (Path::new("Prelude", "Failure"), vec![Kind::Errors]),
                (Path::new("Prelude", "Option"), vec![Kind::Type]),
            ]),
            ..super::Types::default()
        })),
        ..super::Env::default()
    };
    let written = |t: &Type| super::ty(&substitute(t, &at), &env);
    assert_eq!(
        written(&app("Failure", e())),
        Ok("(.tapp (.adt \"Prelude.Failure\") .cnil)".into())
    );
    assert_eq!(
        written(&app(
            "Option",
            Type::Errors(Row::var(Var::Named("e".into())))
        )),
        Ok("(.tapp (.adt \"Prelude.Option\") (.errors .cnil))".into())
    );
}

/// A value of data with hidden storage carries the capture row it hides as
/// its first argument, as `Seq`; a bare one hides none.
#[test]
fn data_with_hidden_storage_shows_what_its_value_hides() {
    use std::collections::HashSet;
    use std::rc::Rc;

    use crate::syntax::Path;
    use crate::types::{Caps, Type, Var};

    let env = super::Env {
        vars: vec!["c".into()],
        types: Some(Rc::new(super::Types {
            stored: HashSet::from([Path::new("Fixtures", "Sealed")]),
            ..super::Types::default()
        })),
        ..super::Env::default()
    };
    let sealed = || Rc::new(Type::con("Fixtures", "Sealed"));
    let hidden = Type::Captured(sealed(), Caps::var(Var::Named("c".into())));
    assert_eq!(
        super::ty(&hidden, &env),
        Ok("(.tapp (.adt \"Fixtures.Sealed\") (.caps (fun x => x = .v 0)))".into())
    );
    assert_eq!(
        super::ty(&sealed(), &env),
        Ok("(.tapp (.adt \"Fixtures.Sealed\") (.caps Caps.none))".into())
    );
}

/// A stage whose obligations are `Provided` of the rest of its row is `rtob`, the obligation of
/// a rigid tail `~ρ` included; a judgment's row writes it as one over the variable.
#[test]
fn obligations_of_the_rest_of_a_row_are_an_rtob_stage() {
    use std::rc::Rc;

    use crate::syntax::Path;
    use crate::types::{PROVIDED, Row, Stage, Type, Var};

    let var = |n: &str| Var::Named(n.into());
    let mut r = Row::var(var("r"));
    r.elems
        .insert(Path::new(PROVIDED, "~r"), Rc::from([Type::Var(var("s"))]));
    let env = super::Env {
        vars: vec!["r".into(), "s".into()],
        ..super::Env::default()
    };
    let s = Stage::Runtime(r.clone(), Row::none());
    assert_eq!(
        super::stage(&s, &env),
        Ok("(.rtob (.tvar 0) (.tvar 1) .cnil)".into())
    );
    assert_eq!(
        super::row_pred(&r, &env),
        Ok(
            "(fun x => x = .obv (.v 0) (fun _ => False) (.v 1) ∨ x = .rv (.v 0) (fun _ => False))"
                .into()
        )
    );
    r.elems.insert(Path::new("Fixtures", "Log"), Rc::from([]));
    assert!(super::stage(&Stage::Runtime(r, Row::none()), &env).is_err());
}

/// The qualifier of a callback that starts with `∀` stays on its arrow, under the binders the
/// `∀` keeps, as on a callback without one.
#[test]
fn a_callback_that_starts_with_forall_keeps_its_qualifier() {
    use std::rc::Rc;

    use crate::types::{Caps, Kind, Scheme, Stage, Type, Var};

    let var = |n: &str| Rc::new(Type::Var(Var::Named(n.into())));
    let callback = |vars: Vec<(&str, Kind)>, param: Rc<Type>| {
        let vars = vars.into_iter().map(|(v, k)| (v.into(), k)).collect();
        let body = Type::Fun(param, Stage::Pure, var("b"));
        Type::Captured(
            Rc::new(Type::Forall(Rc::new(Scheme::new(vars, body)))),
            Caps::var(Var::Named("c".into())),
        )
    };
    let env = super::Env {
        vars: vec!["a".into(), "b".into(), "c".into()],
        ..super::Env::default()
    };
    // `(∀v. a^v -> b)^c`: rule 2 instantiates `v`, so no binder stays
    let bounded = Rc::new(Type::Bounded(var("a"), Caps::var(Var::Named("v".into()))));
    assert_eq!(
        super::ty(&callback(vec![("v", Kind::Captures)], bounded), &env),
        Ok("(.arrow (.tvar 0) .pure (.tvar 1) (fun x => x = .v 2))".into())
    );
    // `(∀d. d -> b)^c`: `d` stays a binder, and `c` is one index further out
    assert_eq!(
        super::ty(&callback(vec![("d", Kind::Type)], var("d")), &env),
        Ok("(.all 1 (.arrow (.tvar 0) .pure (.tvar 2) (fun x => x = .v 3)))".into())
    );
}
