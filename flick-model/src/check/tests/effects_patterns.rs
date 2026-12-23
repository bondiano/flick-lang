/// §2.6 and `FLICK-E001`: initialization is pure, and a pure arrow does
/// not take a runtime body.
#[test]
fn pure_stage() {
    let make = Term::lam("x", konst(Const::RefMake, vec![var("x")]));
    let to = |s| mono(Type::fun(ty("Int"), s, Type::Ref(Rc::new(ty("Int")))));
    assert!(check(&make, &to(Stage::Runtime(Row::alloc(), Row::none()))).is_ok());
    rejected_by(check(&make, &to(Stage::Pure)), "⊑");
    rejected_by(
        check(
            &konst(Const::RefMake, vec![int(1)]),
            &mono(Type::Ref(Rc::new(ty("Int")))),
        ),
        "Module",
    );
}

/// ≤-Fun: a pure function is lifted where an effectful one is expected, not
/// the other way round.
#[test]
fn sub_lifts_a_pure_function() {
    let state = Stage::Runtime(Row::state(), Row::none());
    let call = |f: Term, s: Stage| {
        let g = mono(Type::fun(
            Type::fun(ty("Int"), s, ty("Int")),
            state.clone(),
            ty("Int"),
        ));
        let_(
            "h",
            f,
            let_sig(
                "g",
                g,
                Term::lam("f", Term::app(var("f"), int(1))),
                task(Term::app(var("g"), var("h"))),
            ),
        )
    };
    assert!(infer(&call(Term::lam("x", var("x")), state.clone())).is_ok());
    let runtime = Term::lam(
        "x",
        konst(Const::RefGet, vec![konst(Const::RefMake, vec![var("x")])]),
    );
    rejected_by(infer(&call(runtime, Stage::Pure)), "⊑");
}

#[test]
fn task_and_await() {
    let await_ = |e: Term| Term::Await(Rc::new(e));
    assert!(check(&task(await_(task(int(1)))), &mono(eff(ty("Int")))).is_ok());
    rejected_by(infer(&task(await_(int(1)))), "≡");
}

#[test]
fn capturing_a_closed_callback_does_not_store_its_generic_arguments() {
    let task_body = Term::lam("x", task(let_("_", var("x"), int(0))));
    let closed = |t| Type::Captured(Rc::new(t), Caps::default());
    let callback = Type::fun(a(), Stage::Pure, a());
    let signature = |p| poly(Type::fun(p, Stage::Pure, closed(eff(ty("Int")))));
    check(&task_body, &signature(closed(callback.clone()))).expect("only the callback is stored");
    for held in [
        a(),
        callback.clone(),
        Type::Captured(Rc::new(callback), Caps::owner()),
        Type::Ref(Rc::new(ty("Int"))),
    ] {
        rejected_by(check(&task_body, &signature(held)), "Cap-Owner");
    }
}

#[test]
fn lazy_cells_keep_the_initializers_actual_owner_capture() {
    let qualify = |t, caps| Type::Captured(Rc::new(t), caps);
    let lazy = || Type::app(ty("Lazy"), ty("Int"));
    let mut d = decls();
    d.hidden.insert(Path::new("Prelude", "Lazy"));
    // The elided result of the Prelude primitive names the same capture
    // row as an atom, while the written input has a row variable.
    let c = Var::Named("c".into());
    let input = Caps::var(c.clone()).union(&Caps::owner());
    let output = Caps::atom(c).union(&Caps::owner());
    let make = Scheme::new(
        vec![("c".into(), Kind::Captures)],
        Type::fun(qualify(eff(ty("Int")), input), rt(), qualify(lazy(), output)),
    );
    for name in ["lazy_make", "lazy_make_local"] {
        let path = Path::new("Prelude", name);
        d.values.insert(path.clone(), make.clone());
        let body = |value| Term::lam("cell", Term::app(Term::Global(path.clone()), task(value)));
        let signature = |captures| {
            mono(Type::fun(
                Type::Ref(Rc::new(ty("Int"))),
                rt(),
                qualify(lazy(), captures),
            ))
        };
        let closed = signature(Caps::default());
        Checker::new(&d)
            .check_top(&body(int(1)), &closed)
            .expect("an initializer with no captures yields a closed lazy");
        let held = body(let_("_", var("cell"), int(1)));
        assert!(Checker::new(&d).check_top(&held, &closed).is_err());
        Checker::new(&d)
            .check_top(&held, &signature(Caps::owner()))
            .expect("the owner-qualified lazy can store the captured cell");
    }
}

/// (Task) with a generic value (`regions.md` §2.1, `docs/formal/regions.md#a-bounded-variable-reaches-what-the-variable-reaches`): a task
/// that only holds a value uses nothing of it, so both `a^{≤c}` and a bare
/// `a` may go into a bare `Eff`.
#[test]
fn task_holds_a_type_variable() {
    let c = Var::Named("c".into());
    let body = task(let_("_", var("x"), Term::unit()));
    let lam = Term::lam("x", body);
    // a written `^c` admits storage only its owner may use (B')
    let caps = Caps::var(c).union(&Caps::owner());
    let bounded = Scheme {
        premises: Vec::new(),
        vars: vec![("a".into(), Kind::Type), ("c".into(), Kind::Captures)],
        body: Type::fun(
            Type::Bounded(Rc::new(a()), caps.clone()),
            Stage::Pure,
            Type::Captured(Rc::new(eff(ty("Unit"))), caps),
        ),
        outlives: Vec::new(),
    };
    assert!(check(&lam, &bounded).is_ok());
    assert!(check(&lam, &poly(Type::fun(a(), Stage::Pure, eff(ty("Unit"))))).is_ok());
}

/// `∀e. Errors e → (Unit → Unit)^{e}`: a qualifier takes what the row
/// given for `e` reaches (`regions.md` §2.1), the rigid `e` of the
/// signature, `{A}`, which reaches nothing, and the variable `f`, which a
/// bare field does not allow.
#[test]
fn an_error_row_variable_is_substituted_in_a_qualifier() {
    let unit_to_unit = Type::fun(ty("Unit"), Stage::Pure, ty("Unit"));
    let errors = |v: &str| Type::Errors(Row::var(Var::Named(v.into())));
    let keep = Scheme {
        premises: Vec::new(),
        vars: vec![("e".into(), Kind::Errors)],
        body: Type::fun(
            errors("e"),
            Stage::Pure,
            // a written `^{e}` admits storage only its owner may use (B')
            Type::Captured(
                Rc::new(unit_to_unit.clone()),
                Caps::atom(Var::Named("e".into())).union(&Caps::owner()),
            ),
        ),
        outlives: Vec::new(),
    };
    let body = Term::lam("x", Term::lam("_", let_("_", var("x"), Term::unit())));
    assert!(check(&body, &keep).is_ok());
    let run = record(&[("run", Term::app(var("keep"), var("y")))]);
    let use_ = Term::lam("y", let_sig("keep", keep, body, run));
    let field = |param: Type| {
        let fields = Fields { excluded: BTreeSet::new(),
            fields: [("run".into(), unit_to_unit.clone())].into(),
            tail: None,
        };
        Type::fun(param, Stage::Pure, Type::Record(fields))
    };
    let errors_a = field(Type::Errors(Row::one(Path::new(T, "A"))));
    assert!(check(&use_, &mono(errors_a)).is_ok());
    let errors_f = Scheme {
        premises: Vec::new(),
        vars: vec![("f".into(), Kind::Errors)],
        body: field(errors("f")),
        outlives: Vec::new(),
    };
    rejected_by(check(&use_, &errors_f), "≤-Cap");
}

/// (Task): the body's errors are within the `Eff`'s.
#[test]
fn task_bounds_the_errors_of_its_body() {
    let errors = Row::one(Path::new(T, "A"));
    let with = mono(Type::Eff(Row::none(), errors, Rc::new(ty("Unit"))));
    assert!(check(&task(raise(a_err())), &with).is_ok());
    rejected_by(check(&task(raise(a_err())), &mono(eff(ty("Unit")))), "⊆");
}

/// (Try): an arm `A x` without `when` takes `A` off the row, one with it
/// does not.
#[test]
fn try_takes_off_what_an_unguarded_arm_covers() {
    let try_ = |guard: Option<Term>| {
        let pat = Pat::Con(con("A", "A", 1), Rc::from([Pat::Var("x".into())]));
        let arms = [Arm {
            pat,
            guard,
            body: Term::unit(),
        }];
        task(Term::Try(Rc::new(raise(a_err())), arms.into()))
    };
    assert!(check(&try_(None), &mono(eff(ty("Unit")))).is_ok());
    rejected_by(
        check(&try_(Some(Term::bool(true))), &mono(eff(ty("Unit")))),
        "⊆",
    );
}

/// A `try` arm typed by its use (`docs/formal/core.md`): an arm `e` whose use asks for `A` is not a full arm when the body
/// also raises `B`: the use makes the row of `e` `{A}`, which does not hold
/// what the body raises (`raised ⊆ caught`).
#[test]
fn try_arm_variable_is_errors_of_the_body() {
    let payload = Term::lam(
        "e",
        match_(
            var("e"),
            vec![arm(
                Pat::Con(con("A", "A", 1), Rc::from([Pat::Wild])),
                Term::unit(),
            )],
        ),
    );
    let body = |both: bool| {
        let raised = if both {
            match_(
                Term::bool(true),
                vec![
                    arm(Pat::Lit(Lit::Bool(true)), raise(a_err())),
                    arm(Pat::Lit(Lit::Bool(false)), raise(b_err())),
                ],
            )
        } else {
            raise(a_err())
        };
        let handler = arm(Pat::Var("e".into()), Term::app(var("payload"), var("e")));
        task(let_(
            "payload",
            payload.clone(),
            Term::Try(Rc::new(raised), Rc::from([handler])),
        ))
    };
    assert!(check(&body(false), &mono(eff(ty("Unit")))).is_ok());
    rejected_by(check(&body(true), &mono(eff(ty("Unit")))), "⊆");
}

/// (Provide), and a record checked as `S.Impl` field by field: the pure
/// `λs. ()` stands for the runtime operation `log`.
#[test]
fn provide_gives_the_services_of_its_layer() {
    let ask = Term::Field(
        Rc::new(konst(Const::Ask(log()), vec![Term::unit()])),
        "log".into(),
    );
    let call = Term::app(ask, Term::string("hi"));
    let layer = konst(
        Const::LayerSucceed(log()),
        vec![record(&[("log", Term::lam("s", Term::unit()))])],
    );
    let provided = task(Term::Provide(Rc::new(layer), Rc::new(call.clone())));
    assert!(check(&provided, &mono(eff(ty("Unit")))).is_ok());
    rejected_by(check(&task(call), &mono(eff(ty("Unit")))), "⊆");
    let extra = record(&[("log", Term::lam("s", Term::unit())), ("more", int(1))]);
    assert!(infer(&konst(Const::LayerSucceed(log()), vec![extra])).is_err());
}

/// The alternatives of an or-pattern bind a name at one type.
#[test]
fn or_pattern_alternatives_are_equal() {
    let alt = |c: &str| Pat::Con(con(c, "Job", 1), Rc::from([Pat::Var("f".into())]));
    let run = |p: Pat| {
        Term::lam(
            "j",
            match_(var("j"), vec![arm(p, Term::app(var("f"), Term::unit()))]),
        )
    };
    let bools = Pat::Or(Rc::from([
        Pat::Lit(Lit::Bool(true)),
        Pat::Lit(Lit::Bool(false)),
    ]));
    assert!(infer(&match_(Term::bool(true), vec![arm(bools, int(1))])).is_ok());
    rejected_by(
        infer(&run(Pat::Or(Rc::from([alt("Loud"), alt("Quiet")])))),
        "⊆",
    );
}

/// `EffOf ρ ρ' τ ≡ Eff ρ ρ' τ`: a variable `f` of kind `Type → Type`
/// solved by `Eff ρ ρ'` (`Functor (Eff r e)`).
#[test]
fn eff_as_a_type_constructor() {
    let d = decls();
    let mut c = Checker::new(&d);
    let f = c.fresh();
    let r = Row::one(log());
    c.unify(
        &Type::app(f.clone(), ty("Int")),
        &Type::Eff(r.clone(), Row::none(), Rc::new(ty("Int"))),
    )
    .expect("unifies");
    assert_eq!(
        c.zonk(&Type::app(f, ty("String"))),
        Type::Eff(r, Row::none(), Rc::new(ty("String")))
    );
}

/// `<` orders a type with `Ord`, as flick-core's operators: `λf. f < f`
/// over a function is rejected, an unknown operand becomes `Int`, and a
/// closed record or a tuple orders by its fields (found by the model
/// properties, #1657), while an open record has no instance.
#[test]
fn comparisons_need_ord() {
    let lt = |a: Term, b: Term| Term::apps(Term::prim(Prim::Lt), [a, b]);
    let f = Term::lam("y", int(0));
    rejected_by(infer(&let_("f", f, lt(var("f"), var("f")))), "Prim");
    let (t, _) = infer(&Term::lam("x", lt(var("x"), var("x")))).expect("an Int");
    // a closure that captures no local holds nothing
    assert_eq!(t.to_string(), "(Int -> Bool)^{}");
    assert!(
        infer(&lt(
            Term::Lit(Lit::String("a".into())),
            Term::Lit(Lit::String("b".into()))
        ))
        .is_ok()
    );
    let record = Term::Record(Rc::from([("a".into(), int(1))]));
    let pair = Term::Tuple(Rc::from([int(1), Term::Lit(Lit::String("a".into()))]));
    assert!(infer(&lt(record.clone(), record)).is_ok());
    assert!(infer(&lt(pair.clone(), pair)).is_ok());
    let open = Term::lam("r", lt(var("r"), var("r")));
    let row = Fields {
        fields: [("a".into(), ty("Int"))].into(),
        tail: Some(Var::Named("t".into())),
        excluded: BTreeSet::new(),
    };
    let sig = Scheme::new(
        vec![("t".into(), Kind::Fields)],
        Type::fun(Type::Record(row), Stage::Pure, ty("Bool")),
    );
    rejected_by(check(&open, &sig), "Prim");
}

#[test]
fn never_has_no_pattern_cases_but_inhabited_types_do() {
    let absurd = Term::lam("x", match_(var("x"), Vec::new()));
    assert!(
        check(
            &absurd,
            &mono(Type::fun(ty("Never"), Stage::Pure, ty("Int")))
        )
        .is_ok()
    );
    rejected_by(
        check(&absurd, &mono(Type::fun(ty("Int"), Stage::Pure, ty("Int")))),
        "Match",
    );
}

/// (Match-Err): a `match` takes a value of `Errors {A, B}` apart by the
/// errors of the row, each arm at its element; an arm missing fails
/// `Exh`, and an error outside the row is no pattern of it.
#[test]
fn a_match_takes_errors_apart_by_their_row() {
    let row = |es: &[&str]| {
        let mut r = Row::none();
        for e in es {
            r.elems.insert(Path::new(T, e), Rc::from([]));
        }
        Type::Errors(r)
    };
    let on = |e: &str| arm(Pat::Con(con(e, e, 1), Rc::from([Pat::Wild])), Term::unit());
    let f = |arms| Term::lam("e", match_(var("e"), arms));
    let of = |es: &[&str]| mono(Type::fun(row(es), Stage::Pure, ty("Unit")));
    assert!(check(&f(vec![on("B"), on("A")]), &of(&["A", "B"])).is_ok());
    rejected_by(check(&f(vec![on("A")]), &of(&["A", "B"])), "Match");
    // `FLICK-T003`
    rejected_by(check(&f(vec![on("A"), on("B")]), &of(&["A"])), "Pattern");
}

/// (Match-Err) of a row not known yet: the patterns of a `match` tell it.
/// Without an arm for every error they close it; with one it stays open
/// for the rest of the program, here what the body of a `try` raises.
#[test]
fn the_arms_tell_a_row_not_known_yet() {
    let on = |e: &str| arm(Pat::Con(con(e, e, 1), Rc::from([Pat::Wild])), Term::unit());
    // `raise x` makes `x : Errors ρ` before the `match` reads it
    let f = |arms| {
        let body = let_("u", raise(var("x")), match_(var("x"), arms));
        let_("f", Term::lam("x", body), Term::unit())
    };
    assert!(check(&f(vec![on("A"), on("B")]), &mono(ty("Unit"))).is_ok());
    let any = arm(Pat::Wild, Term::unit());
    assert!(check(&f(vec![on("A"), any.clone()]), &mono(ty("Unit"))).is_ok());
    let caught = |arms| {
        let x = arm(Pat::Var("x".into()), match_(var("x"), arms));
        task(Term::Try(Rc::new(raise(b_err())), Rc::from([x])))
    };
    assert!(check(&caught(vec![on("A"), any]), &mono(eff(ty("Unit")))).is_ok());
    rejected_by(check(&caught(vec![on("A")]), &mono(eff(ty("Unit")))), "⊆");
}

/// The `x` of a `try` takes a row above its body's, as (Try) with (Sub)
/// types the body: a `match` on it may name an error the body does not
/// raise (`docs/formal/core.md`, "`Errors` of a row with two or more
/// elements").
#[test]
fn a_try_arm_takes_a_row_above_its_body() {
    let on = |e: &str| arm(Pat::Con(con(e, e, 1), Rc::from([Pat::Wild])), Term::unit());
    let x = arm(Pat::Var("x".into()), match_(var("x"), vec![on("A"), on("B")]));
    let t = task(Term::Try(Rc::new(raise(a_err())), Rc::from([x])));
    assert!(check(&t, &mono(eff(ty("Unit")))).is_ok());
}

/// (Errors-In): a term of an error, a value or not, has the type of the
/// errors of a row that names it; a row of one other error is that error,
/// and the rule types a term, not the types built of it.
#[test]
fn a_term_of_an_error_has_the_errors_of_its_row() {
    let row = |es: &[&str]| {
        let mut r = Row::none();
        for e in es {
            r.elems.insert(Path::new(T, e), Rc::from([]));
        }
        Type::Errors(r)
    };
    let both = row(&["A", "B"]);
    assert!(check(&a_err(), &mono(both.clone())).is_ok());
    assert!(check(&let_("y", b_err(), var("y")), &mono(both.clone())).is_ok());
    assert!(check(&b_err(), &mono(row(&["A"]))).is_err());
    let widen = Term::lam("f", var("f"));
    let a_to = |t: Type| Type::fun(ty("Unit"), Stage::Pure, t);
    let of = mono(Type::fun(a_to(Type::con(T, "A")), Stage::Pure, a_to(both)));
    assert!(check(&widen, &of).is_err());
}

/// Multi-error or-patterns in `try` remove every covered error label, reject
/// mismatched binder types across alternatives, and reject non-error patterns.
#[test]
fn try_multi_error_or_pattern_removes_all_covered_errors() {
    let body = match_(
        Term::bool(true),
        vec![
            arm(Pat::Lit(Lit::Bool(true)), raise(a_err())),
            arm(Pat::Wild, raise(b_err())),
        ],
    );
    let wildcard_or = Pat::Or(Rc::from([
        Pat::Con(con("A", "A", 1), Rc::from([Pat::Wild])),
        Pat::Con(con("B", "B", 1), Rc::from([Pat::Wild])),
    ]));
    let handled = task(Term::Try(
        Rc::new(body.clone()),
        Rc::from([arm(wildcard_or, int(0))]),
    ));
    assert!(check(&handled, &mono(eff(ty("Int")))).is_ok());

    // `A` carries `Float` while `B` carries `String`: shared binder must fail unification.
    let mismatched_binder = Pat::Or(Rc::from([
        Pat::Con(con("A", "A", 1), Rc::from([Pat::Var("msg".into())])),
        Pat::Con(con("B", "B", 1), Rc::from([Pat::Var("msg".into())])),
    ]));
    rejected_by(
        check(
            &task(Term::Try(
                Rc::new(body.clone()),
                Rc::from([arm(mismatched_binder, int(0))]),
            )),
            &mono(eff(ty("Int"))),
        ),
        "≡",
    );

    // A non-error pattern mixed into an error or-pattern is rejected (`FLICK-E007`).
    let mixed = Pat::Or(Rc::from([
        Pat::Con(con("A", "A", 1), Rc::from([Pat::Wild])),
        Pat::Lit(Lit::Int(0)),
    ]));
    rejected_by(
        check(
            &task(Term::Try(Rc::new(body), Rc::from([arm(mixed, int(0))]))),
            &mono(eff(ty("Int"))),
        ),
        "Try",
    );
}
