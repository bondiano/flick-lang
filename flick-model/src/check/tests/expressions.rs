#[test]
fn var_rule() {
    assert_eq!(
        infer(&Term::app(Term::lam("x", var("x")), int(1)))
            .expect("typed")
            .0,
        ty("Int")
    );
    rejected_by(infer(&var("x")), "Var");
}

#[test]
fn app_rule() {
    rejected_by(infer(&Term::app(int(1), int(2))), "App");
}

#[test]
fn record_overlay_changes_shape_and_generalizes_its_relation() {
    let merge = Term::lam("left", Term::lam("right",
        Term::Overlay(Rc::new(var("left")), Rc::new(var("right")))));
    let merged = |left, right| Term::apps(var("merge"), [left, right]);
    let first = merged(record(&[("x", int(1))]), record(&[("x", Term::string("text"))]));
    let second = merged(record(&[("a", int(2))]), record(&[("b", int(3))]));
    let uses = tuple(vec![
        Term::Field(Rc::new(first), "x".into()),
        Term::Field(Rc::new(second), "b".into()),
    ]);
    let result = infer(&let_("merge", merge, uses)).expect("polymorphic record overlay");
    assert_eq!(result, (Type::Tuple(Rc::from([ty("String"), ty("Int")])), Stage::Pure));
    rejected_by(infer(&Term::Overlay(Rc::new(int(1)), Rc::new(record(&[])))), "Overlay");
}

#[test]
fn let_gen_generalizes_a_pure_right_side() {
    let id = Term::lam("x", var("x"));
    let both = tuple(vec![
        Term::app(var("id"), int(1)),
        Term::app(var("id"), Term::string("a")),
    ]);
    assert_eq!(
        infer(&let_("id", id, both)).expect("typed").0,
        Type::Tuple(Rc::from([ty("Int"), ty("String")]))
    );
}

#[test]
fn let_gen_generalizes_list_elements_after_a_reflexive_hold() {
    let concat = |left, right| konst(Const::Prim(Prim::ListConcat), vec![left, right]);
    let append = Term::lam(
        "xs",
        Term::lam("ys", concat(var("xs"), concat(var("ys"), Term::List(Rc::from([]))))),
    );
    let applied = |left, right| {
        Term::apps(
            var("append"),
            [Term::List(Rc::from([left])), Term::List(Rc::from([right]))],
        )
    };
    let uses = tuple(vec![
        applied(int(1), int(2)),
        applied(Term::string("a"), Term::string("b")),
    ]);
    let list = |name| Type::app(ty("List"), ty(name));
    assert_eq!(
        infer(&let_("append", append, uses)).expect("typed"),
        (Type::Tuple(Rc::from([list("Int"), list("String")])), Stage::Pure)
    );
}

#[test]
fn let_mono_keeps_the_result_of_a_runtime_step_monomorphic() {
    let once = let_("f", cell_id(), Term::app(var("f"), int(1)));
    assert!(infer(&task(once)).is_ok());
    let both = tuple(vec![
        Term::app(var("f"), int(1)),
        Term::app(var("f"), Term::string("a")),
    ]);
    rejected_by(infer(&task(let_("f", cell_id(), both))), "≡");
}

/// (Let-Sig), also under an annotation with `∀`: a `∀` over a runtime step is `FLICK-T013`.
#[test]
fn let_sig_rule() {
    let id = poly(Type::fun(a(), Stage::Pure, a()));
    assert!(
        infer(&let_sig(
            "f",
            id.clone(),
            Term::lam("x", var("x")),
            Term::app(var("f"), int(1))
        ))
        .is_ok()
    );
    rejected_by(
        infer(&task(let_sig(
            "f",
            id,
            cell_id(),
            Term::app(var("f"), int(1)),
        ))),
        "Let-Sig",
    );
}

/// An opaque alias that names itself, `opaque type alias Stream = Option
/// (Float, Stream)`, inside its module: two of it are equal by their
/// arguments, and zonking a type does not unfold it (`tests/model/opaque.rs`
/// checks its source).
#[test]
fn a_recursive_opaque_alias_is_checked() {
    let mut d = decls();
    let stream = Type::con(T, "Stream");
    let tuple = Type::Tuple(Rc::from([ty("Float"), stream.clone()]));
    d.opaque.insert(
        Path::new(T, "Stream"),
        (Vec::new(), Type::app(ty("Option"), tuple)),
    );
    let mut c = Checker::new(&d);
    c.module = T.into();
    let id = mono(Type::fun(stream.clone(), Stage::Pure, stream));
    let checked = c.check_top(&Term::lam("s", var("s")), &id);
    assert!(checked.is_ok(), "{checked:?}");
}

/// A field of a constructor applied by (App) is typed where it stands: the
/// trace a certificate reads has its node.
#[test]
fn the_fields_of_a_constructor_are_traced() {
    let e = b_err();
    let Term::App(_, field) = &e else {
        unreachable!("a call")
    };
    let trace = Checker::new(&decls())
        .check_top_traced(&e, &mono(Type::con(T, "B")))
        .expect("`B \"x\"` is a `B`");
    assert!(trace.contains_key(&key(field)), "the field has no node");
}

#[test]
fn rec_and_field() {
    let r = record(&[("a", int(1))]);
    assert_eq!(
        infer(&Term::Field(Rc::new(r.clone()), "a".into()))
            .expect("typed")
            .0,
        ty("Int")
    );
    rejected_by(infer(&Term::Field(Rc::new(r), "b".into())), "Field");
    rejected_by(infer(&record(&[("a", int(1)), ("a", int(2))])), "Rec");
}

#[test]
fn variant_inference_covers_only_the_known_constructor() {
    let quiet = || {
        Term::app(
            Term::konst_con(con("Quiet", "Job", 1)),
            Term::lam("_", Term::string("ok")),
        )
    };
    let branch = |name| arm(Pat::Con(con(name, "Job", 1), Rc::from([Pat::Wild])), int(1));
    let one = |e| match_(e, vec![branch("Quiet")]);
    assert!(infer(&one(quiet())).is_ok());
    assert!(infer(&let_("q", quiet(), let_("x", var("q"), one(var("x"))))).is_ok());
    let mut outer = branch("Quiet");
    outer.body = one(var("q"));
    let nested = Term::lam("q", match_(var("q"), vec![outer, branch("Loud")]));
    assert!(infer(&nested).is_ok());
    rejected_by(
        infer(&let_("q", quiet(), Term::lam("q", one(var("q"))))),
        "Match",
    );
    let mut guarded = branch("Quiet");
    guarded.guard = Some(Term::bool(false));
    rejected_by(infer(&match_(quiet(), vec![guarded])), "Match");
}

#[test]
fn variant_inference_preserves_payload_and_requires_agreeing_branches() {
    use crate::syntax::Head;

    let mut d = decls();
    let state = Type::con(T, "State");
    d.constructors.insert(
        Path::new(T, "Done"),
        mono(Type::fun(ty("Bool"), Stage::Pure, state.clone())),
    );
    d.constructors.insert(Path::new(T, "Waiting"), mono(state));
    d.variants.insert(
        Path::new(T, "State"),
        vec![("Done".into(), 1), ("Waiting".into(), 0)],
    );
    let infer = |e| Checker::new(&d).infer_top(&e);
    let done = |b| Term::app(Term::konst_con(con("Done", "State", 1)), Term::bool(b));
    let waiting = || Term::konst_con(con("Waiting", "State", 0));
    let pat = |p| Pat::Con(con("Done", "State", 1), Rc::from([p]));
    let one = |e| match_(e, vec![arm(pat(Pat::Wild), int(1))]);
    let choose = |other| {
        match_(
            Term::bool(true),
            vec![
                arm(Pat::Lit(Lit::Bool(true)), done(true)),
                arm(Pat::Wild, other),
            ],
        )
    };
    let built = Term::Apply(
        Head::Con(con("Done", "State", 1)),
        Rc::from([Term::bool(false)]),
    );
    assert!(infer(one(built)).is_ok());
    let idle = Pat::Con(con("Waiting", "State", 0), Rc::from([]));
    assert!(infer(match_(waiting(), vec![arm(idle, int(0))])).is_ok());
    assert!(infer(one(choose(done(false)))).is_ok());
    let ctor = Term::konst_con(con("Done", "State", 1));
    let indirect = Term::app(var("f"), Term::bool(true));
    rejected_by(infer(let_("f", ctor, one(indirect))), "Match");
    rejected_by(infer(one(choose(waiting()))), "Match");
    rejected_by(infer(one(waiting())), "Match");
    rejected_by(
        infer(match_(
            done(true),
            vec![arm(pat(Pat::Lit(Lit::Bool(true))), int(1))],
        )),
        "Match",
    );
    let shadow = match_(waiting(), vec![arm(Pat::Var("x".into()), var("x"))]);
    rejected_by(infer(let_("x", done(true), one(shadow))), "Match");
}

#[test]
fn variant_inference_scopes_arm_aliases_guards_and_alternatives() {
    let pat = |name| Pat::Con(con(name, "Job", 1), Rc::from([Pat::Wild]));
    let one = |x| match_(var(x), vec![arm(pat("Quiet"), Term::bool(true))]);
    let outer = |arms| Term::lam("q", match_(var("q"), arms));
    let guarded = Arm {
        pat: Pat::As(Rc::new(pat("Quiet")), "alias".into()),
        guard: Some(one("q")),
        body: one("alias"),
    };
    assert!(
        infer(&outer(vec![
            guarded.clone(),
            arm(Pat::Wild, Term::bool(false))
        ]))
        .is_ok()
    );
    rejected_by(
        infer(&outer(vec![guarded, arm(Pat::Wild, one("q"))])),
        "Match",
    );
    let either = Pat::Or(Rc::from([pat("Quiet"), pat("Loud")]));
    rejected_by(infer(&outer(vec![arm(either, one("q"))])), "Match");
}

#[test]
fn variant_inference_reads_a_block_as_its_last_expression() {
    let quiet = || {
        Term::app(
            Term::konst_con(con("Quiet", "Job", 1)),
            Term::lam("_", Term::string("ok")),
        )
    };
    let pat = || Pat::Con(con("Quiet", "Job", 1), Rc::from([Pat::Wild]));
    let one = |e| match_(e, vec![arm(pat(), int(1))]);
    let shadows = |x, e| {
        let block = let_("q", e, let_(x, int(1), var("q")));
        Term::lam("p", let_("q", quiet(), one(block)))
    };
    assert!(infer(&one(let_("x", int(1), quiet()))).is_ok());
    assert!(infer(&one(let_("x", quiet(), var("x")))).is_ok());
    assert!(infer(&shadows("x", quiet())).is_ok());
    rejected_by(infer(&shadows("x", var("p"))), "Match");
    let whole = Pat::As(Rc::new(pat()), "whole".into());
    assert!(infer(&one(match_(quiet(), vec![arm(whole, var("whole"))]))).is_ok());
}

#[test]
fn match_needs_exhaustive_arms() {
    let yes = arm(Pat::Lit(Lit::Bool(true)), int(1));
    let no = arm(Pat::Lit(Lit::Bool(false)), int(0));
    assert!(infer(&match_(Term::bool(true), vec![yes.clone(), no])).is_ok());
    rejected_by(infer(&match_(Term::bool(true), vec![yes])), "Match");
}

#[test]
fn seq_iter_checks_supported_sources_and_reports_unsupported_as_translation_gap() {
    use crate::syntax::Head;

    let seq = |t: Type| Type::app(ty("Seq"), t);
    let seq_iter = |e: Term| Term::app(Term::konst(Const::SeqIter), e);

    // List and Seq sources are accepted directly.
    assert_eq!(
        infer(&seq_iter(Term::List(Rc::from([int(1)]))))
            .expect("list source")
            .0,
        seq(ty("Int"))
    );
    let seq_sig = mono(Type::fun(seq(ty("Int")), Stage::Pure, seq(ty("Int"))));
    assert!(check(&Term::lam("xs", seq_iter(var("xs"))), &seq_sig).is_ok());

    // A polymorphic source with an `Iterable f` dictionary in scope is accepted.
    let f = Type::Var(Var::Named("f".into()));
    let iterable_dict = Type::Dict(Path::new("Prelude", "Iterable"), Rc::from([f.clone()]));
    let poly_iter = Scheme {
        premises: Vec::new(),
        vars: vec![("f".into(), Kind::Type), ("a".into(), Kind::Type)],
        body: Type::fun(
            iterable_dict,
            Stage::Pure,
            Type::fun(Type::app(f, a()), Stage::Pure, seq(a())),
        ),
        outlives: Vec::new(),
    };
    assert!(check(&Term::lam("d", Term::lam("xs", seq_iter(var("xs")))), &poly_iter).is_ok());

    // A source whose type is still a meta at `SeqIter` is resolved once called.
    let deferred = let_(
        "iter_of",
        Term::lam("xs", seq_iter(var("xs"))),
        Term::app(var("iter_of"), Term::List(Rc::from([int(1)]))),
    );
    assert!(infer(&deferred).is_ok());

    // Unsupported collection sources fail as `(Translation)` gaps, never `(≡) ... is not List`.
    rejected_by(infer(&seq_iter(int(1))), "Translation");
    let opt_sig = mono(Type::fun(
        Type::app(ty("Option"), ty("Int")),
        Stage::Pure,
        seq(ty("Int")),
    ));
    rejected_by(
        check(&Term::lam("xs", seq_iter(var("xs"))), &opt_sig),
        "Translation",
    );
    let box_sig = mono(Type::fun(
        Type::app(Type::con(T, "Box"), ty("Int")),
        Stage::Pure,
        seq(ty("Int")),
    ));
    rejected_by(
        check(&Term::lam("xs", seq_iter(var("xs"))), &box_sig),
        "Translation",
    );
    let deferred_bad = let_(
        "iter_of",
        Term::lam("xs", seq_iter(var("xs"))),
        Term::app(var("iter_of"), int(1)),
    );
    rejected_by(infer(&deferred_bad), "Translation");
    // Unconstrained source still unsolved at `finish()` is also a `(Translation)` gap.
    rejected_by(infer(&Term::lam("xs", seq_iter(var("xs")))), "Translation");
    // Direct `Term::Apply(SeqIter, [source])` obeys the same rule.
    rejected_by(
        infer(&Term::Apply(Head::Const(Const::SeqIter), Rc::from([int(1)]))),
        "Translation",
    );
}

/// A global holds no cell, but a parameter of the same bare type can.
/// The inferred element type must cover both, in either order.
#[test]
fn callback_lists_infer_owner_storage_in_either_order() {
    use crate::variance::Sign;

    let path = Path::new("App", "global");
    let global = || Term::Global(path.clone());
    for bare in [
        Type::fun(ty("Int"), Stage::Pure, ty("String")),
        eff(ty("Int")),
    ] {
        let mut d = decls();
        d.values.insert(path.clone(), mono(bare.clone()));
        d.signs.insert(Path::new("Prelude", "List"), vec![Sign::Pos]);
        let empty = Type::Captured(Rc::new(bare.clone()), Caps::default());
        let required = mono(super::expr::list(empty));
        let mut env = Checker::new(&d);
        env.locals.push(("local".into(), mono(bare)));
        for (items, expected) in [
            ([global(), global()], Caps::default()),
            ([global(), var("local")], Caps::owner()),
            ([var("local"), global()], Caps::owner()),
        ] {
            let list = Term::List(Rc::from(items));
            for term in [list.clone(), let_("xs", list, var("xs"))] {
                let mut checker = env.clone();
                let (t, _) = checker.infer_top(&term).expect("a common type");
                assert_eq!(checker.reach(&t), expected, "{t}");
                let result = env.clone().check_top(&term, &required);
                if expected.owner {
                    rejected_by(result, "≤-Cap");
                } else {
                    result.expect("globals also meet an explicit empty qualifier");
                }
            }
        }
    }
}

/// A call of a pure arrow that a type variable widened to `R⟨?r; ?e⟩` needs
/// `Live` of its qualifier only if that stage ends up runtime: the call's
/// placeholder takes `Live C` once `Log` is in `?r`, and nothing once `?r`
/// closes to `none`.
#[test]
fn a_widened_pure_call_needs_live_only_when_it_ends_up_runtime() {
    let decls = decls();
    let held = Caps::var(Var::Named("s".into()));
    let pure = Type::fun(ty("Unit"), Stage::Pure, ty("Unit"));
    for runtime in [false, true] {
        let mut c = Checker::new(&decls);
        let Type::Fun(_, widened, _) = c.widen_for_meta(&pure) else {
            panic!("a widened arrow stays an arrow");
        };
        let Stage::Runtime(row, _) = c.call_stage(&widened, held.clone()) else {
            panic!("a widened stage is runtime until it settles");
        };
        let Stage::Runtime(open, _) = &widened else {
            panic!("a pure arrow widens to an open runtime stage");
        };
        if runtime {
            c.within(&Row::one(log()), open).expect("`?r` grows by `Log`");
        }
        c.close_widened_rows().expect("closes");
        c.settle_deferred_live().expect("settles");
        let row = c.zonk_row(&row);
        assert_eq!(
            row.elems.contains_key(&super::live_service()),
            runtime,
            "{row}"
        );
    }
}
