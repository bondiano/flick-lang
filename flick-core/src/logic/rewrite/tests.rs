//! What may be replaced at all: plans about small regions written by hand, and
//! the kernel's answer about what was admitted.

mod decide;
mod numbers;
mod premise;
mod rules;

use std::rc::Rc;

use flick_ir::{
    Adapter, Binding, Expr, ExprKind, Foreign, ForeignMode, InstanceInfo, Item, ItemKind, Lit,
    Param, Pat as IrPat, Stage,
};

use super::{Law, PURE_VALUE, Plan, Refusal, Region, Runs, admit};
use crate::logic::contract::tests::lang;
use crate::logic::term::tuple;
use crate::logic::{
    Arg, Arm, Cert, Data, DataDecl, Def, Equation, Failure, Goal, Lemma, Literal, Pat, Program,
    Rule, Statement, Term, Ty, prove,
};
use crate::source::{SourceMap, Span};

/// `same x = x`, `twin x = x`, `spin x = spin x`, and the foreign `measure`, whose type
/// says that it is pure.
pub(super) struct Module(Vec<(&'static str, Item)>);

impl Program for Module {
    fn item(&self, module: &str, name: &str) -> Option<&Item> {
        (self.0.iter())
            .find(|(n, _)| module == "M" && *n == name)
            .map(|(_, item)| item)
    }

    fn instance(&self, _: &str, _: &str) -> Option<(&InstanceInfo, &[(String, Expr)])> {
        None
    }
}

pub(super) fn span() -> Span {
    Span::new(SourceMap::default().add("m.fl", ""), 0, 0)
}

fn local(x: &str) -> Expr {
    Expr::new(ExprKind::Local(x.into()), span())
}

fn global(name: &str) -> Expr {
    let kind = ExprKind::Global {
        module: "M".into(),
        name: name.into(),
        type_args: Vec::new(),
    };
    Expr::new(kind, span())
}

fn call(f: Expr, a: Expr) -> Expr {
    let kind = ExprKind::App {
        func: Box::new(f),
        arg: Box::new(a),
        stage: Stage::Pure,
        arg_first: false,
    };
    Expr::new(kind, span())
}

pub(super) fn module() -> Module {
    let value = |name: &str, body: Expr| Item {
        span: span(),
        kind: ItemKind::Value {
            name: name.into(),
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: None,
            inline: None,
            optimize: None,
            body: Expr::new(
                ExprKind::Lambda {
                    params: vec![Param {
                        pat: IrPat::Bind("x".into()),
                        stage: Stage::Pure,
                        ty: None,
                        binder_types: Vec::new(),
                    }],
                    body: Box::new(body),
                },
                span(),
            ),
        },
    };
    let measure = Foreign {
        name: "measure".into(),
        source_name: None,
        mode: ForeignMode::Pure,
        binding: Binding::Module {
            from: "host".into(),
            name: "measure".into(),
        },
        stages: vec![false],
        dicts: 0,
        arity: 1,
        adapter: Adapter::default(),
        catch: None,
        type_params: Vec::new(),
        ty: None,
    };
    let foreign = Item {
        span: span(),
        kind: ItemKind::Foreign(measure),
    };
    Module(vec![
        ("same", value("same", local("x"))),
        ("twin", value("twin", local("x"))),
        ("spin", value("spin", call(global("spin"), local("x")))),
        ("measure", foreign),
    ])
}

pub(super) fn data() -> Data {
    let mut data = Data::new();
    let field = Ty::Fun(Box::new(Ty::Bool), Box::new(Ty::Bool));
    data.insert(
        ("M".into(), "Job".into()),
        DataDecl {
            params: Vec::new(),
            constructors: vec![("Job".into(), vec![field])],
            recursive: false,
        },
    );
    data
}

pub(super) fn def(name: &str) -> Term {
    Term::Def(Rc::new(Def::Value {
        module: "M".into(),
        name: name.into(),
    }))
}

pub(super) fn var(x: &str) -> Term {
    Term::Var(x.into())
}

pub(super) fn app(f: Term, a: Term) -> Term {
    Term::App(Rc::new(f), Rc::new(a))
}

pub(super) fn truth() -> Term {
    Term::Lit(Literal(Lit::Bool(true)))
}

pub(super) fn equation(left: Term, right: Term) -> Equation {
    Equation {
        ty: Ty::Bool,
        left,
        right,
    }
}

/// `same x = x`, for every `x`.
pub(super) fn law(runs: Runs) -> Law {
    Law {
        runs,
        lemma: Lemma {
            statement: Statement {
                name: "same_is_itself".into(),
                span: span(),
                params: vec![("x".into(), Ty::Bool)],
                premises: Vec::new(),
                goal: Goal::Equal(equation(app(def("same"), var("x")), var("x"))),
            },
            order: vec![("x".into(), false)],
            own: false,
        },
    }
}

/// A region where `v : Bool`, `f : Bool -> Bool` and `job : Job` are bound, in
/// the branch where `v` is `true`.
fn region(body: &Expr) -> Region<'_> {
    let function = Ty::Fun(Box::new(Ty::Bool), Box::new(Ty::Bool));
    let job = Ty::Data {
        module: "M".into(),
        name: "Job".into(),
        args: Vec::new(),
    };
    Region {
        body,
        ty: Ty::Bool,
        locals: vec![
            ("v".into(), Ty::Bool),
            ("f".into(), function),
            ("job".into(), job),
        ],
        facts: vec![("v_is_true".into(), equation(var("v"), truth()))],
    }
}

const PROFILE: (&str, u32) = (PURE_VALUE.name, PURE_VALUE.version);

fn plan<'a>(laws: &'a [Law], assumes: &'a [&'a str]) -> Plan<'a> {
    Plan {
        profile: PROFILE,
        laws,
        assumes,
    }
}

fn refusal(plan: Plan, body: &Expr) -> Option<Refusal> {
    admit(plan, &region(body), &data(), (&module(), &lang())).err()
}

fn cert(kind: Rule) -> Cert {
    Cert { kind, span: span() }
}

#[test]
fn an_admitted_region_is_replaced_by_what_the_kernel_proves_equal() {
    let (program, body) = (module(), call(global("same"), local("v")));
    let laws = [law(Runs::Every)];
    let admitted = admit(
        plan(&laws, &[]),
        &region(&body),
        &data(),
        (&program, &lang()),
    )
    .expect("admitted");
    let by_law = cert(Rule::Lemma(
        "same_is_itself".into(),
        vec![Arg::Value(var("v"))],
    ));
    let check = |candidate: Term, proof: &Cert| {
        let found = admitted.statement(candidate, (&program, &lang()));
        let (statement, data) = found.expect("total");
        prove(&statement, proof, &data, &program, admitted.lemmas())
    };
    assert_eq!(check(var("v"), &by_law), Ok(()));
    assert_eq!(check(var("v"), &cert(Rule::Refl)), Ok(()));
    assert!(check(truth(), &cert(Rule::Refl)).is_err());
    assert_eq!(admitted.profile(), &PURE_VALUE);

    // the law is of `same`, and of no other function with its body
    let body = call(global("twin"), local("v"));
    let admitted = admit(
        plan(&laws, &[]),
        &region(&body),
        &data(),
        (&program, &lang()),
    )
    .expect("admitted");
    let found = admitted.statement(var("v"), (&program, &lang()));
    let (statement, data) = found.expect("total");
    let found = prove(&statement, &by_law, &data, &program, admitted.lemmas());
    assert!(found.is_err());
}

#[test]
fn a_pure_type_is_no_evidence_that_foreign_code_gives_one_value() {
    let refused = refusal(plan(&[], &[]), &call(global("measure"), local("v")));
    let Some(Refusal::Outside(refused)) = refused else {
        panic!("{refused:?}");
    };
    assert!(refused.why.contains("foreign"), "{}", refused.why);
}

#[test]
fn an_assumption_is_a_fact_only_where_the_source_establishes_it() {
    let (program, body) = (module(), local("v"));
    let assumes = ["v_is_true"];
    let plan = plan(&[], &assumes);
    let by_fact = cert(Rule::Fact("v_is_true".into()));

    let here = admit(plan, &region(&body), &data(), (&program, &lang())).expect("in the branch");
    let found = here.statement(truth(), (&program, &lang()));
    let (statement, types) = found.expect("total");
    assert_eq!(prove(&statement, &by_fact, &types, &program, &[]), Ok(()));

    // the same plan and the same expression, before the branch
    let outside = Region {
        facts: Vec::new(),
        ..region(&body)
    };
    assert_eq!(
        admit(plan, &outside, &data(), (&program, &lang())).err(),
        Some(Refusal::Assumption {
            name: "v_is_true".into()
        })
    );

    // a certificate that names a fact its plan did not
    let silent = admit(
        self::plan(&[], &[]),
        &region(&body),
        &data(),
        (&program, &lang()),
    )
    .expect("admitted");
    let found = silent.statement(truth(), (&program, &lang()));
    let (statement, types) = found.expect("total");
    let found = prove(&statement, &by_fact, &types, &program, &[]);
    assert!(matches!(found, Err(Failure::Invalid { .. })), "{found:?}");
}

#[test]
fn a_theorem_of_what_may_result_says_too_little_for_every_run() {
    let body = call(global("same"), local("v"));
    assert_eq!(refusal(plan(&[law(Runs::Every)], &[]), &body), None);
    assert_eq!(
        refusal(plan(&[law(Runs::May)], &[]), &body),
        Some(Refusal::Runs {
            law: "same_is_itself".into()
        })
    );
}

#[test]
fn a_profile_says_what_is_kept_and_nothing_about_the_region() {
    let outside = |body: &Expr| matches!(refusal(plan(&[], &[]), body), Some(Refusal::Outside(_)));
    assert_eq!(
        refusal(plan(&[], &[]), &call(global("same"), local("v"))),
        None
    );
    assert!(outside(&call(global("spin"), local("v"))));
    let unknown = |name: &str| {
        Some(Refusal::Unknown {
            local: name.to_owned(),
        })
    };
    assert_eq!(
        refusal(plan(&[], &[]), &call(local("f"), local("v"))),
        unknown("f")
    );
    assert_eq!(refusal(plan(&[], &[]), &local("job")), unknown("job"));
    assert_eq!(
        refusal(plan(&[], &[]), &local("w")),
        Some(Refusal::Unbound { local: "w".into() })
    );
    let later = Plan {
        profile: (PURE_VALUE.name, PURE_VALUE.version + 1),
        ..plan(&[], &[])
    };
    assert!(matches!(
        refusal(later, &local("v")),
        Some(Refusal::Profile { version: 2, .. })
    ));
}

#[test]
fn a_candidate_is_held_to_what_its_region_is() {
    let (program, body) = (module(), local("v"));
    let admitted =
        admit(plan(&[], &[]), &region(&body), &data(), (&program, &lang())).expect("admitted");
    let refused = |candidate: Term| admitted.statement(candidate, (&program, &lang())).err();
    assert_eq!(refused(app(def("same"), var("v"))), None);
    assert!(matches!(
        refused(app(def("spin"), var("v"))),
        Some(Refusal::Outside(_))
    ));
    assert!(matches!(
        refused(app(var("f"), var("v"))),
        Some(Refusal::Unknown { .. })
    ));
    assert!(matches!(
        refused(var("elsewhere")),
        Some(Refusal::Unbound { .. })
    ));
}

/// `match scrutinee with | pat -> body …`
pub(super) fn choice(scrutinee: Term, arms: Vec<(Pat, Term)>) -> Term {
    let arms = arms.into_iter().map(|(pat, body)| Arm { pat, body });
    Term::Match(Rc::new(scrutinee), arms.collect())
}

pub(super) fn pair(a: Term, b: Term) -> Term {
    app(app(Term::Con(tuple(2)), a), b)
}

pub(super) fn bool_pat(value: bool) -> Pat {
    Pat::Lit(Literal(Lit::Bool(value)))
}

/// The kernel finds them equal to `v`, all but the one without arms, since it
/// does not look at what they drop.
#[test]
fn what_a_candidate_drops_has_to_have_a_value_too() {
    let (program, body) = (module(), local("v"));
    let admitted =
        admit(plan(&[], &[]), &region(&body), &data(), (&program, &lang())).expect("admitted");
    let why = |dropped: Term| {
        let candidate = Term::Let("x".into(), Rc::new(dropped), Rc::new(var("v")));
        match admitted.statement(candidate, (&program, &lang())) {
            Ok((statement, data)) => {
                let proof = cert(Rule::Refl);
                assert_eq!(prove(&statement, &proof, &data, &program, &[]), Ok(()));
                String::new()
            }
            Err(Refusal::Outside(refused)) => refused.why,
            Err(refused) => panic!("{refused}"),
        }
    };
    let (yes, no) = (|| bool_pat(true), || bool_pat(false));
    let one = || Term::Lit(Literal(Lit::Int(1)));
    let text = || Term::Lit(Literal(Lit::String("a".into())));
    let name = |x: &str| Pat::Bind(x.into());
    let both = |a, b| Pat::Con(tuple(2), vec![a, b]);

    assert_eq!(
        why(choice(var("v"), vec![(yes(), one()), (no(), one())])),
        ""
    );
    assert_eq!(
        why(choice(
            one(),
            vec![
                (Pat::Lit(Literal(Lit::Int(1))), one()),
                (name("n"), var("n"))
            ]
        )),
        ""
    );
    assert_eq!(why(app(def("same"), pair(one(), text()))), "");
    let all = vec![
        (both(yes(), name("a")), var("a")),
        (both(no(), yes()), truth()),
        (both(Pat::Wild, no()), truth()),
    ];
    let part = || vec![all[0].clone(), all[1].clone()];
    assert_eq!(why(choice(pair(var("v"), var("v")), all.clone())), "");

    let open = "does not cover every value";
    assert!(why(choice(pair(var("v"), var("v")), part())).contains(open));
    assert!(why(choice(truth(), vec![(yes(), one())])).contains(open));
    assert!(
        why(choice(
            text(),
            vec![(Pat::Lit(Literal(Lit::String("a".into()))), one())]
        ))
        .contains(open)
    );
    assert!(why(choice(truth(), vec![])).contains(open));
    for wrong in [
        app(one(), var("v")),
        app(truth(), var("v")),
        choice(one(), vec![(yes(), one()), (Pat::Wild, one())]),
        choice(truth(), vec![(yes(), one()), (no(), text())]),
        app(def("same"), app(truth(), truth())),
    ] {
        assert!(why(wrong.clone()).contains("of type"), "{wrong:?}");
    }
    let itself = Term::Lam("f".into(), Rc::new(app(var("f"), var("f"))));
    assert!(why(itself).contains("infinite"));
    let twice = choice(
        pair(var("v"), one()),
        vec![(both(name("a"), name("a")), var("a"))],
    );
    assert!(why(twice).contains("twice"));
}

#[test]
fn a_candidate_has_the_type_of_its_region() {
    let (program, body) = (module(), local("v"));
    let admitted =
        admit(plan(&[], &[]), &region(&body), &data(), (&program, &lang())).expect("admitted");
    let refused = |candidate: Term| admitted.statement(candidate, (&program, &lang())).err();
    assert_eq!(refused(truth()), None);
    let number = refused(Term::Lit(Literal(Lit::Int(1))));
    assert!(matches!(number, Some(Refusal::Outside(_))), "{number:?}");
}

/// Each choice of the first half of the fields leaves another question about
/// the second half.
#[test]
fn a_match_that_takes_too_long_is_refused() {
    let (program, body) = (module(), local("v"));
    let admitted =
        admit(plan(&[], &[]), &region(&body), &data(), (&program, &lang())).expect("admitted");
    let why = |half: usize| {
        let tuple = tuple(2 * half);
        let scrutinee = (0..2 * half).fold(Term::Con(tuple.clone()), |f, _| app(f, var("v")));
        let arm = |known: &dyn Fn(usize) -> Option<bool>| {
            let fields = (0..2 * half).map(|at| known(at).map_or(Pat::Wild, bool_pat));
            (Pat::Con(tuple.clone(), fields.collect()), truth())
        };
        let pair = |at: usize, value: bool| {
            arm(&move |i| match i {
                _ if i == at => Some(true),
                _ if i == at + half => Some(value),
                _ => None,
            })
        };
        let mut arms: Vec<_> = (0..half)
            .flat_map(|at| [pair(at, true), pair(at, false)])
            .collect();
        arms.push(arm(&|i| (i < half).then_some(false)));
        match admitted.statement(choice(scrutinee, arms), (&program, &lang())) {
            Ok(_) => String::new(),
            Err(Refusal::Outside(refused)) => refused.why,
            Err(refused) => panic!("{refused}"),
        }
    };
    assert_eq!(why(4), "");
    assert!(why(20).contains("too long"), "{}", why(20));
}
