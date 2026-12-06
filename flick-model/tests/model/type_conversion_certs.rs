//! Independent conversion-certificate replay, kind positivity, matchability
//! subkinding, and `SNat`/`Vec` `replicate` in `flick-model`.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path as FsPath, PathBuf};
use std::rc::Rc;
use std::slice;

use flick_core::types::{self as fc, lang::Lang};
use flick_model::eval::{Machine, Outcome};
use flick_model::run;
use flick_model::syntax::{Lit, Name, Path, Term};
use flick_model::type_let::conversion::{
    ConvCert, Equation, Step, Verdict, check_conv, check_conv_with_budget, honest_cert,
};
use flick_model::type_let::kinds::{
    IndexKind, KindDecl, PositivityError, check_positivity, subkind,
};
use flick_model::type_let::{Body, Expr, Fun, Pat};
use flick_model::types::{Fields, Type, Var};

fn fixture(name: &str) -> PathBuf {
    FsPath::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/check/pass/types")
        .join(name)
}

fn call(module: &str, name: &str, args: &[Type]) -> Type {
    Type::Stuck(Fun::Named(Path::new(module, name)), Rc::from(args))
}

#[test]
fn honest_higher_order_map_row_and_blocked_certificates_verify() {
    let modules =
        run::compile(&fixture("vec_replicate.fl")).expect("flick-core accepts vec_replicate.fl");
    let decls = run::decls(&modules);
    let m = "App.VecReplicate";
    let nil = Type::con("$index", "Nil");
    let cons = |h: Type, t: Type| Type::app(Type::app(Type::con("$index", "Cons"), h), t);
    let yes = Type::con(m, "Yes");
    let no = Type::con(m, "No");
    let n = |v: i128| Type::con("$index", &v.to_string());

    // Closed higher-order boolean map: `Map Not [Yes, No] ~ [No, Yes]`.
    let lhs = call(
        m,
        "Map",
        &[
            call(m, "Not", &[]),
            cons(yes.clone(), cons(no.clone(), nil.clone())),
        ],
    );
    let rhs = cons(no.clone(), cons(yes.clone(), nil.clone()));
    assert_eq!(
        check_conv(&honest_cert(&decls, lhs.clone(), rhs)),
        Verdict::Proved
    );
    assert_eq!(
        check_conv(&honest_cert(&decls, lhs, cons(yes, cons(no, nil)))),
        Verdict::Disproved
    );

    // Abstract `Map Id xs`: equal to itself, `Unproved` against `xs`.
    let xs = Type::Var(Var::Named("xs".into()));
    let blocked = call(m, "Map", &[call(m, "Id", &[]), xs.clone()]);
    assert_eq!(
        check_conv(&honest_cert(&decls, blocked.clone(), blocked.clone())),
        Verdict::Proved
    );
    assert_eq!(
        check_conv(&honest_cert(&decls, blocked, xs)),
        Verdict::Unproved
    );

    // Computed `Nat` index on `Vec`: `Vec (Add 1 2) String ~ Vec 3 String`.
    let vec_con = Type::con(m, "Vec");
    let string = Type::con("Prelude", "String");
    let vec_sum = Type::app(
        Type::app(vec_con.clone(), call(m, "Add", &[n(1), n(2)])),
        string.clone(),
    );
    let vec_three = Type::app(Type::app(vec_con, n(3)), string);
    assert_eq!(
        check_conv(&honest_cert(&decls, vec_sum, vec_three)),
        Verdict::Proved
    );

    // Closed `Row.MapTypes` over a transparent alias `User`.
    let row_mods =
        run::compile(&fixture("row_functions.fl")).expect("flick-core accepts row_functions.fl");
    let row_decls = run::decls(&row_mods);
    let patch_user = Type::app(
        call("App.RowFunctions", "Patch", &[]),
        Type::con("App.RowFunctions", "User"),
    );
    let expected_user = Type::Record(Fields {
        fields: BTreeMap::from([
            (
                Name::from("id"),
                Type::app(Type::con("Prelude", "Option"), Type::con("Prelude", "Int")),
            ),
            (
                Name::from("display"),
                Type::app(
                    Type::con("Prelude", "Option"),
                    Type::con("Prelude", "String"),
                ),
            ),
        ]),
        tail: None,
        excluded: BTreeSet::new(),
    });
    assert_eq!(
        check_conv(&honest_cert(&row_decls, patch_user, expected_user)),
        Verdict::Proved
    );
}

#[test]
fn unselected_vs_selected_domain_stops_and_budget_exhaustion() {
    let source = r"module App.CertStops exposing (Truth(..), If, Patch, Pred, Count)
kind Truth = Yes | No

type If : forall k. Truth -> k -> k -> k
type let If b yes no = if b then yes else no

type Patch : Type -> Type
type let Patch = Row.MapTypes Option

type Pred : Nat -> Nat
type let Pred n = n - 1

type Count : Nat -> Nat
type let rec Count n =
  match n with
  | 0 -> 0
  | Succ m -> Count m
";
    let modules = run::compile_source(source).expect("flick-core accepts definitions");
    let decls = run::decls(&modules);
    let m = "App.CertStops";
    let int = Type::con("Prelude", "Int");
    let patch_int = Type::app(call(m, "Patch", &[]), int.clone());
    let yes = Type::con(m, "Yes");
    let no = Type::con(m, "No");
    let n = |v: i128| Type::con("$index", &v.to_string());

    // Unselected `Patch Int` inside `If Yes Int (Patch Int)` never runs.
    let unselected = call(m, "If", &[yes, int.clone(), patch_int.clone()]);
    assert_eq!(
        check_conv(&honest_cert(&decls, unselected, int.clone())),
        Verdict::Proved
    );

    // Selected `Patch Int` inside `If No Int (Patch Int)` stops outside domain.
    let selected = call(m, "If", &[no, int.clone(), patch_int.clone()]);
    assert!(matches!(
        check_conv(&honest_cert(&decls, selected, int)),
        Verdict::OutsideDomain(_)
    ));

    // Reflexive `Patch Int ~ Patch Int` and `Pred 0 ~ Pred 0` fail before reflexivity.
    assert!(matches!(
        check_conv(&honest_cert(&decls, patch_int.clone(), patch_int)),
        Verdict::OutsideDomain(_)
    ));
    let pred_zero = call(m, "Pred", &[n(0)]);
    assert!(matches!(
        check_conv(&honest_cert(&decls, pred_zero.clone(), pred_zero)),
        Verdict::OutsideDomain(_)
    ));

    // Budget exhaustion proves nothing, even on identical sides.
    let count_many = call(m, "Count", &[n(200)]);
    let cert = honest_cert(&decls, count_many.clone(), count_many);
    assert_eq!(
        check_conv_with_budget(&cert, 50, 500),
        Verdict::BudgetExhausted
    );
}

const FORGE_SOURCE: &str = r"module App.Forge exposing (Truth(..), Not, Pick, Add, First)
import Row exposing (Some, None)
kind Truth = Yes | No

type Not : Truth -> Truth
type let Not t = if t then No else Yes

type Pick : Nat -> Truth
type let Pick n =
  match n with
  | 0 -> No
  | _ -> Yes

type Add : Nat -> Nat -> Nat
type let Add a b = a + b

type First : Symbol -> Option Char
type let First s =
  match Symbol.Uncons s with
  | None -> None
  | Some (c, _) -> Some c
";

#[test]
fn forged_conversion_digests_and_non_terminating_equations_are_rejected() {
    let modules = run::compile_source(FORGE_SOURCE).expect("flick-core accepts definitions");
    let decls = run::decls(&modules);
    let m = "App.Forge";
    let yes = Type::con(m, "Yes");
    let no = Type::con(m, "No");
    let n = |v: i128| Type::con("$index", &v.to_string());

    // 1. Stale / forged digest.
    let mut bad_digest = honest_cert(&decls, call(m, "Not", slice::from_ref(&yes)), no.clone());
    bad_digest.equations[0].digest = "0000000000000000".into();
    assert!(matches!(
        check_conv(&bad_digest),
        Verdict::InvalidCertificate(why) if why.contains("digest")
    ));

    // 2. Swapped equation body with stale digest.
    let mut swapped = honest_cert(&decls, call(m, "Not", slice::from_ref(&yes)), no);
    let pick_body = swapped
        .equations
        .iter()
        .find(|e| &*e.path.name == "Pick")
        .expect("Pick")
        .body
        .clone();
    swapped
        .equations
        .iter_mut()
        .find(|e| &*e.path.name == "Not")
        .expect("Not")
        .body = pick_body;
    assert!(matches!(
        check_conv(&swapped),
        Verdict::InvalidCertificate(why) if why.contains("digest")
    ));

    // 3. Non-terminating recursive equation injected with a matching digest.
    let loop_path = Path::new(m, "Loop");
    let loop_body = Rc::new(Body {
        params: vec![Pat::Var],
        expr: Expr::App(
            Box::new(Expr::Let(loop_path.clone())),
            Box::new(Expr::Var(0)),
        ),
    });
    let bad_rec = ConvCert {
        sides: [n(0), n(0)],
        equations: vec![Equation::new(loop_path, loop_body, true)],
        aliases: Vec::new(),
        trace: [Vec::new(), Vec::new()],
    };
    assert!(matches!(
        check_conv(&bad_rec),
        Verdict::InvalidCertificate(why) if why.contains("structural descent")
    ));
}

#[test]
fn forged_conversion_traces_and_missing_equations_are_rejected() {
    let modules = run::compile_source(FORGE_SOURCE).expect("flick-core accepts definitions");
    let decls = run::decls(&modules);
    let m = "App.Forge";
    let yes = Type::con(m, "Yes");
    let no = Type::con(m, "No");
    let n = |v: i128| Type::con("$index", &v.to_string());

    let mut forged_branch = honest_cert(&decls, call(m, "Not", slice::from_ref(&yes)), no.clone());
    for step in &mut forged_branch.trace[0] {
        if let Step::Branch(b) = step {
            *b = !*b;
        }
    }
    assert!(matches!(
        check_conv(&forged_branch),
        Verdict::InvalidCertificate(_)
    ));

    let mut forged_arm = honest_cert(&decls, call(m, "Pick", &[n(3)]), yes.clone());
    for step in &mut forged_arm.trace[0] {
        if let Step::Arm(i) = step {
            *i = 0;
        }
    }
    assert!(matches!(
        check_conv(&forged_arm),
        Verdict::InvalidCertificate(_)
    ));

    let mut forged_op = honest_cert(&decls, call(m, "Add", &[n(3), n(4)]), n(7));
    for step in &mut forged_op.trace[0] {
        if let Step::Op(fc::Op::Add, v) = step {
            *v = n(8);
        }
    }
    assert!(matches!(
        check_conv(&forged_op),
        Verdict::InvalidCertificate(_)
    ));

    let sym_ab = Type::con("$index", "\"ab\"");
    let some_a = Type::app(Type::con("Row", "Some"), Type::con("$index", "'a'"));
    let mut forged_prim = honest_cert(&decls, call(m, "First", &[sym_ab]), some_a);
    for step in &mut forged_prim.trace[0] {
        if let Step::Prim(Lang::SymbolUncons, v) = step {
            *v = Type::con("Row", "None");
        }
    }
    assert!(matches!(
        check_conv(&forged_prim),
        Verdict::InvalidCertificate(_)
    ));

    let mut missing_eqs = honest_cert(&decls, call(m, "Not", &[yes]), no);
    missing_eqs.equations.clear();
    assert!(matches!(
        check_conv(&missing_eqs),
        Verdict::InvalidCertificate(_)
    ));
}

#[test]
fn strict_positivity_rejects_bad_and_contra_bad_while_accepting_positive_kinds() {
    let safety =
        run::compile(&fixture("type_safety.fl")).expect("flick-core accepts type_safety.fl");
    let decls = run::decls(&safety);
    assert!(decls.kind_positivity_errors.is_empty());
    assert!(
        decls
            .kind_decls
            .contains_key(&Path::new("App.TypeSafety", "Good"))
    );

    let p = |n: &str| Path::new("App.BadKinds", n);
    let truth = IndexKind::Named(p("Truth"));
    let bad = KindDecl {
        path: p("Bad"),
        params: Vec::new(),
        members: vec![(
            Name::from("Roll"),
            vec![IndexKind::arrow(IndexKind::Named(p("Bad")), truth.clone())],
        )],
    };
    assert_eq!(
        check_positivity(&[bad], &HashMap::new()),
        Err(vec![PositivityError::NegativeArrow {
            kind: p("Bad"),
            culprit: p("Bad"),
        }])
    );

    let contra = KindDecl {
        path: p("Contra"),
        params: vec![Name::from("k")],
        members: vec![(
            Name::from("Contra"),
            vec![IndexKind::arrow(IndexKind::Var(Name::from("k")), truth)],
        )],
    };
    let indirect = KindDecl {
        path: p("Indirect"),
        params: Vec::new(),
        members: vec![(
            Name::from("Roll"),
            vec![IndexKind::App(
                Box::new(IndexKind::Named(p("Contra"))),
                Box::new(IndexKind::Named(p("Indirect"))),
            )],
        )],
    };
    assert_eq!(
        check_positivity(&[contra, indirect], &HashMap::new()),
        Err(vec![PositivityError::NonPositiveParam {
            kind: p("Indirect"),
            culprit: p("Indirect"),
            container: p("Contra"),
            param: Name::from("k"),
        }])
    );

    let ctor_arrow = IndexKind::arrow(IndexKind::Type, IndexKind::Type);
    let fun_arrow = IndexKind::fun(IndexKind::Type, IndexKind::Type);
    assert!(subkind(&ctor_arrow, &fun_arrow));
    assert!(!subkind(&fun_arrow, &ctor_arrow));
}

#[test]
fn snat_vec_replicate_checks_and_evaluates_in_the_model() {
    let modules =
        run::compile(&fixture("vec_replicate.fl")).expect("flick-core accepts vec_replicate.fl");
    let program = run::program(&modules);
    let errors = run::check(&modules, &program);
    assert!(errors.is_empty(), "{errors:#?}");

    let call_head = Term::app(
        Term::Global(Path::new("App.VecReplicate", "head")),
        Term::Global(Path::new("App.VecReplicate", "tripled")),
    );
    let outcome = Machine::new(&program, 10_000).run(call_head);
    assert!(
        matches!(&outcome, Outcome::Value(Term::Lit(Lit::String(s))) if &**s == "ok"),
        "{outcome:?}"
    );
}
