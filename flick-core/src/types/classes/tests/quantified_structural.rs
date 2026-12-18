use super::{Dict, check_all};
use crate::diagnostics::{Code, Severity, codes};
use crate::ir::tests::lower_text;
use crate::types::classes::Outcome;
use crate::types::elem::Elem;
use crate::types::lang::Lang;
use crate::types::ty::{Row, Type};
use crate::types::unify::test_checker::with_source;

fn error_codes(modules: &[(&str, &str)]) -> Vec<(Code, String)> {
    let (diags, _) = check_all(modules);
    diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.code, d.message))
        .collect()
}

const DIRECT_PROBE_SRC: &str = r"
module Probe exposing (..)

class (forall a. Eq a => Eq (a, Int)) => PairIntEq m =
  pair_tag : m -> String

class (forall a. Eq a => Eq (Int, a)) => IntPairEq m =
  int_pair_tag : m -> String

class (forall a b. (Eq a, Eq b) => Eq (a, b)) => PairAnyEq m =
  pair_any_tag : m -> String

class (forall a. Eq a => Eq (a, a)) => PairSameEq m =
  pair_same_tag : m -> String

class (forall a. Eq a => Eq { k : a; v : Int }) => RecIntEq m =
  rec_tag : m -> String

class (forall a. Ord a => Ord (a, Int)) => PairIntOrd m =
  ord_tag : m -> String
";

const SHARED_SOURCE_DEFS: &str = r"
type Tag a = Tag Int

instance Eq (Tag a) =
  let eq (Tag x) (Tag y) = eq x y

make_tag : a -> Tag a
let make_tag _ = Tag 0

use_tag : Tag a -> a -> Unit
let use_tag _ _ = ()

type CovBox a = CovBox (Int, a)

instance Eq (CovBox a) =
  let eq (CovBox (x, _)) (CovBox (y, _)) = eq x y

make_box : a -> CovBox a
let make_box x = CovBox (1, x)

class (forall a. Eq a => Eq (a, Tag Int)) => PairTagEq m =
  pair_tag : m -> String

class (forall a. Eq a => Eq { left : a; right : Tag Int }) => RecTagEq m =
  rec_tag : m -> String

class (forall a. Eq a => Eq (a, CovBox (Unit ->{Async} Unit))) => VarBoxEq m =
  var_tag : m -> String

class (forall a. Ord a => Ord (a, Tag Int)) => PairTagOrd m =
  pair_ord_tag : m -> String

class Determine k v | k -> v =
  det : k -> v

instance Determine Unit Int =
  let det () = 1

service Other =
  ping : Unit ->{} Unit
";

#[test]
fn direct_solver_defers_tuple_and_record_on_unknown_quant() {
    with_source(DIRECT_PROBE_SRC, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);

        let marker = Type::lang(Lang::Unit);
        let pair_int_given = Type::app(Type::con("Probe", "PairIntEq"), marker.clone());
        let int_pair_given = Type::app(Type::con("Probe", "IntPairEq"), marker.clone());
        let rec_int_given = Type::app(Type::con("Probe", "RecIntEq"), marker);

        let b_meta = checker.fresh();
        let eq_b = Type::app(Type::lang(Lang::Eq), b_meta.clone());
        let tuple_wanted = Type::app(
            Type::lang(Lang::Eq),
            Type::Tuple(vec![Type::lang(Lang::String), b_meta.clone()]),
        );

        // Tuple `Eq (String, ?b)` with `forall a. Eq a => Eq (a, Int)` and `Eq ?b`:
        // defers (`Stuck`), conflicts on `?b := Int`, retains structural on `?b := Bool`.
        for givens in [
            vec![pair_int_given.clone(), eq_b.clone()],
            vec![eq_b.clone(), pair_int_given.clone()],
        ] {
            assert!(
                matches!(checker.entails(&tuple_wanted, &givens), Outcome::Stuck),
                "unresolved potential overlap must defer rather than commit structural dict"
            );
            let _ = checker.inference_trial(|this| {
                this.unify(&b_meta, &Type::lang(Lang::Int))
                    .expect("unify ?b := Int");
                let after = this.entails(&tuple_wanted, &givens);
                assert!(
                    matches!(after, Outcome::Conflict(_, ref paths, _) if paths.len() == 2),
                    "matching refinement ?b := Int must emit Conflict: {after:?}"
                );
                Err::<(), _>(())
            });
            let _ = checker.inference_trial(|this| {
                this.unify(&b_meta, &Type::lang(Lang::Bool))
                    .expect("unify ?b := Bool");
                let after = this.entails(&tuple_wanted, &givens);
                assert!(
                    matches!(after, Outcome::Solved(Dict::Structural { ref class, ref fields }) if class == "Eq" && fields.len() == 2),
                    "disjoint refinement ?b := Bool must resolve structurally: {after:?}"
                );
                Err::<(), _>(())
            });
        }

        // Non-overlapping `Match::No` resolves structurally immediately.
        let disjoint_outcome = checker.entails(&tuple_wanted, &[int_pair_given, eq_b.clone()]);
        assert!(
            matches!(disjoint_outcome, Outcome::Solved(Dict::Structural { ref class, ref fields }) if class == "Eq" && fields.len() == 2),
            "Match::No must not defer or conflict: {disjoint_outcome:?}"
        );

        // Closed record `Eq { k : String; v : ?b }`.
        let rec_wanted = Type::app(
            Type::lang(Lang::Eq),
            Type::Record(Row::closed(vec![
                (Elem::named("k"), Type::lang(Lang::String)),
                (Elem::named("v"), b_meta.clone()),
            ])),
        );
        let rec_givens = [rec_int_given, eq_b];
        assert!(matches!(
            checker.entails(&rec_wanted, &rec_givens),
            Outcome::Stuck
        ));
        let _ = checker.inference_trial(|this| {
            this.unify(&b_meta, &Type::lang(Lang::Int))
                .expect("unify record ?b := Int");
            assert!(matches!(
                this.entails(&rec_wanted, &rec_givens),
                Outcome::Conflict(_, ref paths, _) if paths.len() == 2
            ));
            Err::<(), _>(())
        });
        let _ = checker.inference_trial(|this| {
            this.unify(&b_meta, &Type::lang(Lang::Bool))
                .expect("unify record ?b := Bool");
            assert!(matches!(
                this.entails(&rec_wanted, &rec_givens),
                Outcome::Solved(Dict::Structural { ref class, ref fields }) if class == "Eq" && fields.len() == 2
            ));
            Err::<(), _>(())
        });
    });
}

#[test]
fn direct_solver_preserves_ordinary_given_precedence_repeated_var_and_transitive_ord() {
    with_source(DIRECT_PROBE_SRC, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);

        let marker = Type::lang(Lang::Unit);
        let pair_int_given = Type::app(Type::con("Probe", "PairIntEq"), marker.clone());
        let pair_any_given = Type::app(Type::con("Probe", "PairAnyEq"), marker.clone());
        let pair_same_given = Type::app(Type::con("Probe", "PairSameEq"), marker.clone());
        let pair_ord_given = Type::app(Type::con("Probe", "PairIntOrd"), marker);

        let b_meta = checker.fresh();
        let eq_b = Type::app(Type::lang(Lang::Eq), b_meta.clone());
        let tuple_wanted = Type::app(
            Type::lang(Lang::Eq),
            Type::Tuple(vec![Type::lang(Lang::String), b_meta.clone()]),
        );
        let eq_string_int = Type::app(
            Type::lang(Lang::Eq),
            Type::Tuple(vec![Type::lang(Lang::String), Type::lang(Lang::Int)]),
        );

        // Ordinary-given precedence under both `Match::Unknown` and `Match::Yes`
        // quantified heads in either constraint order.
        for quant_given in [&pair_int_given, &pair_any_given] {
            for givens in [
                vec![quant_given.clone(), eq_string_int.clone(), eq_b.clone()],
                vec![eq_string_int.clone(), quant_given.clone(), eq_b.clone()],
            ] {
                assert!(matches!(
                    checker.entails(&tuple_wanted, &givens),
                    Outcome::Stuck
                ));
                let _ = checker.inference_trial(|this| {
                    this.unify(&b_meta, &Type::lang(Lang::Int))
                        .expect("unify ?b := Int");
                    assert!(matches!(
                        this.entails(&tuple_wanted, &givens),
                        Outcome::Solved(Dict::Given(_))
                    ));
                    Err::<(), _>(())
                });
            }
            let pre_refined = checker.entails(
                &eq_string_int,
                &[quant_given.clone(), eq_string_int.clone()],
            );
            assert!(matches!(pre_refined, Outcome::Solved(Dict::Given(_))));
        }

        // Repeated head variable `forall a. Eq a => Eq (a, a)` and transitive
        // quantified superclass `Ord (a, Int)` -> `Eq (a, Int)`.
        for (quant, match_ty) in [
            (pair_same_given, Type::lang(Lang::String)),
            (pair_ord_given, Type::lang(Lang::Int)),
        ] {
            let givens = [quant, eq_b.clone()];
            assert!(matches!(
                checker.entails(&tuple_wanted, &givens),
                Outcome::Stuck
            ));
            let _ = checker.inference_trial(|this| {
                this.unify(&b_meta, &match_ty).expect("unify matching ty");
                assert!(matches!(
                    this.entails(&tuple_wanted, &givens),
                    Outcome::Conflict(..)
                ));
                Err::<(), _>(())
            });
            let _ = checker.inference_trial(|this| {
                this.unify(&b_meta, &Type::lang(Lang::Bool))
                    .expect("unify disjoint Bool");
                assert!(matches!(
                    this.entails(&tuple_wanted, &givens),
                    Outcome::Solved(Dict::Structural { .. })
                ));
                Err::<(), _>(())
            });
        }
    });
}

const MUST_EMIT_C003: &[(&str, &str)] = &[
    (
        "tuple early local fn refined to Int",
        r#"
bad : PairTagEq m => m -> Bool
let bad _ =
  let check = fun x -> eq ("a", make_tag x) ("a", make_tag x)
  check (1 : Int)
"#,
    ),
    (
        "tuple pre-refined Int",
        r#"
bad : PairTagEq m => m -> Bool
let bad _ = eq ("a", make_tag (1 : Int)) ("a", make_tag (1 : Int))
"#,
    ),
    (
        "tuple numeric literal defaulting to Int",
        r#"
bad : PairTagEq m => m -> Bool
let bad _ = eq ("a", make_tag 1) ("a", make_tag 1)
"#,
    ),
    (
        "tuple early before FD refinement in single pass",
        r#"
bad : PairTagEq m => m -> Bool
let bad _ =
  let f = fun (t : Tag _) ->
    (eq ("a", t) ("a", t), use_tag t (det ()))
  match f (Tag 0) with
  | (b, _) -> b
"#,
    ),
    (
        "tuple FD refinement before eq in single pass",
        r#"
bad : PairTagEq m => m -> Bool
let bad _ =
  let f = fun (t : Tag _) ->
    (use_tag t (det ()), eq ("a", t) ("a", t))
  match f (Tag 0) with
  | (_, b) -> b
"#,
    ),
    (
        "closed record early refined to Int",
        r#"
bad : RecTagEq m => m -> Bool
let bad _ =
  let check = fun x ->
    let t = make_tag x
    eq { left = "a"; right = t } { left = "a"; right = t }
  check (1 : Int)
"#,
    ),
    (
        "closed record reversed field order early refined to Int",
        r#"
bad : RecTagEq m => m -> Bool
let bad _ =
  let check = fun x ->
    let t = make_tag x
    eq { right = t; left = "a" } { right = t; left = "a" }
  check (1 : Int)
"#,
    ),
    (
        "variance-aware head early refined to pure function",
        r#"
bad : VarBoxEq m => m -> Bool
let bad _ =
  let check = fun x -> eq ("a", make_box x) ("a", make_box x)
  check (fun () -> ())
"#,
    ),
    (
        "variance-aware head pre-refined to pure function",
        r#"
bad : VarBoxEq m => m -> Bool
let bad _ =
  let b : CovBox (Unit -> Unit) = make_box (fun () -> ())
  eq ("a", b) ("a", b)
"#,
    ),
    (
        "transitive quantified Ord -> Eq early refined to Int",
        r#"
bad : PairTagOrd m => m -> Bool
let bad _ =
  let check = fun x -> eq ("a", make_tag x) ("a", make_tag x)
  check (1 : Int)
"#,
    ),
];

#[test]
fn source_matching_refinements_emit_c003_and_never_lower_to_ir() {
    for &(label, body) in MUST_EMIT_C003 {
        let src = format!("module App.Conflict exposing (..)\n{SHARED_SOURCE_DEFS}\n{body}");
        let errs = error_codes(&[("App.Conflict", &src)]);
        assert!(
            errs.iter().any(|(c, _)| *c == codes::C003),
            "{label}: expected FLICK-C003, got {errs:?}"
        );
        assert!(
            lower_text("App.Conflict", &src).is_err(),
            "{label}: conflicting module must never lower a premature structural dict to IR"
        );
    }
}

#[test]
fn source_unresolved_meta_emits_c002_and_disjoint_cases_resolve_structurally() {
    let unresolved_src = format!(
        "module App.Stuck exposing (..)\n{SHARED_SOURCE_DEFS}\n\
         stuck : PairTagEq m => m -> Bool\n\
         let stuck _ = eq (\"a\", Tag 1) (\"a\", Tag 1)\n"
    );
    let stuck_errs = error_codes(&[("App.Stuck", &unresolved_src)]);
    assert!(
        stuck_errs.iter().any(|(c, _)| *c == codes::C002),
        "unresolved potentially overlapping structural goal must emit FLICK-C002: {stuck_errs:?}"
    );
    assert!(lower_text("App.Stuck", &unresolved_src).is_err());

    let pass_src = format!(
        r#"module App.Disjoint exposing (..)
{SHARED_SOURCE_DEFS}

class (forall a. Eq a => Eq (Int, a)) => IntPairEq m =
  int_pair_tag : m -> String

disjoint_tuple_bool : PairTagEq m => m -> Bool
let disjoint_tuple_bool _ =
  let check = fun x -> eq ("a", make_tag x) ("a", make_tag x)
  check true

disjoint_tuple_float : PairTagEq m => m -> Bool
let disjoint_tuple_float _ = eq ("a", make_tag 1.5) ("a", make_tag 1.5)

disjoint_record_bool : RecTagEq m => m -> Bool
let disjoint_record_bool _ =
  let check = fun x ->
    let t = make_tag x
    eq {{ left = "a"; right = t }} {{ left = "a"; right = t }}
  check true

disjoint_variance_int : VarBoxEq m => m -> Bool
let disjoint_variance_int _ =
  let check = fun x -> eq ("a", make_box x) ("a", make_box x)
  check (42 : Int)

disjoint_variance_other_service : VarBoxEq m => m -> Bool
let disjoint_variance_other_service _ =
  let check = fun x -> eq ("a", make_box x) ("a", make_box x)
  other_fn : Unit ->{{Other}} Unit
  let other_fn () = Other.ping ()
  check other_fn

disjoint_variance_safe_use_capture : forall s m. (VarBoxEq m, Eq ((CovBox ((Unit -> Unit)^{{s}}))^{{s}})) => m -> (CovBox ((Unit -> Unit)^{{s}}))^{{s}} -> Bool
let disjoint_variance_safe_use_capture _ b = eq ("a", b) ("a", b)

match_no_retains_polymorphism : IntPairEq m => m -> (Bool, Bool)
let match_no_retains_polymorphism _ =
  let check = fun x -> eq ("a", make_tag x) ("a", make_tag x)
  (check (1 : Int), check true)

ordinary_given_wins_ab : (PairTagEq m, Eq (String, Tag Int)) => m -> Bool
let ordinary_given_wins_ab _ =
  let check = fun x -> eq ("a", make_tag x) ("a", make_tag x)
  check (1 : Int)

ordinary_given_wins_ba : (Eq (String, Tag Int), PairTagEq m) => m -> Bool
let ordinary_given_wins_ba _ =
  let check = fun x -> eq ("a", make_tag x) ("a", make_tag x)
  check (1 : Int)
"#
    );
    let (diags, dicts) = check_all(&[("App.Disjoint", &pass_src)]);
    let errors: Vec<_> = diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(
        errors.is_empty(),
        "disjoint and ordinary-given cases must pass: {errors:?}"
    );
    let structural_count = dicts
        .iter()
        .filter(|d| matches!(d, Dict::Structural { class, .. } if class == "Eq"))
        .count();
    assert!(
        structural_count >= 7,
        "expected structural Eq dictionaries for all disjoint cases, got {structural_count}: {dicts:?}"
    );
    let given_count = dicts
        .iter()
        .filter(|d| matches!(d, Dict::Given(name) if name == "Eq (String, Tag Int)"))
        .count();
    assert_eq!(
        given_count, 2,
        "both given orders must select the ordinary given `Eq (String, Tag Int)`: {dicts:?}"
    );
}

#[test]
fn reversed_declaration_and_given_orders_produce_identical_outcomes() {
    let class_a = r"
class (forall a. Eq a => Eq (a, Tag Int)) => PairTagEq m =
  pair_tag : m -> String
";
    let class_b = r"
class (forall a. Eq a => Eq (Int, a)) => IntPairEq m =
  int_pair_tag : m -> String
";
    let base = r"
type Tag a = Tag Int

instance Eq (Tag a) =
  let eq (Tag x) (Tag y) = eq x y

make_tag : a -> Tag a
let make_tag _ = Tag 0
";

    let mut conflict_results = Vec::new();
    let mut disjoint_results = Vec::new();
    for (decl_first, decl_second) in [(class_a, class_b), (class_b, class_a)] {
        for given_sig in ["(PairTagEq m, IntPairEq m)", "(IntPairEq m, PairTagEq m)"] {
            let conflict_src = format!(
                r#"module App.OrderConflict exposing (..)
{base}
{decl_first}
{decl_second}
check_conflict : {given_sig} => m -> Bool
let check_conflict _ =
  let run = fun x -> eq ("a", make_tag x) ("a", make_tag x)
  run (1 : Int)
"#
            );
            let errs = error_codes(&[("App.OrderConflict", &conflict_src)]);
            assert!(
                errs.iter().any(|(c, _)| *c == codes::C003),
                "conflict must report FLICK-C003 regardless of order: {errs:?}"
            );
            conflict_results.push(errs);

            let disjoint_src = format!(
                r#"module App.OrderDisjoint exposing (..)
{base}
{decl_first}
{decl_second}
check_disjoint : {given_sig} => m -> Bool
let check_disjoint _ =
  let run = fun x -> eq ("a", make_tag x) ("a", make_tag x)
  run true
"#
            );
            let (diags, dicts) = check_all(&[("App.OrderDisjoint", &disjoint_src)]);
            let errs: Vec<_> = diags
                .into_iter()
                .filter(|d| d.severity == Severity::Error)
                .collect();
            assert!(
                errs.is_empty(),
                "disjoint refinement must succeed regardless of order: {errs:?}"
            );
            disjoint_results.push(dicts);
        }
    }
    for other in &conflict_results[1..] {
        assert_eq!(other, &conflict_results[0]);
    }
    for other in &disjoint_results[1..] {
        assert_eq!(other, &disjoint_results[0]);
    }
}
