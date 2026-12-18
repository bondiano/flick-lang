use std::slice;

use super::{Dict, check_all};
use crate::diagnostics::{Code, Severity, codes};
use crate::types::Checker;
use crate::types::classes::Outcome;
use crate::types::lang::Lang;
use crate::types::ty::Type;
use crate::types::unify::test_checker::with_source;

pub(super) fn error_codes(modules: &[(&str, &str)]) -> Vec<(Code, String)> {
    let (diags, _) = check_all(modules);
    diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.code, d.message))
        .collect()
}

pub(super) const PROBE_BASE: &str = r"
module Probe exposing (..)

type T x = T x
type User = User
type Admin = Admin
type LeftTag = LeftTag
type RightTag = RightTag
type Mid = Mid
type Out = Out

class P x =
  p_tag : x -> Int

class P x => SubP x =
  sub_p_tag : x -> Int

class Q x =
  q_tag : x -> String

class Collection c a | c -> a =
  element : c -> a

class Collection c a => SubColl c a | c -> a =
  sub_element : c -> a

class (forall x. P x => Collection (T x) Int) => HasP m =
  has_p : m -> Int

class (forall y. P y => Collection (T y) Int) => HasPAlpha m =
  has_p_alpha : m -> Int

class (forall x. Q x => Collection (T x) String) => HasQ m =
  has_q : m -> String

class (forall x. Q x => Collection (T x) Int) => HasQInt m =
  has_q_int : m -> Int

class (forall x. SubP x => SubColl (T x) Int) => HasSubCollInt m =
  has_sub_int : m -> Int

class (forall x. SubP x => SubColl (T x) String) => HasSubCollStr m =
  has_sub_str : m -> String

class Base a s | a -> s =
  base : a -> s

class Base2 a s | a -> s =
  base2 : a -> s

class (forall a s. Base a s => Collection (T a) s) => HasFdVar m =
  has_fd_var : m -> Int

class (forall a s. Base a s => Collection (T a) (List s)) => HasFdList m =
  has_fd_list : m -> Int

class (forall a s. Base2 a s => Collection (T a) (List s)) => HasFdList2 m =
  has_fd_list2 : m -> Int

class BaseHkt a (f : Type -> Type) | a -> f =
  base_hkt : a -> f Int

class CollHkt c a | c -> a =
  coll_hkt : c -> a

class (forall a (f : Type -> Type). BaseHkt a f => CollHkt (T a) (f Int)) => HasFdHkt m =
  has_fd_hkt : m -> Int

class Pair c a b | c -> a b =
  pair_elems : c -> (a, b)

class (forall x. P x => Pair (T x) Int String) => HasPairP m =
  has_pair_p : m -> Int

class Marked c a tag | c -> a =
  marked : c -> tag -> a

class (forall x. P x => Marked (T x) Int LeftTag) => HasMarkedLeft m =
  has_marked_left : m -> Int

class (forall x. Q x => Marked (T x) Int RightTag) => HasMarkedRightInt m =
  has_marked_right_int : m -> Int

class (forall x. Q x => Marked (T x) String RightTag) => HasMarkedRightStr m =
  has_marked_right_str : m -> Int

class Chain a b c | a -> b, b -> c =
  chain_op : a -> (b, c)

class (forall x. P x => Chain (T x) Int String) => HasChain m =
  has_chain : m -> Int

class Indep l r out | l -> out, r -> out =
  indep_op : l -> r -> out

class (forall x. P x => Indep (T x) LeftTag Int) => HasIndepL m =
  has_indep_l : m -> Int

class (forall y. Q y => Indep RightTag (T y) String) => HasIndepR m =
  has_indep_r : m -> Int
";

fn probe_outcome_key(checker: &Checker<'_>, outcome: &Outcome) -> String {
    match outcome {
        Outcome::Solved(dict) => format!("Solved({dict:?})"),
        Outcome::Stuck => "Stuck".to_owned(),
        Outcome::Missing(ty, reason) => format!("Missing({}, {reason:?})", checker.show(ty)),
        Outcome::Conflict(ty, paths, _) => format!("Conflict({}, {paths:?})", checker.show(ty)),
        Outcome::Budget(chain) => format!("Budget({})", chain.len()),
    }
}

pub(super) fn assert_symmetric_conflict(
    checker: &mut Checker<'_>,
    label: &str,
    build_wanted: impl Fn(&mut Checker<'_>, Type) -> Type,
    left: &Type,
    right: &Type,
) {
    let m1 = checker.fresh();
    let w1 = build_wanted(checker, m1.clone());
    let r1 = checker.entails(&w1, &[left.clone(), right.clone()]);
    assert_eq!(
        checker.canon(&m1),
        m1,
        "{label} (L, R) must not mutate meta"
    );

    let m2 = checker.fresh();
    let w2 = build_wanted(checker, m2.clone());
    let r2 = checker.entails(&w2, &[right.clone(), left.clone()]);
    assert_eq!(
        checker.canon(&m2),
        m2,
        "{label} (R, L) must not mutate meta"
    );

    assert!(
        matches!(r1, Outcome::Conflict(_, ref paths, _) if paths.len() == 2),
        "{label}: expected Conflict, got {r1:?}"
    );
    assert_eq!(
        probe_outcome_key(checker, &r1),
        probe_outcome_key(checker, &r2),
        "{label}: conflict must be order-independent"
    );
}

#[test]
fn quant_vs_quant_competing_fd_solver_is_order_independent() {
    let cases = [
        (
            "both premises satisfied",
            "instance P User =\n  let p_tag _ = 1\ninstance Q User =\n  let q_tag _ = \"q\"\n",
        ),
        ("only P satisfied", "instance P User =\n  let p_tag _ = 1\n"),
        ("neither premise satisfied", ""),
    ];

    for (label, extra_decls) in cases {
        let src = format!("{PROBE_BASE}\n{extra_decls}");
        with_source(&src, |checker, tree| {
            let decls: Vec<_> = tree.nodes().collect();
            checker.declare_types(&decls);
            checker.declare_classes(&decls);
            let _ = checker.declare_instances(&decls);

            let unit = Type::lang(Lang::Unit);
            let t_user = Type::app(Type::con("Probe", "T"), Type::con("Probe", "User"));
            let has_p = Type::app(Type::con("Probe", "HasP"), unit.clone());
            let has_q = Type::app(Type::con("Probe", "HasQ"), unit);

            assert_symmetric_conflict(
                checker,
                label,
                |_, elem| Type::apps(Type::con("Probe", "Collection"), [t_user.clone(), elem]),
                &has_p,
                &has_q,
            );
            for concrete in [Type::lang(Lang::Int), Type::lang(Lang::String)] {
                let wanted =
                    Type::apps(Type::con("Probe", "Collection"), [t_user.clone(), concrete]);
                let r_pq = checker.entails(&wanted, &[has_p.clone(), has_q.clone()]);
                let r_qp = checker.entails(&wanted, &[has_q.clone(), has_p.clone()]);
                assert!(
                    matches!(r_pq, Outcome::Conflict(_, ref paths, _) if paths.len() == 2),
                    "{label}: explicit goal must reject FD conflict: {r_pq:?}"
                );
                assert_eq!(
                    probe_outcome_key(checker, &r_pq),
                    probe_outcome_key(checker, &r_qp),
                    "{label}: explicit goal must be order-independent"
                );
            }
        });
    }
}

#[test]
fn quant_vs_quant_competing_fd_source_direct_swapped_order() {
    let make_src = |order: &str, insts: &str| {
        format!(
            r"
module Probe.Direct exposing (..)
type T x = T x
type User = User
class P x =
  p_tag : x -> Int
class Q x =
  q_tag : x -> String
class Collection c a | c -> a =
  element : c -> a
{insts}
use_open : ({order}) => T User -> Unit
let use_open c = ignore (element c)
use_int : ({order}) => T User -> Int
let use_int c = element c
use_str : ({order}) => T User -> String
let use_str c = element c
"
        )
    };
    let pq = "forall x. P x => Collection (T x) Int, forall x. Q x => Collection (T x) String";
    let qp = "forall x. Q x => Collection (T x) String, forall x. P x => Collection (T x) Int";
    let cases = [
        (
            "both premises satisfied",
            "instance P User =\n  let p_tag _ = 1\ninstance Q User =\n  let q_tag _ = \"q\"\n",
        ),
        ("only P satisfied", "instance P User =\n  let p_tag _ = 1\n"),
        ("neither premise satisfied", ""),
    ];
    for (label, insts) in cases {
        let errs_pq = error_codes(&[("Probe.Direct", &make_src(pq, insts))]);
        let errs_qp = error_codes(&[("Probe.Direct", &make_src(qp, insts))]);
        assert_eq!(
            errs_pq.len(),
            3,
            "{label}: expected 3 C003 errors (open, Int, String), got {errs_pq:?}"
        );
        assert!(
            errs_pq.iter().all(|(c, _)| *c == codes::C003),
            "{label}: all errors must be FLICK-C003: {errs_pq:?}"
        );
        assert_eq!(
            errs_pq, errs_qp,
            "{label}: swapped signature constraint order must produce identical diagnostics"
        );
    }
}

#[test]
fn unique_diamond_subsumption_and_agreeing_conflict() {
    let insts = r#"
instance P User =
  let p_tag _ = 1
instance SubP User =
  let sub_p_tag _ = 2
instance Q User =
  let q_tag _ = "q"
"#;
    let src = format!("{PROBE_BASE}\n{insts}");
    with_source(&src, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);
        let _ = checker.declare_instances(&decls);

        let unit = Type::lang(Lang::Unit);
        let t_user = Type::app(Type::con("Probe", "T"), Type::con("Probe", "User"));
        let has_p = Type::app(Type::con("Probe", "HasP"), unit.clone());
        let has_p_alpha = Type::app(Type::con("Probe", "HasPAlpha"), unit.clone());
        let has_q_int = Type::app(Type::con("Probe", "HasQInt"), unit.clone());
        let has_sub_int = Type::app(Type::con("Probe", "HasSubCollInt"), unit.clone());
        let has_sub_str = Type::app(Type::con("Probe", "HasSubCollStr"), unit);

        // Unique justified quantified FD infers Int and solves.
        let m = checker.fresh();
        let w = Type::apps(
            Type::con("Probe", "Collection"),
            [t_user.clone(), m.clone()],
        );
        let out = checker.entails(&w, slice::from_ref(&has_p));
        assert!(
            matches!(out, Outcome::Solved(Dict::Apply { .. })),
            "{out:?}"
        );
        assert_eq!(checker.canon(&m), Type::lang(Lang::Int));

        // Alpha-equivalent diamond collapses and infers Int.
        let m = checker.fresh();
        let w = Type::apps(
            Type::con("Probe", "Collection"),
            [t_user.clone(), m.clone()],
        );
        let out = checker.entails(&w, &[has_p.clone(), has_p_alpha]);
        assert!(
            matches!(out, Outcome::Solved(Dict::Apply { .. })),
            "{out:?}"
        );
        assert_eq!(checker.canon(&m), Type::lang(Lang::Int));

        // Direct quantified constraint subsumes agreeing derived projection.
        let m = checker.fresh();
        let w = Type::apps(
            Type::con("Probe", "Collection"),
            [t_user.clone(), m.clone()],
        );
        let out = checker.entails(&w, &[has_p.clone(), has_sub_int]);
        assert!(
            matches!(out, Outcome::Solved(Dict::Apply { .. })),
            "{out:?}"
        );
        assert_eq!(checker.canon(&m), Type::lang(Lang::Int));

        // Disagreeing derived projection does NOT collapse -> Conflict, no mutation.
        let m = checker.fresh();
        let w = Type::apps(
            Type::con("Probe", "Collection"),
            [t_user.clone(), m.clone()],
        );
        let out = checker.entails(&w, &[has_p.clone(), has_sub_str]);
        assert!(matches!(out, Outcome::Conflict(..)), "{out:?}");
        assert_eq!(checker.canon(&m), m);

        // Distinct agreeing rules reject with Conflict and leave ?element unmutated.
        assert_symmetric_conflict(
            checker,
            "agreeing distinct quant",
            |_, elem| Type::apps(Type::con("Probe", "Collection"), [t_user.clone(), elem]),
            &has_p,
            &has_q_int,
        );
    });
}

#[test]
fn unsatisfied_unique_premise_rolls_back_without_mutation() {
    with_source(PROBE_BASE, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);

        let unit = Type::lang(Lang::Unit);
        let t_user = Type::app(Type::con("Probe", "T"), Type::con("Probe", "User"));
        let has_p = Type::app(Type::con("Probe", "HasP"), unit);
        let m = checker.fresh();
        let w = Type::apps(Type::con("Probe", "Collection"), [t_user, m.clone()]);
        let out = checker.entails(&w, slice::from_ref(&has_p));
        assert!(
            matches!(out, Outcome::Missing(ref ty, None) if checker.show(ty) == "P User"),
            "expected Missing(P User), got {out:?}"
        );
        assert_eq!(
            checker.canon(&m),
            m,
            "unsatisfied premise must roll back FD improvement without mutating ?element"
        );
    });
}

#[test]
fn quant_vs_global_direct_solver_rejects_consistently() {
    for (label, extra) in [
        (
            "quant(Int) vs global(String), P-sat",
            "instance P User =\n  let p_tag _ = 1\ninstance Collection (T User) String =\n  let element _ = \"g\"\n",
        ),
        (
            "quant(Int) vs global(String), P-unsat",
            "instance Collection (T User) String =\n  let element _ = \"g\"\n",
        ),
        (
            "quant(Int) vs global(Int), P-sat",
            "instance P User =\n  let p_tag _ = 1\ninstance Collection (T User) Int =\n  let element _ = 1\n",
        ),
    ] {
        let src = format!("{PROBE_BASE}\n{extra}");
        with_source(&src, |checker, tree| {
            let decls: Vec<_> = tree.nodes().collect();
            checker.declare_types(&decls);
            checker.declare_classes(&decls);
            let _ = checker.declare_instances(&decls);

            let t_user = Type::app(Type::con("Probe", "T"), Type::con("Probe", "User"));
            let has_p = Type::app(Type::con("Probe", "HasP"), Type::lang(Lang::Unit));
            let m = checker.fresh();
            let w = Type::apps(
                Type::con("Probe", "Collection"),
                [t_user.clone(), m.clone()],
            );
            let out = checker.entails(&w, slice::from_ref(&has_p));
            assert!(
                matches!(out, Outcome::Conflict(_, ref paths, _) if paths.len() == 2),
                "{label}: expected Conflict, got {out:?}"
            );
            assert_eq!(
                checker.canon(&m),
                m,
                "{label}: quant-vs-global conflict must leave ?element unmutated"
            );

            let explicit_int = Type::apps(
                Type::con("Probe", "Collection"),
                [t_user, Type::lang(Lang::Int)],
            );
            assert!(
                matches!(
                    checker.entails(&explicit_int, slice::from_ref(&has_p)),
                    Outcome::Conflict(..)
                ),
                "{label}: explicit Int must also reject"
            );
        });
    }
}

#[test]
fn quant_vs_global_and_sibling_globals_across_module_imports() {
    let base_mod = (
        "App.Types",
        r"
module App.Types exposing (..)
type T x = T x
type User = User
class P x =
  p_tag : x -> Int
class Collection c a | c -> a =
  element : c -> a
instance P User =
  let p_tag _ = 1
",
    );
    let global_mod = (
        "App.GlobalInst",
        r#"
module App.GlobalInst exposing (..)
import App.Types exposing (..)
instance Collection (T User) String =
  let element _ = "g"
"#,
    );
    let carrier_mod = (
        "App.QuantCarrier",
        r"
module App.QuantCarrier exposing (..)
import App.Types exposing (..)
class (forall x. P x => Collection (T x) Int) => HasP m =
  has_p : m -> Int
",
    );
    let use_1 = r"
module App.Use exposing (..)
import App.Types exposing (..)
import App.GlobalInst
import App.QuantCarrier exposing (..)
bad : HasP Unit => T User -> Unit
let bad c = ignore (element c)
";
    let use_2 = r"
module App.Use exposing (..)
import App.Types exposing (..)
import App.QuantCarrier exposing (..)
import App.GlobalInst
bad : HasP Unit => T User -> Unit
let bad c = ignore (element c)
";
    let e1 = error_codes(&[base_mod, global_mod, carrier_mod, ("App.Use", use_1)]);
    let e2 = error_codes(&[base_mod, carrier_mod, global_mod, ("App.Use", use_2)]);
    assert_eq!(e1.len(), 1, "{e1:?}");
    assert_eq!(e1[0].0, codes::C003, "{e1:?}");
    assert_eq!(
        e1, e2,
        "import order must not affect quant-vs-global conflict"
    );

    // Sibling imported modules with conflicting global FD instances report C004
    // at module header without cascading a spurious call-site C003.
    let inst_a = (
        "App.InstA",
        r"
module App.InstA exposing (..)
import App.Types exposing (..)
instance Collection (T User) Int =
  let element _ = 1
",
    );
    let inst_b = (
        "App.InstB",
        r#"
module App.InstB exposing (..)
import App.Types exposing (..)
instance Collection (T User) String =
  let element _ = "s"
"#,
    );
    let use_sibling = r"
module App.UseSibling exposing (..)
import App.Types exposing (..)
import App.InstA
import App.InstB
bad : T User -> Unit
let bad c = ignore (element c)
";
    let errs = error_codes(&[base_mod, inst_a, inst_b, ("App.UseSibling", use_sibling)]);
    assert_eq!(
        errs.iter().map(|(c, _)| *c).collect::<Vec<_>>(),
        vec![codes::C004],
        "sibling global FD conflict must report C004 without cascading C003: {errs:?}"
    );
}
