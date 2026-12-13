use std::slice;

use super::quantified_fd::{PROBE_BASE, assert_symmetric_conflict, error_codes};
use super::{Dict, check_all};
use crate::diagnostics::codes;
use crate::types::classes::Outcome;
use crate::types::lang::Lang;
use crate::types::ty::Type;
use crate::types::unify::test_checker::with_source;

#[test]
fn unknown_competing_global_defers_until_refinement() {
    let extra = r#"
instance P User =
  let p_tag _ = 1
instance P Admin =
  let p_tag _ = 2
instance Collection (T User) String =
  let element _ = "g"
"#;
    let src = format!("{PROBE_BASE}\n{extra}");
    with_source(&src, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);
        let _ = checker.declare_instances(&decls);

        let has_p = Type::app(Type::con("Probe", "HasP"), Type::lang(Lang::Unit));
        let u_meta = checker.fresh();
        let elem_meta = checker.fresh();
        let t_u = Type::app(Type::con("Probe", "T"), u_meta.clone());
        let open_q = Type::apps(
            Type::con("Probe", "Collection"),
            [t_u.clone(), elem_meta.clone()],
        );
        let explicit_q = Type::apps(
            Type::con("Probe", "Collection"),
            [t_u, Type::lang(Lang::Int)],
        );

        assert!(matches!(
            checker.entails(&open_q, slice::from_ref(&has_p)),
            Outcome::Stuck
        ));
        assert_eq!(checker.canon(&elem_meta), elem_meta);
        assert!(matches!(
            checker.entails(&explicit_q, slice::from_ref(&has_p)),
            Outcome::Stuck
        ));

        let _ = checker.inference_trial(|this| {
            this.unify(&u_meta, &Type::con("Probe", "User"))
                .expect("unify ?u := User");
            let out = this.entails(&open_q, slice::from_ref(&has_p));
            assert!(matches!(out, Outcome::Conflict(_, _)), "{out:?}");
            assert_eq!(this.canon(&elem_meta), elem_meta);
            let out_exp = this.entails(&explicit_q, slice::from_ref(&has_p));
            assert!(matches!(out_exp, Outcome::Conflict(_, _)), "{out_exp:?}");
            Err::<(), _>(())
        });

        let _ = checker.inference_trial(|this| {
            this.unify(&u_meta, &Type::con("Probe", "Admin"))
                .expect("unify ?u := Admin");
            let out = this.entails(&open_q, slice::from_ref(&has_p));
            assert!(
                matches!(out, Outcome::Solved(Dict::Apply { .. })),
                "{out:?}"
            );
            assert_eq!(this.canon(&elem_meta), Type::lang(Lang::Int));
            Err::<(), _>(())
        });
    });
}

#[test]
fn atomic_fd_conflict_and_unknown_atomic_given_deferral() {
    let p_only = "instance P User =\n  let p_tag _ = 1\n";
    let src = format!("{PROBE_BASE}\n{p_only}");
    with_source(&src, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);
        let _ = checker.declare_instances(&decls);

        let t_user = Type::app(Type::con("Probe", "T"), Type::con("Probe", "User"));
        let a_int = Type::apps(
            Type::con("Probe", "Collection"),
            [t_user.clone(), Type::lang(Lang::Int)],
        );
        let a_str = Type::apps(
            Type::con("Probe", "Collection"),
            [t_user.clone(), Type::lang(Lang::String)],
        );
        assert_symmetric_conflict(
            checker,
            "atomic-vs-atomic",
            |_, elem| Type::apps(Type::con("Probe", "Collection"), [t_user.clone(), elem]),
            &a_int,
            &a_str,
        );

        let has_p = Type::app(Type::con("Probe", "HasP"), Type::lang(Lang::Unit));
        let u_meta = checker.fresh();
        let elem_meta = checker.fresh();
        let a_unknown = Type::apps(
            Type::con("Probe", "Collection"),
            [
                Type::app(Type::con("Probe", "T"), u_meta.clone()),
                Type::lang(Lang::String),
            ],
        );
        let open_q = Type::apps(
            Type::con("Probe", "Collection"),
            [t_user, elem_meta.clone()],
        );
        assert!(matches!(
            checker.entails(&open_q, &[has_p.clone(), a_unknown.clone()]),
            Outcome::Stuck
        ));
        assert_eq!(checker.canon(&elem_meta), elem_meta);

        let _ = checker.inference_trial(|this| {
            this.unify(&u_meta, &Type::con("Probe", "User"))
                .expect("unify ?u := User");
            let out = this.entails(&open_q, &[has_p.clone(), a_unknown.clone()]);
            assert!(matches!(out, Outcome::Solved(Dict::Given(_))), "{out:?}");
            assert_eq!(this.canon(&elem_meta), Type::lang(Lang::String));
            Err::<(), _>(())
        });
        let _ = checker.inference_trial(|this| {
            this.unify(&u_meta, &Type::con("Probe", "Admin"))
                .expect("unify ?u := Admin");
            let out = this.entails(&open_q, &[has_p.clone(), a_unknown.clone()]);
            assert!(
                matches!(out, Outcome::Solved(Dict::Apply { .. })),
                "{out:?}"
            );
            assert_eq!(this.canon(&elem_meta), Type::lang(Lang::Int));
            Err::<(), _>(())
        });
    });
}

#[test]
fn equality_only_vs_variance_for_quantified_fd() {
    let shared = r#"
type CovPair a b = CovPair a b
type User = User
class P x =
  p_tag : x -> Int
class Q x =
  q_tag : x -> String
instance P User =
  let p_tag _ = 1
instance Q User =
  let q_tag _ = "q"
class MapOut a b | a -> b =
  map_out : a -> b
"#;
    let no_sub_fd = format!(
        r"
module Probe.VarNoSub exposing (..)
{shared}
ambiguous : (forall x. P x => MapOut (CovPair x (Unit ->{{Async}} Unit)) Int) => Unit -> String
let ambiguous () =
  let x = map_out (CovPair User (fun () -> ()))
  show x
"
    );
    let errs = error_codes(&[("Probe.VarNoSub", &no_sub_fd)]);
    assert!(
        errs.iter().any(|(c, _)| *c == codes::C002),
        "quantified FD improvement must stay equality-based and not fire on strict subtype: {errs:?}"
    );

    let order_1 = "forall x. P x => MapOut (CovPair x (Unit ->{Async} Unit)) Int, forall x. Q x => MapOut (CovPair x (Unit -> Unit)) String";
    let order_2 = "forall x. Q x => MapOut (CovPair x (Unit -> Unit)) String, forall x. P x => MapOut (CovPair x (Unit ->{Async} Unit)) Int";
    let make_ok = |order: &str| {
        format!(
            r"
module Probe.VarOk exposing (..)
{shared}
exact_async : ({order}) => (Unit ->{{Async}} Unit) -> Int
let exact_async f = map_out (CovPair User f)

exact_pure : ({order}) => String
let exact_pure = map_out (CovPair User (fun () -> ()))

variance_known : (forall x. P x => MapOut (CovPair x (Unit ->{{Async}} Unit)) Int) => Int
let variance_known = map_out (CovPair User (fun () -> ()))
"
        )
    };
    let (d1, dicts1) = check_all(&[("Probe.VarOk", &make_ok(order_1))]);
    let (d2, dicts2) = check_all(&[("Probe.VarOk", &make_ok(order_2))]);
    assert!(d1.is_empty(), "{d1:?}");
    assert!(d2.is_empty(), "{d2:?}");
    assert_eq!(dicts1.len(), dicts2.len());
}

#[test]
fn fd_only_premise_variables_type_and_higher_kinded() {
    let extra = r#"
instance Q User =
  let q_tag _ = "q"
instance Base User String =
  let base _ = "b"
instance Base2 User Bool =
  let base2 _ = true
instance BaseHkt User Option =
  let base_hkt _ = Some 1
"#;
    let src = format!("{PROBE_BASE}\n{extra}");
    with_source(&src, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);
        let _ = checker.declare_instances(&decls);

        let unit = Type::lang(Lang::Unit);
        let t_user = Type::app(Type::con("Probe", "T"), Type::con("Probe", "User"));
        let has_fd_var = Type::app(Type::con("Probe", "HasFdVar"), unit.clone());
        let has_fd_list = Type::app(Type::con("Probe", "HasFdList"), unit.clone());
        let has_fd_list2 = Type::app(Type::con("Probe", "HasFdList2"), unit.clone());
        let has_q = Type::app(Type::con("Probe", "HasQ"), unit.clone());
        let has_fd_hkt = Type::app(Type::con("Probe", "HasFdHkt"), unit);

        let m = checker.fresh();
        let w = Type::apps(
            Type::con("Probe", "Collection"),
            [t_user.clone(), m.clone()],
        );
        assert!(matches!(
            checker.entails(&w, slice::from_ref(&has_fd_list)),
            Outcome::Solved(Dict::Apply { .. })
        ));
        assert_eq!(
            checker.canon(&m),
            Type::app(Type::lang(Lang::List), Type::lang(Lang::String))
        );

        let m_hkt = checker.fresh();
        let w_hkt = Type::apps(
            Type::con("Probe", "CollHkt"),
            [t_user.clone(), m_hkt.clone()],
        );
        assert!(matches!(
            checker.entails(&w_hkt, slice::from_ref(&has_fd_hkt)),
            Outcome::Solved(Dict::Apply { .. })
        ));
        assert_eq!(
            checker.canon(&m_hkt),
            Type::app(Type::lang(Lang::Option), Type::lang(Lang::Int))
        );

        for (label, left, right) in [
            ("FdVar vs Q", &has_fd_var, &has_q),
            ("FdList vs Q", &has_fd_list, &has_q),
            ("FdList vs FdList2", &has_fd_list, &has_fd_list2),
        ] {
            assert_symmetric_conflict(
                checker,
                label,
                |_, elem| Type::apps(Type::con("Probe", "Collection"), [t_user.clone(), elem]),
                left,
                right,
            );
        }
    });
}

#[test]
fn multi_param_and_multi_fd_chains_and_cross_fd_conflicts() {
    let extra = r#"
instance P User =
  let p_tag _ = 1
instance Q User =
  let q_tag _ = "q"
"#;
    let src = format!("{PROBE_BASE}\n{extra}");
    with_source(&src, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);
        let _ = checker.declare_instances(&decls);

        let unit = Type::lang(Lang::Unit);
        let t_user = Type::app(Type::con("Probe", "T"), Type::con("Probe", "User"));

        let m_left = Type::app(Type::con("Probe", "HasMarkedLeft"), unit.clone());
        let m_right_int = Type::app(Type::con("Probe", "HasMarkedRightInt"), unit.clone());
        let m_right_str = Type::app(Type::con("Probe", "HasMarkedRightStr"), unit.clone());
        for givens in [
            vec![m_left.clone(), m_right_int.clone()],
            vec![m_right_int, m_left.clone()],
        ] {
            let m = checker.fresh();
            let w = Type::apps(
                Type::con("Probe", "Marked"),
                [t_user.clone(), m.clone(), Type::con("Probe", "LeftTag")],
            );
            assert!(matches!(checker.entails(&w, &givens), Outcome::Solved(_)));
            assert_eq!(checker.canon(&m), Type::lang(Lang::Int));
        }
        assert_symmetric_conflict(
            checker,
            "Marked disagreeing tags",
            |_, elem| {
                Type::apps(
                    Type::con("Probe", "Marked"),
                    [t_user.clone(), elem, Type::con("Probe", "LeftTag")],
                )
            },
            &m_left,
            &m_right_str,
        );

        let has_chain = Type::app(Type::con("Probe", "HasChain"), unit.clone());
        let mb = checker.fresh();
        let mc = checker.fresh();
        let wc = Type::apps(
            Type::con("Probe", "Chain"),
            [t_user.clone(), mb.clone(), mc.clone()],
        );
        assert!(matches!(
            checker.entails(&wc, slice::from_ref(&has_chain)),
            Outcome::Solved(_)
        ));
        assert_eq!(checker.canon(&mb), Type::lang(Lang::Int));
        assert_eq!(checker.canon(&mc), Type::lang(Lang::String));

        let has_indep_left = Type::app(Type::con("Probe", "HasIndepL"), unit.clone());
        let has_indep_right = Type::app(Type::con("Probe", "HasIndepR"), unit);
        assert_symmetric_conflict(
            checker,
            "Indep cross-FD conflict",
            |_, out| {
                Type::apps(
                    Type::con("Probe", "Indep"),
                    [t_user.clone(), t_user.clone(), out],
                )
            },
            &has_indep_left,
            &has_indep_right,
        );
    });
}

#[test]
fn higher_kinded_quantified_fd_and_two_class_chain() {
    let hkt_and_chain = |order: &str| {
        format!(
            r"
module Probe.HktChain exposing (..)
type Identity a = Identity a
type WrapT (m : Type -> Type) a = WrapT (m a)
instance Functor Identity =
  let map f (Identity x) = Identity (f x)
instance Applicative Identity =
  let pure x = Identity x
  let map2 f (Identity a) (Identity b) = Identity (f a b)
instance Monad Identity =
  let flat_map f (Identity x) = f x
class StateLike (m : Type -> Type) s | m -> s =
  get_state : m s -> s

unique_hkt : (forall m. Monad m => StateLike (WrapT m) Int) => WrapT Identity Int -> Int
let unique_hkt w = get_state w

conflict_hkt : ({order}) => WrapT Identity Int -> Unit
let conflict_hkt w = ignore (get_state w)

type T x = T x
type User = User
type Mid = Mid
type Out = Out
class P x =
  p_tag : x -> Int
instance P User =
  let p_tag _ = 1
class AB a b | a -> b =
  ab : a -> b
class BC b c | b -> c =
  bc : b -> c
instance BC Mid Out =
  let bc _ = Out
chain_ok : (forall x. P x => AB (T x) Mid) => T User -> Out
let chain_ok t = bc (ab t)
"
        )
    };
    let o1 = "forall m. Monad m => StateLike (WrapT m) Int, forall m. Functor m => StateLike (WrapT m) String";
    let o2 = "forall m. Functor m => StateLike (WrapT m) String, forall m. Monad m => StateLike (WrapT m) Int";
    let e1 = error_codes(&[("Probe.HktChain", &hkt_and_chain(o1))]);
    let e2 = error_codes(&[("Probe.HktChain", &hkt_and_chain(o2))]);
    assert_eq!(e1.len(), 1, "expected only conflict_hkt to fail: {e1:?}");
    assert_eq!(e1[0].0, codes::C003, "{e1:?}");
    assert_eq!(e1, e2);
}

#[test]
fn failed_inference_trial_leaves_zero_mutations() {
    let p_sat = "instance P User =\n  let p_tag _ = 1\n";
    let src = format!("{PROBE_BASE}\n{p_sat}");
    with_source(&src, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);
        let _ = checker.declare_instances(&decls);

        let t_user = Type::app(Type::con("Probe", "T"), Type::con("Probe", "User"));
        let has_pair = Type::app(Type::con("Probe", "HasPairP"), Type::lang(Lang::Unit));
        let meta_a = checker.fresh();
        let wanted = Type::apps(
            Type::con("Probe", "Pair"),
            [t_user, meta_a.clone(), Type::lang(Lang::Bool)],
        );
        let out = checker.entails(&wanted, slice::from_ref(&has_pair));
        assert!(matches!(out, Outcome::Missing(_, None)), "{out:?}");
        assert_eq!(
            checker.canon(&meta_a),
            meta_a,
            "failed second column unification must roll back ?a cleanly"
        );
    });

    with_source(PROBE_BASE, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);

        let t_user = Type::app(Type::con("Probe", "T"), Type::con("Probe", "User"));
        let has_pair = Type::app(Type::con("Probe", "HasPairP"), Type::lang(Lang::Unit));
        let meta_a = checker.fresh();
        let meta_b = checker.fresh();
        let wanted = Type::apps(
            Type::con("Probe", "Pair"),
            [t_user, meta_a.clone(), meta_b.clone()],
        );
        let out = checker.entails(&wanted, slice::from_ref(&has_pair));
        assert!(
            matches!(out, Outcome::Missing(ref ty, None) if checker.show(ty) == "P User"),
            "{out:?}"
        );
        assert_eq!(checker.canon(&meta_a), meta_a);
        assert_eq!(checker.canon(&meta_b), meta_b);
    });
}
