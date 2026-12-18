//! Direct solver unit tests for binding identity, sub-goal quantified
//! overlap, `Env::generation` invalidation, and `excluding` partitioning.

use std::slice;

use super::super::Dict;
use crate::types::Kind;
use crate::types::classes::Outcome;
use crate::types::env::Instance;
use crate::types::gadt::branch::field_given;
use crate::types::lang::Lang;
use crate::types::ty::{Binder, Type};
use crate::types::unify::test_checker::with_source;

#[test]
fn direct_solver_quantified_binding_identity_and_hygienic_rebinding() {
    let src = r"
module Probe exposing (..)

class (forall m. Monad m => Monad (t m)) => MonadTrans (t : (Type -> Type) -> Type -> Type) =
  lift_m : forall m a. Monad m => m a -> t m a

class (forall m. Monad m => Monad (t m)) => AltTrans (t : (Type -> Type) -> Type -> Type) =
  lift_a : forall m a. Monad m => m a -> t m a
";
    with_source(src, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);

        let t1 = checker.store.skolem("t1");
        let m1 = checker.store.skolem("m1");
        let t2 = checker.store.skolem("t2");
        let m2 = checker.store.skolem("m2");

        let goal1 = Type::app(
            Type::con("Prelude", "Monad"),
            Type::app(t1.clone(), m1.clone()),
        );
        let goal2 = Type::app(
            Type::con("Prelude", "Monad"),
            Type::app(t2.clone(), m2.clone()),
        );

        let givens_a = [
            field_given(
                "$dict10_0",
                Type::app(Type::con("Probe", "MonadTrans"), t1.clone()),
            ),
            Type::app(Type::con("Prelude", "Monad"), m1.clone()),
        ];
        let givens_b = [
            field_given("$dict20_0", Type::app(Type::con("Probe", "MonadTrans"), t2)),
            Type::app(Type::con("Prelude", "Monad"), m2),
        ];

        let out_a = checker.entails(&goal1, &givens_a);
        let hits_before = checker.classes.cache_counters().scoped_hits;
        let out_b = checker.entails(&goal2, &givens_b);
        let hits_after = checker.classes.cache_counters().scoped_hits;

        assert!(
            hits_after > hits_before,
            "alpha-equivalent field-given scope must produce a warm scoped hit"
        );
        let (Outcome::Solved(dict_a), Outcome::Solved(dict_b)) = (&out_a, &out_b) else {
            panic!("expected Solved outcomes, got {out_a:?} and {out_b:?}");
        };
        assert_eq!(
            dict_a,
            &Dict::Apply {
                func: Box::new(Dict::Super {
                    dict: Box::new(Dict::Field("$dict10_0".to_owned())),
                    class: "Monad".to_owned(),
                }),
                args: vec![Dict::Given("Monad m1".to_owned())],
            }
        );
        assert_eq!(
            dict_b,
            &Dict::Apply {
                func: Box::new(Dict::Super {
                    dict: Box::new(Dict::Field("$dict20_0".to_owned())),
                    class: "Monad".to_owned(),
                }),
                args: vec![Dict::Given("Monad m2".to_owned())],
            }
        );

        // Distinct class binding (`AltTrans` vs `MonadTrans`) on the SAME skolems
        // must never reuse `MonadTrans`'s dictionary.
        let givens_alt = [
            Type::app(Type::con("Probe", "AltTrans"), t1),
            Type::app(Type::con("Prelude", "Monad"), m1),
        ];
        let out_alt = checker.entails(&goal1, &givens_alt);
        let Outcome::Solved(dict_alt) = out_alt else {
            panic!("expected Solved for AltTrans, got {out_alt:?}");
        };
        assert_eq!(
            dict_alt,
            Dict::Apply {
                func: Box::new(Dict::Super {
                    dict: Box::new(Dict::Given("AltTrans t1".to_owned())),
                    class: "Monad".to_owned(),
                }),
                args: vec![Dict::Given("Monad m1".to_owned())],
            }
        );
    });
}

#[test]
fn direct_solver_local_binding_distinct_vs_aliased() {
    let src = r"
module Probe exposing (..)

class C1 a =
  c1 : a -> Int

class C2 a =
  c2 : a -> Int
";
    with_source(src, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);

        let a = checker.store.skolem("a");
        let c1_a = Type::app(Type::con("Probe", "C1"), a.clone());
        let c2_a = Type::app(Type::con("Probe", "C2"), a);
        checker.classes.local = vec![
            (c1_a.clone(), Dict::Given("d_left".to_owned())),
            (c2_a.clone(), Dict::Given("d_right".to_owned())),
        ];
        assert_eq!(
            match checker.entails(&c2_a, &[]) {
                Outcome::Solved(d) => d,
                other => panic!("expected Solved, got {other:?}"),
            },
            Dict::Given("d_right".to_owned())
        );
        checker.classes.local = vec![
            (c1_a, Dict::Given("d_shared".to_owned())),
            (c2_a.clone(), Dict::Given("d_shared".to_owned())),
        ];
        assert_eq!(
            match checker.entails(&c2_a, &[]) {
                Outcome::Solved(d) => d,
                other => panic!("expected Solved, got {other:?}"),
            },
            Dict::Given("d_shared".to_owned())
        );
        checker.classes.local.clear();
    });
}

#[test]
fn subgoal_quant_overlap_bypasses_ground_cache() {
    let src = r"
module Probe exposing (..)

class P a =
  p_op : a -> Int

class Baz a =
  baz_op : a -> Int

class Foo a =
  foo_op : a -> Int

class Unrelated a =
  unrel_op : a -> Int

type Bar a = Bar a

instance Baz Int =
  let baz_op x = x

instance Baz a => Foo (Bar a) =
  let foo_op (Bar x) = baz_op x

class (forall a. P a => Baz a) => HasQuantBaz m =
  hq_baz : m -> Int

class (forall a. P a => Unrelated a) => HasQuantUnrel m =
  hq_unrel : m -> Int
";
    with_source(src, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);
        let _ = checker.declare_instances(&decls);

        let foo_bar_int = Type::app(
            Type::con("Probe", "Foo"),
            Type::app(Type::con("Probe", "Bar"), Type::lang(Lang::Int)),
        );
        let solved = checker.entails(&foo_bar_int, &[]);
        assert!(
            matches!(solved, Outcome::Solved(Dict::Instance { .. })),
            "{solved:?}"
        );

        let has_unrel = Type::app(Type::con("Probe", "HasQuantUnrel"), Type::lang(Lang::Unit));
        let gh_before = checker.classes.cache_counters().ground_hits;
        let solved_unrel = checker.entails(&foo_bar_int, slice::from_ref(&has_unrel));
        let gh_after = checker.classes.cache_counters().ground_hits;
        assert!(
            matches!(solved_unrel, Outcome::Solved(Dict::Instance { .. })),
            "{solved_unrel:?}"
        );
        assert!(
            gh_after > gh_before,
            "non-interfering quantified given should safely reuse GroundCache"
        );

        let has_baz = Type::app(Type::con("Probe", "HasQuantBaz"), Type::lang(Lang::Unit));
        let conflict = checker.entails(&foo_bar_int, slice::from_ref(&has_baz));
        assert!(
            matches!(conflict, Outcome::Conflict(_, ref paths, _) if paths.len() == 2),
            "sub-goal quantified overlap must bypass GroundCache and report Conflict: {conflict:?}"
        );
    });
}

#[test]
fn env_instance_addition_and_excluding_invalidate_safely() {
    let src = r"
module Probe exposing (..)

class (forall m. Monad m => Monad (t m)) => QuantTrans (t : (Type -> Type) -> Type -> Type) =
  quant_lift : forall m a. Monad m => m a -> t m a

type Identity a = Identity a
instance Functor Identity =
  let map f (Identity x) = Identity (f x)
instance Applicative Identity =
  let pure x = Identity x
  let map2 f (Identity a) (Identity b) = Identity (f a b)
instance Monad Identity =
  let flat_map f (Identity x) = f x

type BoxT (m : Type -> Type) a = BoxT (m a)
";
    with_source(src, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);
        let _ = checker.declare_instances(&decls);

        let box_id = Type::app(Type::con("Probe", "BoxT"), Type::con("Probe", "Identity"));
        let monad_box_id = Type::app(Type::con("Prelude", "Monad"), box_id);
        let qt_box = Type::app(Type::con("Probe", "QuantTrans"), Type::con("Probe", "BoxT"));

        let before_add = checker.entails(&monad_box_id, slice::from_ref(&qt_box));
        assert!(
            matches!(before_add, Outcome::Solved(Dict::Apply { .. })),
            "expected QuantTrans resolution before global instance added: {before_add:?}"
        );

        let m_var = Type::Var("m".to_owned());
        checker.env.add_instance(Instance {
            module: "Probe".to_owned(),
            name: "Monad (BoxT m)".to_owned(),
            vars: vec![Binder::new(
                "m".to_owned(),
                Kind::Arrow(Box::new(Kind::Type), Box::new(Kind::Type)),
            )],
            context: vec![Type::app(Type::con("Prelude", "Monad"), m_var.clone())],
            head: Type::app(
                Type::con("Prelude", "Monad"),
                Type::app(Type::con("Probe", "BoxT"), m_var),
            ),
            implicit: false,
        });
        let clears_before = checker.classes.cache_counters().env_clears;
        let after_add = checker.entails(&monad_box_id, slice::from_ref(&qt_box));
        assert!(
            checker.classes.cache_counters().env_clears > clears_before,
            "adding an instance must invalidate solver caches via env.generation"
        );
        assert!(
            matches!(after_add, Outcome::Conflict(_, ref paths, _) if paths.len() == 2),
            "newly added global instance must cause Conflict rather than stale hit: {after_add:?}"
        );

        checker.classes.excluding = Some(("Probe".to_owned(), "Monad (BoxT m)".to_owned()));
        let under_excl = checker.entails(&monad_box_id, slice::from_ref(&qt_box));
        assert!(
            matches!(under_excl, Outcome::Solved(Dict::Apply { .. })),
            "excluding conflicting global instance must allow quantified resolution: {under_excl:?}"
        );
        checker.classes.excluding = None;
        let after_excl = checker.entails(&monad_box_id, slice::from_ref(&qt_box));
        assert!(
            matches!(after_excl, Outcome::Conflict(..)),
            "clearing excluding must NOT reuse entry cached under excluding: {after_excl:?}"
        );
    });
}
