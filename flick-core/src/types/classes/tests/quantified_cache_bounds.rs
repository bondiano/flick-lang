//! Direct solver unit tests for GADT type/row equality isolation, meta
//! refinement after `Stuck`, `Limits::depth` preservation, and FIFO bounds.

use std::slice;

use super::super::Dict;
use crate::types::classes::Outcome;
use crate::types::classes::solve::{MAX_CLOSURE_ENTRIES, MAX_GROUND_ENTRIES, MAX_SCOPED_ENTRIES};
use crate::types::gadt::row_facts::{Equation, RowKind};
use crate::types::lang::Lang;
use crate::types::ty::{Index, Type};
use crate::types::unify::Equality;
use crate::types::unify::test_checker::with_source;

#[test]
fn gadt_type_and_row_equalities_isolate_cache_branches() {
    let src = r"
module Probe exposing (..)

type Wrap a = Wrap a
instance Eq a => Eq (Wrap a) =
  let eq (Wrap x) (Wrap y) = x == y
";
    with_source(src, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);
        let _ = checker.declare_instances(&decls);

        let sk_a = checker.store.skolem("a");
        let Type::Skolem(sk_id) = sk_a else {
            unreachable!("skolem");
        };
        let eq_wrap_a = Type::app(
            Type::lang(Lang::Eq),
            Type::app(Type::con("Probe", "Wrap"), sk_a),
        );
        assert!(matches!(
            checker.entails(&eq_wrap_a, &[]),
            Outcome::Missing(_, _)
        ));

        checker.store.equalities.push(Equality {
            skolem: sk_id,
            ty: Type::lang(Lang::Int),
            level: None,
        });
        let b1_first = checker.entails(&eq_wrap_a, &[]);
        let b1_hits_before = checker.classes.cache_counters().scoped_hits;
        let b1_second = checker.entails(&eq_wrap_a, &[]);
        assert!(
            checker.classes.cache_counters().scoped_hits > b1_hits_before,
            "repeated query inside the same GADT branch should hit ScopedCache"
        );
        assert!(
            matches!(&b1_first, Outcome::Solved(Dict::Instance { args, .. }) if matches!(args.first(), Some(Dict::Instance { name, .. }) if name.contains("Int"))),
            "branch 1 must resolve Eq Int: {b1_first:?}"
        );
        assert_eq!(format!("{b1_first:?}"), format!("{b1_second:?}"));

        checker.store.equalities.clear();
        checker.store.equalities.push(Equality {
            skolem: sk_id,
            ty: Type::lang(Lang::Bool),
            level: None,
        });
        let b2 = checker.entails(&eq_wrap_a, &[]);
        assert!(
            matches!(&b2, Outcome::Solved(Dict::Instance { args, .. }) if matches!(args.first(), Some(Dict::Instance { name, .. }) if name.contains("Bool"))),
            "branch 2 must resolve Eq Bool, never stale Eq Int: {b2:?}"
        );

        checker.store.equalities.clear();
        assert!(matches!(
            checker.entails(&eq_wrap_a, &[]),
            Outcome::Missing(_, _)
        ));

        let r1 = checker.store.skolem("r1");
        let r2 = checker.store.skolem("r2");
        checker.store.row_equalities.push(Equation {
            kind: RowKind::Services,
            left: r1,
            right: r2,
            level: None,
        });
        let inserts_before = checker.classes.cache_counters().scoped_inserts
            + checker.classes.cache_counters().ground_inserts;
        let eq_int = Type::app(Type::lang(Lang::Eq), Type::lang(Lang::Int));
        assert!(matches!(checker.entails(&eq_int, &[]), Outcome::Solved(_)));
        let inserts_after = checker.classes.cache_counters().scoped_inserts
            + checker.classes.cache_counters().ground_inserts;
        assert_eq!(
            inserts_before, inserts_after,
            "queries under active GADT row equalities must not insert into caches"
        );
        checker.store.row_equalities.clear();
    });
}

#[test]
fn meta_refinement_after_stuck_never_reuses_stale_entries() {
    let src = r"
module Probe exposing (..)

class (forall a. Eq a => Eq (a, Int)) => PairIntEq m =
  pair_tag : m -> String
";
    with_source(src, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);

        let meta_b = checker.fresh();
        let eq_b = Type::app(Type::lang(Lang::Eq), meta_b.clone());
        let pair_quant = Type::app(Type::con("Probe", "PairIntEq"), Type::lang(Lang::Unit));
        let tuple_goal = Type::app(
            Type::lang(Lang::Eq),
            Type::Tuple(vec![Type::lang(Lang::String), meta_b.clone()]),
        );
        let givens = [pair_quant, eq_b];
        let inserts_before = checker.classes.cache_counters().scoped_inserts
            + checker.classes.cache_counters().ground_inserts;
        assert!(matches!(
            checker.entails(&tuple_goal, &givens),
            Outcome::Stuck
        ));
        assert_eq!(
            checker.classes.cache_counters().scoped_inserts
                + checker.classes.cache_counters().ground_inserts,
            inserts_before,
            "Stuck outcome with unresolved meta must never insert into caches"
        );

        let _ = checker.inference_trial(|this| {
            this.unify(&meta_b, &Type::lang(Lang::Int))
                .expect("unify ?b := Int");
            assert!(matches!(
                this.entails(&tuple_goal, &givens),
                Outcome::Conflict(_, _)
            ));
            Err::<(), _>(())
        });
        let _ = checker.inference_trial(|this| {
            this.unify(&meta_b, &Type::lang(Lang::Bool))
                .expect("unify ?b := Bool");
            assert!(matches!(
                this.entails(&tuple_goal, &givens),
                Outcome::Solved(Dict::Structural { ref class, ref fields }) if class == "Eq" && fields.len() == 2
            ));
            Err::<(), _>(())
        });
    });
}

#[test]
fn depth_budget_preserved_across_cached_sub_derivations() {
    let src = r"
module Probe exposing (..)

class (forall m. Monad m => Monad (t m)) => QuantTrans (t : (Type -> Type) -> Type -> Type) =
  quant_lift : forall m a. Monad m => m a -> t m a
";
    with_source(src, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);

        let t0 = checker.store.skolem("t0");
        let t1 = checker.store.skolem("t1");
        let t2 = checker.store.skolem("t2");
        let t3 = checker.store.skolem("t3");
        let m = checker.store.skolem("m");
        let stack = Type::app(
            t0.clone(),
            Type::app(
                t1.clone(),
                Type::app(t2.clone(), Type::app(t3.clone(), m.clone())),
            ),
        );
        let goal = Type::app(Type::con("Prelude", "Monad"), stack);
        let givens = [
            Type::app(Type::con("Probe", "QuantTrans"), t0),
            Type::app(Type::con("Probe", "QuantTrans"), t1),
            Type::app(Type::con("Probe", "QuantTrans"), t2),
            Type::app(Type::con("Probe", "QuantTrans"), t3),
            Type::app(Type::con("Prelude", "Monad"), m),
        ];

        checker.options.limits.depth = 6;
        let ok = checker.entails(&goal, &givens);
        assert!(matches!(ok, Outcome::Solved(Dict::Apply { .. })), "{ok:?}");

        checker.options.limits.depth = 3;
        let budgeted = checker.entails(&goal, &givens);
        assert!(
            matches!(budgeted, Outcome::Budget(_)),
            "lowered depth limit must not be bypassed by cached entry: {budgeted:?}"
        );

        checker.options.limits.depth = 5;
        let closed = checker.closure(&givens);
        let mut deep_chain = vec![Type::lang(Lang::Int), Type::lang(Lang::Bool)];
        let deep_outcome = checker.entail(&goal, &closed, &mut deep_chain);
        assert!(
            matches!(deep_outcome, Outcome::Budget(_)),
            "cached sub_depth must enforce Limits::depth at deeper chain positions: {deep_outcome:?}"
        );
    });
}

#[test]
fn cache_growth_strictly_bounded_by_fifo_eviction() {
    let src = r"
module Probe exposing (..)

class (forall m. Monad m => Monad (t m)) => QuantTrans (t : (Type -> Type) -> Type -> Type) =
  quant_lift : forall m a. Monad m => m a -> t m a

class Tag (n : Int) =
  tag_val : Int

instance Tag n =
  let tag_val = 0
";
    with_source(src, |checker, tree| {
        let decls: Vec<_> = tree.nodes().collect();
        checker.declare_types(&decls);
        checker.declare_classes(&decls);
        let _ = checker.declare_instances(&decls);

        let tag_con = Type::con("Probe", "Tag");
        for i in 0..(MAX_CLOSURE_ENTRIES + 32) {
            let g = Type::app(
                tag_con.clone(),
                Type::Index(Box::new(Index::Int(i as i128))),
            );
            let _ = checker.closure_cached(slice::from_ref(&g));
        }
        assert!(checker.classes.cache.lens().0 <= MAX_CLOSURE_ENTRIES);

        for i in 0..(MAX_GROUND_ENTRIES + 64) {
            checker.classes.steps = 0;
            let goal = Type::app(
                tag_con.clone(),
                Type::Index(Box::new(Index::Int(i as i128))),
            );
            assert!(matches!(checker.entails(&goal, &[]), Outcome::Solved(_)));
        }
        assert!(checker.classes.cache.lens().1 <= MAX_GROUND_ENTRIES);

        let sk_marker = checker.store.skolem("k");
        let quant_ctx = [Type::app(Type::con("Probe", "QuantTrans"), sk_marker)];
        let closed_quant = checker.closure(&quant_ctx);
        checker.classes.excluding = Some(("Probe".to_owned(), "None".to_owned()));
        for i in 0..(MAX_SCOPED_ENTRIES + 64) {
            checker.classes.steps = 0;
            let goal = Type::app(
                tag_con.clone(),
                Type::Index(Box::new(Index::Int(i as i128))),
            );
            let out = checker.entail(&goal, &closed_quant, &mut Vec::new());
            assert!(matches!(out, Outcome::Solved(_)), "{out:?}");
        }
        checker.classes.excluding = None;
        let (closure_len, ground_len, scoped_len) = checker.classes.cache.lens();
        assert!(closure_len <= MAX_CLOSURE_ENTRIES);
        assert!(ground_len <= MAX_GROUND_ENTRIES);
        assert!(scoped_len <= MAX_SCOPED_ENTRIES);
        assert!(
            checker.classes.cache_counters().evictions > 0,
            "FIFO evictions must fire once cache caps are reached"
        );
    });
}
