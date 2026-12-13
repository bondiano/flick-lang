use super::{Dict, check_all};
use crate::diagnostics::{Code, Severity};
use crate::types::codes;

fn error_codes(modules: &[(&str, &str)]) -> Vec<(Code, String)> {
    let (diags, _) = check_all(modules);
    diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.code, d.message))
        .collect()
}

fn has_lambda(dict: &Dict) -> bool {
    match dict {
        Dict::Lambda { .. } => true,
        Dict::Super { dict, .. } => has_lambda(dict),
        Dict::Apply { func, args } => has_lambda(func) || args.iter().any(has_lambda),
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            args.iter().any(has_lambda)
        }
        _ => false,
    }
}

fn has_apply(dict: &Dict) -> bool {
    match dict {
        Dict::Apply { .. } => true,
        Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => has_apply(dict),
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            args.iter().any(has_apply)
        }
        _ => false,
    }
}

#[test]
fn quantified_superclass_cross_module_iface_roundtrip_and_transitive_superclasses() {
    let classes = r"
module Trans.Classes exposing (MonadTrans(..))

class (forall m. Monad m => Monad (t m)) => MonadTrans t =
  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c
";
    let reader = r"
module Trans.Reader exposing (ReaderT(..), run_reader)

import Trans.Classes exposing (MonadTrans(..))

type ReaderT r (m : Type -> Type) a = ReaderT (r -> m a)

run_reader : (ReaderT r m a)^c -> r^d -> (m a)^(c + d)
let run_reader (ReaderT f) r = f r

instance Functor m => Functor (ReaderT r m) =
  let map f (ReaderT g) = ReaderT (fun r -> map f (g r))

instance Applicative m => Applicative (ReaderT r m) =
  let pure x = ReaderT (fun _ -> pure x)
  let map2 f (ReaderT g) (ReaderT h) = ReaderT (fun r -> map2 f (g r) (h r))

instance Monad m => Monad (ReaderT r m) =
  let flat_map f (ReaderT g) = ReaderT (fun r -> flat_map (fun a -> run_reader (f a) r) (g r))

instance MonadTrans (ReaderT r) =
  let lift ma = ReaderT (fun _ -> ma)
";
    let consumer = r#"
module Trans.Use exposing (add_shipping, add_shipping_mapped, run_example)

import Trans.Classes exposing (MonadTrans(..))
import Trans.Reader exposing (ReaderT(..), run_reader)

// Relies ONLY on MonadTrans (no Monad/Applicative/Functor (t (u m)) written):
// `do` uses Monad, `pure` uses transitive Applicative, `map` uses transitive Functor.
add_shipping : (MonadTrans t, MonadTrans u, Monad m) => Int -> (m Int)^c -> (t (u m) Int)^c
let add_shipping fee action = do {
  subtotal <- lift (lift action)
  pure (subtotal + fee)
}

add_shipping_mapped : (MonadTrans t, MonadTrans u, Monad m) => Int -> (m Int)^c -> (t (u m) Int)^c
let add_shipping_mapped fee action = map (+ fee) (lift (lift action))

run_example : Result String Int
let run_example =
  let action : ReaderT String (ReaderT Int (Result String)) Int = add_shipping 200 (Ok 2500)
  run_reader (run_reader action "us") 1
"#;
    let (diags, dicts) = check_all(&[
        ("Trans.Classes", classes),
        ("Trans.Reader", reader),
        ("Trans.Use", consumer),
    ]);
    let errors: Vec<_> = diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(
        errors.is_empty(),
        "expected clean cross-module check: {errors:?}"
    );
    assert!(
        dicts.iter().any(has_apply),
        "expected Dict::Apply in synthesized dictionaries: {dicts:?}"
    );
}

#[test]
fn quantified_superclass_alpha_equivalent_diamond_collapses() {
    let src = r"
module Trans.Diamond exposing (use_both)

class (forall m. Monad m => Monad (t m)) => LeftTrans t =
  left_lift : forall m a. Monad m => m a -> t m a

class (forall n. Monad n => Monad (t n)) => RightTrans t =
  right_lift : forall n a. Monad n => n a -> t n a

class (LeftTrans t, RightTrans t) => BothTrans t =
  both_tag : String

use_both : (BothTrans t, Monad m) => m Int -> t m Int
let use_both ma = do {
  x <- left_lift ma
  pure (x + 1)
}
";
    let errors = error_codes(&[("Trans.Diamond", src)]);
    assert!(
        errors.is_empty(),
        "alpha-equivalent quantified superclass diamond must collapse cleanly: {errors:?}"
    );
}

#[test]
fn quantified_superclass_strict_overlap_rejects_distinct_quant_and_global_overlap() {
    let distinct_quant = r"
module Trans.ConflictQuant exposing (bad)

class (forall m. Monad m => Monad (t m)) => TransA t =
  lift_a : forall m a. Monad m => m a -> t m a

class (forall m. Applicative m => Monad (t m)) => TransB t =
  lift_b : forall m a. Applicative m => m a -> t m a

bad : (TransA t, TransB t, Monad m) => m Int -> t m Int
let bad ma = do {
  x <- lift_a ma
  pure x
}
";
    let errs = error_codes(&[("Trans.ConflictQuant", distinct_quant)]);
    assert!(
        errs.iter().any(|(c, _)| *c == codes::C003),
        "two distinct quantified givens matching Monad (t m) must emit C003: {errs:?}"
    );

    let quant_vs_global = r"
module Trans.ConflictGlobal exposing (bad)

class (forall m. Monad m => Monad (t m)) => MonadTrans t =
  lift : forall m a. Monad m => m a -> t m a

type BoxT (m : Type -> Type) a = BoxT (m a)

instance Functor m => Functor (BoxT m) =
  let map f (BoxT ma) = BoxT (map f ma)

instance Applicative m => Applicative (BoxT m) =
  let pure x = BoxT (pure x)
  let map2 f (BoxT a) (BoxT b) = BoxT (map2 f a b)

instance Monad m => Monad (BoxT m) =
  let flat_map f (BoxT ma) = BoxT (flat_map (fun a -> match f a with | BoxT mb -> mb) ma)

instance MonadTrans BoxT =
  let lift ma = BoxT ma

bad : (MonadTrans BoxT, Monad m) => m Int -> BoxT m Int
let bad ma = do {
  x <- lift ma
  pure x
}
";
    let errs = error_codes(&[("Trans.ConflictGlobal", quant_vs_global)]);
    assert!(
        errs.iter().any(|(c, _)| *c == codes::C003),
        "quantified given overlapping matching global instance must emit C003: {errs:?}"
    );
}

#[test]
fn quantified_superclass_instance_missing_obligation_reports_c001_on_instance() {
    let src = r"
module Trans.Missing exposing (BadT(..))

class (forall m. Monad m => Monad (t m)) => MonadTrans t =
  lift : forall m a. Monad m => m a -> t m a

type BadT (m : Type -> Type) a = BadT (m a)

instance MonadTrans BadT =
  let lift ma = BadT ma
";
    let (diags, _) = check_all(&[("Trans.Missing", src)]);
    let c001: Vec<_> = diags.iter().filter(|d| d.code == codes::C001).collect();
    assert!(
        !c001.is_empty(),
        "missing quantified superclass obligation must emit C001: {diags:?}"
    );
    let msg = &c001[0].message;
    assert!(
        msg.contains("MonadTrans") && msg.contains("Monad"),
        "C001 must name both the quantified superclass context and missing obligation: {msg}"
    );
}

#[test]
fn quantified_superclass_rejects_self_cycle_mutual_instance_cycle_and_class_cycle() {
    let self_cycle = r#"
module Trans.SelfCycle exposing (LoopT(..))

class Wrap (m : Type -> Type) =
  wrap_op : String

class (forall m. Wrap m => Q (t m)) => P t =
  p_op : String

class Q (f : Type -> Type) =
  q_op : String

type LoopT (m : Type -> Type) a = LoopT (m a)

// Passes Paterson (P LoopT is smaller than Q (LoopT m)), so without excluding
// `P LoopT` during its own superclass check, `P LoopT` would discharge itself!
instance (P LoopT, Wrap m) => Q (LoopT m) =
  let q_op = "q"

instance P LoopT =
  let p_op = "p"
"#;
    let errs = error_codes(&[("Trans.SelfCycle", self_cycle)]);
    assert!(
        errs.iter().any(|(c, _)| *c == codes::C001),
        "self-cycle discharging itself via own instance must fail with C001: {errs:?}"
    );

    let class_cycle_direct = r"
module Trans.ClassCycleDirect exposing (CycleA(..), CycleB(..))

class Wrap (m : Type -> Type) =
  wrap_op : String

class (forall m. Wrap m => CycleB (t m)) => CycleA t =
  a_op : String

class (forall m. Wrap m => CycleA t) => CycleB (f : Type -> Type) =
  b_op : String
";
    let errs = error_codes(&[("Trans.ClassCycleDirect", class_cycle_direct)]);
    assert!(
        errs.iter().any(|(c, _)| *c == codes::C008),
        "cyclic quantified superclass definitions must emit C008: {errs:?}"
    );

    let mutual_inst = r#"
module Trans.MutualInstCycle exposing (BoxA(..))

class Wrap (m : Type -> Type) =
  wrap_op : String

class (forall m. Wrap m => Q (t m)) => P t =
  p_op : String

class Q (f : Type -> Type) =
  q_op : String

class (forall m. Wrap m => S (t m)) => R t =
  r_op : String

class S (f : Type -> Type) =
  s_op : String

type BoxA (m : Type -> Type) a = BoxA (m a)

instance (R BoxA, Wrap m) => Q (BoxA m) =
  let q_op = "q"

instance (P BoxA, Wrap m) => S (BoxA m) =
  let s_op = "s"

instance P BoxA =
  let p_op = "p"

instance R BoxA =
  let r_op = "r"
"#;
    let errs = error_codes(&[("Trans.MutualInstCycle", mutual_inst)]);
    assert!(
        errs.iter().any(|(c, _)| *c == codes::C008),
        "mutual instance superclass cycle must emit C008: {errs:?}"
    );
}

#[test]
fn quantified_constraints_validate_positions_nesting_and_paterson() {
    let in_gadt = r"
module Trans.BadGadt exposing (Box(..))

type Box (t : (Type -> Type) -> Type -> Type) =
  | (forall m. Monad m => Monad (t m)) => MkBox Int : Box t
";
    assert!(
        error_codes(&[("Trans.BadGadt", in_gadt)])
            .iter()
            .any(|(c, _)| *c == codes::T002),
        "quantified constraint in GADT context must emit T002"
    );

    let non_terminating = r"
module Trans.BadPaterson exposing (Grow(..))

class (forall m. Monad (t m) => Monad (t m)) => Grow t =
  grow : String
";
    assert!(
        error_codes(&[("Trans.BadPaterson", non_terminating)])
            .iter()
            .any(|(c, _)| *c == codes::C007),
        "non-shrinking quantified superclass premise must emit C007"
    );

    let non_terminating_inst = r"
module Trans.BadInstPaterson exposing (Wrap(..))

type Wrap (f : Type -> Type) = Wrap (f Int)

instance (forall a. Eq a => Eq (List (f a))) => Eq (Wrap f) =
  let eq (Wrap _) (Wrap _) = true
";
    assert!(
        error_codes(&[("Trans.BadInstPaterson", non_terminating_inst)])
            .iter()
            .any(|(c, _)| *c == codes::C007),
        "non-shrinking quantified constraint in instance context must emit C007"
    );

    let nested_in_sig = r"
module Trans.NestedQuant exposing (bad)

bad : (forall a. (forall b. Eq b => Eq (g b)) => Eq (f a)) => f Int -> Bool
let bad _ = true
";
    assert!(
        error_codes(&[("Trans.NestedQuant", nested_in_sig)])
            .iter()
            .any(|(c, _)| *c == codes::T002),
        "nested quantified constraint in signature must emit T002"
    );

    let forbidden_head = r"
module Trans.ForbiddenHead exposing (bad)

bad : (forall a. Eq a => Dup (f a)) => f Int -> Bool
let bad _ = true
";
    assert!(
        error_codes(&[("Trans.ForbiddenHead", forbidden_head)])
            .iter()
            .any(|(c, _)| *c == codes::C012),
        "compiler-owned head in quantified signature constraint must emit C012"
    );
}

#[test]
fn quantified_constraints_rose_tree_eq_ord_show_and_generic_containers_across_modules() {
    let tree_mod = r#"
module Tree.Def exposing (Tree(..), same_nested, forward_eq)

type Tree (f : Type -> Type) a =
  Node a (f (Tree f a))

instance (Eq a, forall b. Eq b => Eq (f b)) => Eq (Tree f a) =
  let eq (Node x xs) (Node y ys) = eq x y && eq xs ys

instance (Ord a, forall b. Eq b => Eq (f b), forall b. Ord b => Ord (f b)) => Ord (Tree f a) =
  let compare (Node x xs) (Node y ys) =
    match compare x y with
    | EQ -> compare xs ys
    | o -> o

instance (Show a, forall b. Show b => Show (f b)) => Show (Tree f a) =
  let show (Node x xs) = "Node " ++ show x ++ " " ++ show xs

same_nested : (forall a. Eq a => Eq (f a)) => f (Option Int) -> f (Option Int) -> Bool
let same_nested xs ys = xs == ys

forward_eq : (forall a. Eq a => Eq (f a)) => Tree f Int -> Tree f Int -> Bool
let forward_eq a b = a == b
"#;
    let use_mod = r"
module Tree.Use exposing (check_trees)

import Tree.Def exposing (Tree(..), same_nested, forward_eq)

check_trees : Bool
let check_trees =
  let t1 : Tree List Int = Node 1 [Node 2 [], Node 3 []]
  let t2 : Tree List Int = Node 1 [Node 2 [], Node 4 []]
  let o1 : Tree Option Int = Node 1 (Some (Node 2 None))
  let o2 : Tree Option Int = Node 1 (Some (Node 2 None))
  let nested : Tree List (Tree Option Int) = Node o1 [Node o2 []]
  let s = show t1
  t1 != t2 && compare t1 t2 == LT && o1 == o2 && nested == nested && same_nested [Some 1] [Some 1] && forward_eq t1 t1 && s == s
";
    let (def_diags, def_dicts) = check_all(&[("Tree.Def", tree_mod)]);
    let def_errors: Vec<_> = def_diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(
        def_errors.is_empty(),
        "rose tree module must check cleanly: {def_errors:?}"
    );
    assert!(
        def_dicts.iter().any(has_apply),
        "expected Dict::Apply inside Tree.Def for quantified container elimination: {def_dicts:?}"
    );
    let (diags, dicts) = check_all(&[("Tree.Def", tree_mod), ("Tree.Use", use_mod)]);
    let errors: Vec<_> = diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(
        errors.is_empty(),
        "rose tree with Eq/Ord/Show quantified constraints must check cleanly across modules: {errors:?}"
    );
    assert!(
        dicts.iter().any(has_lambda),
        "expected Dict::Lambda at Tree.Use call sites for quantified container introduction: {dicts:?}"
    );
}

#[test]
fn quantified_constraint_rejects_non_preserving_container_and_global_overlap() {
    let missing_container = r"
module Tree.NoEq exposing (bad)

type OpaqueBox a = OpaqueBox a

same_box : (forall a. Eq a => Eq (f a)) => f Int -> f Int -> Bool
let same_box x y = x == y

bad : Bool
let bad = same_box (OpaqueBox 1) (OpaqueBox 1)
";
    let errs = error_codes(&[("Tree.NoEq", missing_container)]);
    assert!(
        errs.iter().any(|(c, _)| *c == codes::C001),
        "non-Eq container passed to quantified Eq constraint must emit C001: {errs:?}"
    );

    let overlap_global = r"
module Tree.OverlapGlobal exposing (bad)

type Box a = Box a

instance Eq a => Eq (Box a) =
  let eq (Box x) (Box y) = x == y

bad : (forall a. Eq a => Eq (Box a)) => Box Int -> Box Int -> Bool
let bad x y = x == y
";
    let errs = error_codes(&[("Tree.OverlapGlobal", overlap_global)]);
    assert!(
        errs.iter().any(|(c, _)| *c == codes::C003),
        "direct quantified given overlapping global instance must emit C003: {errs:?}"
    );
}

#[test]
fn quantified_superclass_in_type_module_contract_checks_and_zonks_kinds() {
    let src = r"
module Trans.Contract exposing (TransSig)

type module TransSig =
  class (forall m. Monad m => Monad (t m)) => Trans t =
    lift_val : forall m a. Monad m => m a -> t m a
";
    let errs = error_codes(&[("Trans.Contract", src)]);
    assert!(
        errs.is_empty(),
        "type module class with quantified superclass must check cleanly: {errs:?}"
    );
}
