use super::check_all;
use crate::diagnostics::codes;
use crate::resolve::{self, Module, NO_GENERATED};
use crate::source::SourceMap;
use crate::syntax;

#[test]
fn deriving_via_rejects_opaque_and_unexported_constructors_across_modules() {
    let hidden = (
        "App.Hidden",
        "module App.Hidden exposing (OpaqueCount, SecretCount, PublicCount(..))
import Std.Base exposing (Semigroup(..))

opaque unboxed type OpaqueCount = OpaqueCount Int
instance Semigroup OpaqueCount =
  let combine (OpaqueCount a) (OpaqueCount b) = OpaqueCount (a + b)

unboxed type SecretCount = SecretCount Int
instance Semigroup SecretCount =
  let combine (SecretCount a) (SecretCount b) = SecretCount (a + b)

unboxed type PublicCount = PublicCount Int
instance Semigroup PublicCount =
  let combine (PublicCount a) (PublicCount b) = PublicCount (a + b)
",
    );
    let consumer = (
        "App.Use",
        "module App.Use exposing (..)
import Std.Base exposing (Semigroup(..))
import App.Hidden exposing (OpaqueCount, SecretCount, PublicCount(..))

unboxed type BadOpaque = BadOpaque Int
  deriving Semigroup via OpaqueCount

unboxed type BadSecret = BadSecret Int
  deriving Semigroup via SecretCount

unboxed type GoodPublic = GoodPublic Int
  deriving Semigroup via PublicCount
",
    );
    let (diagnostics, _) = check_all(&[hidden, consumer]);
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    assert!(
        diagnostics.iter().all(|d| d.code == codes::C013),
        "{diagnostics:?}"
    );
    assert!(
        diagnostics.iter().any(|d| d.message.contains("BadOpaque")),
        "{diagnostics:?}"
    );
    assert!(
        diagnostics
            .iter()
            .any(|d| d.message.contains("BadSecret") && d.message.contains("not visible")),
        "{diagnostics:?}"
    );
}

#[test]
fn deriving_via_allows_local_opaque_unboxed_and_parameterized_strategies() {
    let src = "module App.Local exposing (Count, Latest(..), Smallest(..), use_all)
import Std.Base exposing (Semigroup(..), Monoid(..))

unboxed type Last a = Last (Option a)
instance Semigroup (Last a) =
  let combine other last =
    match last with
    | Last (Some _) -> last
    | Last None -> other
instance Monoid (Last a) =
  let empty = Last None

unboxed type Min a = Min a
instance Ord a => Semigroup (Min a) =
  let combine (Min a) (Min b) = if compare b a == LT then Min b else Min a

unboxed type CountSum = CountSum Int
instance Semigroup CountSum =
  let combine (CountSum a) (CountSum b) = CountSum (a + b)
instance Monoid CountSum =
  let empty = CountSum 0

opaque unboxed type Count = Count Int
  deriving Eq, Show
  deriving Semigroup, Monoid via CountSum

unboxed type Latest a = Latest (Option a)
  deriving Eq, Show
  deriving Semigroup, Monoid via (Last a)

unboxed type Smallest a = Smallest a
  deriving Eq, Show
  deriving Semigroup via (Min a)

use_all : (Count, Latest String, Smallest Int)
let use_all =
  ( combine empty (Count 3)
  , combine (Latest (Some \"a\")) (Latest None)
  , combine (Smallest 5) (Smallest 2)
  )
";
    let (diagnostics, _) = check_all(&[("App.Local", src)]);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn deriving_via_supports_option_result_records_tuples_aliases_and_method_own_constraints() {
    let src = "module App.Codec exposing (..)

type alias Encoded a = Result String (Option { value : a; raw : String })

class Wire a =
  encode_pair : Show b => b -> a -> (String, a)
  decode_opt : String -> Encoded a

unboxed type IntWire = IntWire Int

instance Wire IntWire =
  let encode_pair tag (IntWire n) = (show tag ++ \":\" ++ show n, IntWire n)
  let decode_opt s = Ok (Some { value = IntWire 1; raw = s })

type alias IntStrategy = IntWire

unboxed type UserId = UserId Int
  deriving Eq, Show
  deriving Wire via IntStrategy

check_use : (String, UserId, Encoded UserId)
let check_use =
  let (tag, id) = encode_pair true (UserId 7)
  (tag, id, decode_opt \"7\")
";
    let (diagnostics, _) = check_all(&[("App.Codec", src)]);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn deriving_via_rejects_method_constraints_on_class_param_hkt_and_cycles() {
    let src = "module App.BadVia exposing (..)
import Std.Base exposing (Semigroup(..))

class NeedsShow a =
  render : Show a => a -> String

unboxed type Strat = Strat Int
instance NeedsShow Strat =
  let render _ = \"ok\"

unboxed type BadConstraint = BadConstraint Int
  deriving NeedsShow via Strat

class HigherKinded a =
  lift_f : forall (f : Type -> Type). f a -> Int

instance HigherKinded Strat =
  let lift_f _ = 0

unboxed type BadHkt = BadHkt Int
  deriving HigherKinded via Strat

unboxed type SelfLoop = SelfLoop Int
  deriving Semigroup via SelfLoop

unboxed type CycleA = CycleA Int
  deriving Semigroup via CycleB

unboxed type CycleB = CycleB Int
  deriving Semigroup via CycleA
";
    let (diagnostics, _) = check_all(&[("App.BadVia", src)]);
    assert_eq!(diagnostics.len(), 5, "{diagnostics:?}");
    assert!(
        diagnostics.iter().all(|d| d.code == codes::C013),
        "{diagnostics:?}"
    );
    assert!(
        diagnostics
            .iter()
            .any(|d| d.message.contains("NeedsShow BadConstraint") && d.message.contains("render")),
        "{diagnostics:?}"
    );
    assert!(
        diagnostics
            .iter()
            .any(|d| d.message.contains("HigherKinded BadHkt") && d.message.contains("lift_f")),
        "{diagnostics:?}"
    );
    assert!(
        diagnostics
            .iter()
            .any(|d| d.message.contains("SelfLoop") && d.message.contains("itself")),
        "{diagnostics:?}"
    );
    assert!(
        diagnostics
            .iter()
            .any(|d| d.message.contains("cyclic") && d.message.contains("CycleA")),
        "{diagnostics:?}"
    );
    assert!(
        diagnostics
            .iter()
            .any(|d| d.message.contains("cyclic") && d.message.contains("CycleB")),
        "{diagnostics:?}"
    );
}

#[test]
fn deriving_via_resolves_unknown_strategy_and_keeps_imports_used() {
    let bad = "module App.MissingStrat exposing (..)
import Std.Base exposing (Semigroup(..))
unboxed type Count = Count Int
  deriving Semigroup via MissingStrategy
";
    let (diagnostics, _) = check_all(&[("App.MissingStrat", bad)]);
    assert!(
        diagnostics
            .iter()
            .any(|d| d.code == codes::T001 && d.message.contains("MissingStrategy")),
        "{diagnostics:?}"
    );

    // Imported strategy type is marked used by `resolve::uses`, and a missing
    // qualified strategy reports `R002` (not exported).
    let strat = "module App.Strat exposing (CountSum(..))
unboxed type CountSum = CountSum Int
instance Semigroup CountSum =
  let combine (CountSum a) (CountSum b) = CountSum (a + b)
";
    let user = "module App.UseStrat exposing (Count(..))
import App.Strat exposing (CountSum(..))
unboxed type Count = Count Int
  deriving Semigroup via CountSum
";
    let mut sources = SourceMap::default();
    let f1 = sources.add("App.Strat.fl".to_owned(), strat);
    let p1 = syntax::parse(strat, f1);
    let s1 = resolve::module_syntax(&p1.tree, strat, f1);
    let m1 = Module {
        name: "App.Strat",
        file: f1,
        text: strat,
        tree: &p1.tree,
        syntax: &s1,
        generated: NO_GENERATED,
    };
    let (iface1, d1) = resolve::resolve(&m1, &|_| None);
    assert!(d1.is_empty(), "{d1:?}");

    let f2 = sources.add("App.UseStrat.fl".to_owned(), user);
    let p2 = syntax::parse(user, f2);
    let s2 = resolve::module_syntax(&p2.tree, user, f2);
    let m2 = Module {
        name: "App.UseStrat",
        file: f2,
        text: user,
        tree: &p2.tree,
        syntax: &s2,
        generated: NO_GENERATED,
    };
    let (_, d2) = resolve::resolve(&m2, &|name| (name == "App.Strat").then(|| iface1.clone()));
    assert!(
        d2.is_empty(),
        "strategy import should be marked used without warnings: {d2:?}"
    );

    let bad_qual = "module App.BadQual exposing (Count(..))
import App.Strat
unboxed type Count = Count Int
  deriving Semigroup via App.Strat.NoSuchStrat
";
    let f3 = sources.add("App.BadQual.fl".to_owned(), bad_qual);
    let p3 = syntax::parse(bad_qual, f3);
    let s3 = resolve::module_syntax(&p3.tree, bad_qual, f3);
    let m3 = Module {
        name: "App.BadQual",
        file: f3,
        text: bad_qual,
        tree: &p3.tree,
        syntax: &s3,
        generated: NO_GENERATED,
    };
    let (_, d3) = resolve::resolve(&m3, &|name| (name == "App.Strat").then(|| iface1.clone()));
    assert!(
        d3.iter()
            .any(|d| d.code == codes::R004 && d.message.contains("NoSuchStrat")),
        "{d3:?}"
    );
}
