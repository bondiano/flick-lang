//! Rewrites of a known `match` and of calls of `Option`, each with a rule.

use std::sync::LazyLock;

use flick_ir::{Expr, ExprKind, ItemKind};

use super::super::{Place, problems};
use super::{book, named};
use crate::ir::region::tests::{Built, LIGHTS, build_with};
use crate::ir::region::{Kept, NotTaken};
use crate::logic::rewrite::proof::Rejected;
use crate::logic::rewrite::{Basis, Rules, Undecided};

/// A function for each rule, and after it the same with the rule applied.
const PLACES: &str = "
none_1 : Light -> Light
let none_1 light = match None with
  | None -> light
  | Some it -> back it

none_1_after : Light -> Light
let none_1_after light = light

some_2 : Light -> (Light, Light)
let some_2 light = match Some (back light) with
  | None -> (light, light)
  | Some it -> (it, it)

some_2_after : Light -> (Light, Light)
let some_2_after light =
  let it = back light
  (it, it)

some_2_twice : Light -> (Light, Light)
let some_2_twice light = (back light, next (back (back light)))

some_2_other : Light -> (Light, Light)
let some_2_other light = (light, light)

some_1 : Light -> (Light, Light)
let some_1 light = match Some (back light) with
  | Some it -> (it, it)
  | None -> (light, light)

some_1_after : Light -> (Light, Light)
let some_1_after light =
  let it = back light
  (it, it)

none_2 : Light -> Light
let none_2 light = match None with
  | Some it -> back it
  | None -> light

none_2_after : Light -> Light
let none_2_after light = light

unknown : Option Light -> Light -> Light
let unknown asked light = match asked with
  | None -> light
  | Some it -> back it

unknown_after : Option Light -> Light -> Light
let unknown_after asked light = light

truly : Light -> Light
let truly light = if true then next light else back light

truly_after : Light -> Light
let truly_after light = next light

falsely : Light -> Light
let falsely light = if false then next light else back light

falsely_after : Light -> Light
let falsely_after light = back light

either : Bool -> Light -> Light
let either go light = if go then next light else next light

either_after : Bool -> Light -> Light
let either_after go light = next light

different : Bool -> Light -> Light
let different go light = if go then next light else back light

is_red : Light -> Bool
let is_red light = match light with
  | Red -> true
  | _ -> false

asked_red : Light -> Light
let asked_red light = if is_red light then next light else next light

asked_red_after : Light -> Light
let asked_red_after light = next light

pair_1 : Light -> Light -> Light
let pair_1 light other = match (light, other) with | (it, _) -> it

pair_1_after : Light -> Light -> Light
let pair_1_after light other = light

pair_2 : Light -> Light -> Light
let pair_2 light other = match (light, other) with | (_, it) -> it

pair_2_after : Light -> Light -> Light
let pair_2_after light other = other

left_out : Light -> Light -> Light
let left_out light other = match (light, back other) with | (it, _) -> it

left_out_first : Light -> Light -> Light
let left_out_first light other = match (back light, other) with | (_, it) -> it

truth : Bool -> Bool
let truth go = if go then true else false

truth_after : Bool -> Bool
let truth_after go = go

untruth : Bool -> Bool
let untruth go = if go then false else true

red_truth : Light -> Bool
let red_truth light = if is_red light then true else false

red_truth_after : Light -> Bool
let red_truth_after light = is_red light

warm : Light -> Option Light
let warm light = match light with
  | Blue -> None
  | other -> Some other

mixed : Light -> Light -> Light
let mixed light other = if is_red light then other else back other

mixed_warm : Light -> Light -> Option Light
let mixed_warm light other = if is_red light then None else Some other

map_none : Light -> Option Light
let map_none light = Option.map next None

map_none_after : Light -> Option Light
let map_none_after light = None

map_none_call : Light -> Option Light
let map_none_call light = Option.map (mixed (back light)) None

map_some : Light -> Option Light
let map_some light = Option.map next (Some light)

map_some_after : Light -> Option Light
let map_some_after light = Some (next light)

map_some_call : Light -> Option Light
let map_some_call light = Option.map next (Some (back light))

map_some_call_after : Light -> Option Light
let map_some_call_after light = Some (next (back light))

bind_some : Light -> Option Light
let bind_some light = Option.bind warm (Some light)

bind_some_after : Light -> Option Light
let bind_some_after light = warm light

bind_some_call : Light -> Option Light
let bind_some_call light = Option.bind (mixed_warm (back light)) (Some light)

bind_some_call_after : Light -> Option Light
let bind_some_call_after light = mixed_warm (back light) light

bind_none : Light -> Option Light
let bind_none light = Option.bind warm None

bind_none_after : Light -> Option Light
let bind_none_after light = None

bind_none_call : Light -> Option Light
let bind_none_call light = Option.bind (mixed_warm (back light)) None

default_some : Light -> Light -> Light
let default_some light other = Option.with_default light (Some other)

default_some_after : Light -> Light -> Light
let default_some_after light other = other

default_some_call : Light -> Light -> Light
let default_some_call light other = Option.with_default (back light) (Some other)

default_none : Light -> Light
let default_none light = Option.with_default light None

default_none_after : Light -> Light
let default_none_after light = light

default_none_call : Light -> Light
let default_none_call light = Option.with_default (back light) None

default_none_call_after : Light -> Light
let default_none_call_after light = back light

// a function with the type of `Option.map`
dropped : (a -> b) -> Option a -> Option b
let dropped f value = match value with
  | None -> None
  | Some _ -> None

dropped_some : Light -> Option Light
let dropped_some light = dropped next (Some light)

class Tint t =
  tint : Tag t -> Option Light -> Option Light

type Tag t = | Tag

type Bright = | Bright

type Dark = | Dark

instance Tint Bright =
  let tint _ light = Option.map next light

instance Tint Dark =
  let tint _ light = Option.map back light

bright : Light -> Option Light
let bright light = tint (Tag : Tag Bright) (Some light)

dark : Light -> Option Light
let dark light = tint (Tag : Tag Dark) (Some light)

broken : Int -> Int -> Int
let broken a b = match (Int.unsafe_div a b, Int.unsafe_div b a) with | (it, _) -> it

broken_swapped : Int -> Int -> Int
let broken_swapped a b = match (Int.unsafe_div b a, Int.unsafe_div a b) with | (_, it) -> it

numbers : Int -> Int -> Int
let numbers a b = match (a, b) with | (it, _) -> it
";

static BUILT: LazyLock<Built> = LazyLock::new(|| {
    let lights = LIGHTS.replace("import Int\n", "import Int\nimport Option\n");
    build_with(&format!("{lights}{PLACES}"), &["Prelude", "Option"])
});

#[test]
fn each_rule_has_a_proof_of_its_own() {
    let built = &*BUILT;
    for (function, rule) in [
        ("none_1", "RW-D01/none-1"),
        ("some_2", "RW-D01/some-2"),
        ("some_1", "RW-D01/some-1"),
        ("none_2", "RW-D01/none-2"),
        ("truly", "RW-D02/literal"),
        ("falsely", "RW-D03/literal"),
        ("either", "RW-D04/value"),
        ("pair_1", "RW-D05/pair-1"),
        ("pair_2", "RW-D05/pair-2"),
        ("truth", "RW-D10/bool"),
        ("map_none", "RW-C01/value"),
        ("map_some", "RW-C03/value"),
        ("bind_some", "RW-C04/some"),
        ("bind_none", "RW-C04/none"),
        ("default_some", "RW-C06/some"),
        ("default_none", "RW-C06/none"),
    ] {
        let at = Place::of(built, (function, &[0]));
        let after = at.body_of(&format!("{function}_after"));
        let proof = at.certified(&after).expect("a proof");
        assert_eq!(named(proof.graph()), [rule], "{function}");
        let accepted = at.check(&after, &proof);
        let (module, basis) = accepted.unwrap_or_else(|why| panic!("{function}: {why:?}"));
        assert_eq!(basis, Basis::Kernel);
        assert_eq!(problems(built, module), Vec::<String>::new());
    }
}

#[test]
fn what_the_simplifier_does_to_data_names_the_rule() {
    let built = &*BUILT;
    for (function, rule) in [
        ("none_1", "RW-D01/none-1"),
        ("none_2", "RW-D01/none-2"),
        ("truly", "RW-D02/literal"),
        ("falsely", "RW-D03/literal"),
        ("pair_1", "RW-D05/pair-1"),
        ("pair_2", "RW-D05/pair-2"),
        ("truth", "RW-D10/bool"),
    ] {
        Place::of(built, (function, &[0])).simplifies_by(&[rule]);
    }
}

/// Why the checker refuses a proof from a writer that does not look at the
/// premises of the rules.
fn careless(at: &Place, after: &str, rule: &str) -> String {
    let rules = Rules::new(at.taken.region().body.span).careless();
    let after = at.body_of(after);
    let proof = at.source.certify(&at.taken, &at.task, &after, book(&rules));
    let proof = proof.expect("a proof");
    assert_eq!(named(proof.graph()), [rule]);
    why(at.check(&after, &proof).map(|_| ()))
}

fn why(kept: Result<(), Kept>) -> String {
    match kept {
        Err(Kept::Undecided(Undecided::Invalid(Rejected::Step { why, .. }))) => format!("{why:?}"),
        other => panic!("{other:?}"),
    }
}

/// A part that the rule leaves out or moves has to be there already.
#[test]
fn a_rule_leaves_out_no_code_that_runs() {
    let built = &*BUILT;
    for (place, after, rule, variable) in [
        ("asked_red", "asked_red_after", "RW-D04/value", "p"),
        ("left_out", "pair_1_after", "RW-D05/pair-1", "v2"),
        ("left_out_first", "pair_2_after", "RW-D05/pair-2", "v1"),
        ("red_truth", "red_truth_after", "RW-D10/bool", "p"),
        ("map_none_call", "map_none_after", "RW-C01/value", "f"),
        ("map_some_call", "map_some_call_after", "RW-C03/value", "v"),
        ("bind_some_call", "bind_some_call_after", "RW-C04/some", "f"),
        ("bind_none_call", "bind_none_after", "RW-C04/none", "f"),
        (
            "default_some_call",
            "default_some_after",
            "RW-C06/some",
            "f",
        ),
        (
            "default_none_call",
            "default_none_call_after",
            "RW-C06/none",
            "f",
        ),
    ] {
        let at = Place::of(built, (place, &[0]));
        let why = careless(&at, after, rule);
        let says = format!("what stands for `{variable}` of `{rule}` is not a value");
        assert!(why.contains(&says), "{place}: {why}");
        // an honest writer names no rule, and computing both sides is enough
        // where no condition is open
        let after = at.body_of(after);
        let proof = at.certified(&after).expect("a proof");
        assert_eq!(named(proof.graph()), Vec::<&str>::new(), "{place}");
        assert_eq!(at.check(&after, &proof).is_ok(), variable != "p", "{place}");
    }
}

#[test]
fn another_arm_function_or_instance_has_no_proof() {
    let built = &*BUILT;
    for (place, after) in [
        // the arm that is not taken, and a constructor that is not known
        ("some_2", "some_2_other"),
        ("some_1", "some_2_other"),
        ("unknown", "unknown_after"),
        ("truly", "falsely_after"),
        ("falsely", "truly_after"),
        ("different", "either_after"),
        ("pair_1", "pair_2_after"),
        ("pair_2", "pair_1_after"),
        ("untruth", "truth_after"),
        ("map_some", "map_none_after"),
        ("bind_some", "map_some_after"),
        ("default_some", "pair_1_after"),
        // a function and an instance of the same type
        ("dropped_some", "map_some_after"),
        ("bright", "dark"),
    ] {
        let at = Place::of(built, (place, &[0]));
        let after = at.body_of(after);
        let proof = at.certified(&after).expect("a proof");
        assert_eq!(named(proof.graph()), Vec::<&str>::new(), "{place}");
        let why = why(at.check(&after, &proof).map(|_| ()));
        let apart = why.contains("Disproved") || why.contains("Unproved");
        assert!(apart, "{place}: {why}");
    }
}

/// Of two parts that fail, the first one says how the run ends. Such parts are
/// outside the domain, so no rule can leave one out, swap them or add one.
#[test]
fn a_part_that_may_fail_is_on_no_side() {
    let built = &*BUILT;
    let source = built.source();
    let broken = source.lights(("broken", &[0]));
    assert!(matches!(broken, Err(NotTaken::NoAddress)), "{broken:?}");
    let at = Place::of(built, ("numbers", &[0]));
    for after in ["broken", "broken_swapped"] {
        let after = body(built, after);
        let refused = at.certified(&after).map(|_| ());
        let refused = matches!(refused, Err(Kept::Undecided(Undecided::Refused(_))));
        assert!(refused, "{after:?}");
    }
}

/// The body of a function, whether a region could be taken there or not.
fn body(built: &Built, function: &str) -> Expr {
    let mut items = built.program.modules.iter().flat_map(|ir| &ir.items);
    let found = items.find_map(|item| match &item.kind {
        ItemKind::Value { name, body, .. } if name == function => Some(body),
        _ => None,
    });
    match found.map(|body| &body.kind) {
        Some(ExprKind::Lambda { body, .. }) => (**body).clone(),
        _ => panic!("no function {function}"),
    }
}
