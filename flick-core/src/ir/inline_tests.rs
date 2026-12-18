//! The `@inline` hint of a top-level function on its lowered value: every
//! mode, wherever the hint is written, and none on an unannotated one.

use flick_ir::{InlineHint, ItemKind, Module, Program};

use super::lang_items;
use super::tests::lower_text;

pub(crate) const HINTS: &str = "\
module App.Hints exposing (inc, add_two, add_three, plain, is_even, is_odd, hypot, fallback, doubled)

import Float

@inline
inc : Int -> Int
let inc x = x + 1

@inline always
add_two : Int -> Int
let add_two x = x + 2

add_three : Int -> Int
@inline never
let add_three x = x + 3

plain : Int -> Int
let plain x = hidden x - 1

rec {
  @inline
  is_even : Int -> Bool
  let is_even n = if n == 0 then true else is_odd (n - 1)

  is_odd : Int -> Bool
  @inline never
  let is_odd n = if n == 0 then false else is_even (n - 1)
}

@inline
hypot : Float -> Float -> Float
let hypot a b = Float.sqrt (a * a + b * b)
  @native \"Math.hypot\" when js

@inline never
fallback : Float -> Float -> Float
let fallback a b = Float.sqrt (a * a + b * b)
  @native \"math.Hypot\" when go

@inline always
doubled : Int -> Int
let doubled = (* 2)

@inline never
hidden : Int -> Int
let hidden x = x * x
";

/// The hint of the value `name` of `module`, which must be one.
pub(crate) fn hint_of(module: &Module, name: &str) -> Option<InlineHint> {
    let found = module.items.iter().find_map(|item| match &item.kind {
        ItemKind::Value {
            name: n, inline, ..
        } if n == name => Some(*inline),
        _ => None,
    });
    found.unwrap_or_else(|| panic!("no value `{name}`"))
}

#[test]
fn each_function_carries_its_own_hint() {
    let module = lower_text("App.Hints", HINTS).expect("lowers");
    for (name, hint) in [
        ("inc", Some(InlineHint::Prefer)),
        ("add_two", Some(InlineHint::Always)),
        ("add_three", Some(InlineHint::Never)),
        ("plain", None),
        ("is_even", Some(InlineHint::Prefer)),
        ("is_odd", Some(InlineHint::Never)),
        ("fallback", Some(InlineHint::Never)),
        ("doubled", Some(InlineHint::Always)),
        ("hidden", Some(InlineHint::Never)),
    ] {
        assert_eq!(hint_of(&module, name), hint, "{name}");
    }
}

#[test]
fn a_selected_native_binding_stays_opaque() {
    let module = lower_text("App.Hints", HINTS).expect("lowers");
    let hypot: Vec<&ItemKind> = (module.items.iter())
        .map(|item| &item.kind)
        .filter(|kind| match kind {
            ItemKind::Value { name, .. } => name == "hypot",
            ItemKind::Foreign(foreign) => foreign.name == "hypot",
            _ => false,
        })
        .collect();
    assert!(
        matches!(hypot.as_slice(), [ItemKind::Foreign(_)]),
        "{hypot:?}"
    );
}

#[test]
fn lowered_hints_survive_both_wire_forms() {
    let module = lower_text("App.Hints", HINTS).expect("lowers");
    let program = Program::new("flick test", vec![module], lang_items(), &|_| {
        "Hints.fl".to_owned()
    });
    let back = Program::from_json(&program.to_json()).expect("JSON");
    assert_eq!(
        hint_of(&back.modules[0], "add_three"),
        Some(InlineHint::Never)
    );
    assert_eq!(back, program);
    assert_eq!(Program::from_cbor(&program.to_cbor()), Ok(program));
}
