use std::collections::BTreeMap;

use flick_ir::ItemKind;

use super::{
    assert_cbor_round_trip, assert_distinct_body, assert_same_body, base_origins, project_values,
    validate_lowered,
};
use crate::ir::identity::{DefId, ModuleId, ModuleIdentity, ValueId, canonical_body, closed_code};
use crate::ir::tests::{check_text, lower_text};

#[test]
fn alpha_renaming_control_loops_and_handlers() {
    let source = "\
module ControlAndEffects exposing (..)

effect Emit =
  control emit : Int ->{} Int

type error Boom = Boom Int

loop_a : Int -> Int
let loop_a n =
  let mut acc = 0
  'outer: while acc < n do {
    let mut inner = 0
    'inner: while inner < 3 do {
      inner = inner + 1
      if inner == 2 then break 'outer
      continue 'inner
    }
    acc = acc + 1
  }
  acc

loop_b : Int -> Int
let loop_b limit =
  let mut total = 0
  'first: while total < limit do {
    let mut step = 0
    'second: while step < 3 do {
      step = step + 1
      if step == 2 then break 'first
      continue 'second
    }
    total = total + 1
  }
  total

loop_break_inner : Int -> Int
let loop_break_inner n =
  let mut acc = 0
  'outer: while acc < n do {
    let mut inner = 0
    'inner: while inner < 3 do {
      inner = inner + 1
      if inner == 2 then break 'inner
      continue 'inner
    }
    acc = acc + 1
  }
  acc

handle_a : (Unit ->{Emit; Boom} Int) ->{} Int
let handle_a body =
  try body () with
  | Emit.emit x -> resume (x + 1)
  | Boom code -> code
  | return v -> v * 2

handle_b : (Unit ->{Emit; Boom} Int) ->{} Int
let handle_b thunk =
  try thunk () with
  | Emit.emit payload -> resume (payload + 1)
  | Boom err -> err
  | return result -> result * 2

nested_handle_a : (Unit ->{Emit} Int) ->{} Int
let nested_handle_a run =
  try
    try run () with
    | Emit.emit x -> resume (x + 1)
  with
  | Emit.emit y -> resume (y * 2)

nested_handle_b : (Unit ->{Emit} Int) ->{} Int
let nested_handle_b action =
  try
    try action () with
    | Emit.emit inner -> resume (inner + 1)
  with
  | Emit.emit outer -> resume (outer * 2)
";
    let bodies = project_values("ControlAndEffects", source);
    assert_same_body(&bodies, "loop_a", "loop_b");
    assert_distinct_body(&bodies, "loop_a", "loop_break_inner");
    assert_same_body(&bodies, "handle_a", "handle_b");
    assert_same_body(&bodies, "nested_handle_a", "nested_handle_b");
}

#[test]
fn alpha_renaming_local_storage_regions_comprehensions_and_lazy_lets() {
    let source = "\
module StorageAndLazy exposing (..)

storage_a : Int -> Int
let storage_a start = mut outer {
  let c : Local outer { mut n : Int } = { n = start }
  c.n = c.n + 1
  c.n
}

storage_b : Int -> Int
let storage_b init = mut region_name {
  let cell : Local region_name { mut n : Int } = { n = init }
  cell.n = cell.n + 1
  cell.n
}

nested_storage_outer : Int -> Int
let nested_storage_outer seed = mut outer {
  let a : Local outer { mut n : Int } = { n = seed }
  mut inner {
    let b : Local inner { mut n : Int } = { n = 10 }
    a.n = b.n + 1
    a.n
  }
}

nested_storage_outer_renamed : Int -> Int
let nested_storage_outer_renamed init = mut r1 {
  let x : Local r1 { mut n : Int } = { n = init }
  mut r2 {
    let y : Local r2 { mut n : Int } = { n = 10 }
    x.n = y.n + 1
    x.n
  }
}

nested_storage_inner_instead : Int -> Int
let nested_storage_inner_instead seed = mut outer {
  let a : Local outer { mut n : Int } = { n = seed }
  mut inner {
    let b : Local inner { mut n : Int } = { n = 10 }
    b.n = a.n + 1
    b.n
  }
}

region_param_a : Local s { mut n : Int } ->{mut s} Int
let region_param_a c =
  c.n = c.n + 1
  c.n

region_param_b : Local r { mut n : Int } ->{mut r} Int
let region_param_b cell =
  cell.n = cell.n + 1
  cell.n

for_comp_a : List Int -> List Int
let for_comp_a xs = [for x <- xs yield x + 1]

for_comp_b : List Int -> List Int
let for_comp_b items = [for item <- items yield item + 1]

for_do_a : List Int -> Int
let for_do_a xs =
  let mut sum = 0
  'scan: for x <- xs do {
    if x == 0 then break 'scan
    sum = sum + x
  }
  sum

for_do_b : List Int -> Int
let for_do_b values =
  let mut total = 0
  'walk: for v <- values do {
    if v == 0 then break 'walk
    total = total + v
  }
  total

lazy_let_a : Int ->{} Int
let lazy_let_a seed =
  let lazy x = seed + 1
  await x

lazy_let_b : Int ->{} Int
let lazy_let_b input =
  let lazy cached = input + 1
  await cached
";
    let bodies = project_values("StorageAndLazy", source);
    assert_same_body(&bodies, "storage_a", "storage_b");
    assert_same_body(
        &bodies,
        "nested_storage_outer",
        "nested_storage_outer_renamed",
    );
    assert_distinct_body(
        &bodies,
        "nested_storage_outer",
        "nested_storage_inner_instead",
    );
    assert_same_body(&bodies, "region_param_a", "region_param_b");
    assert_same_body(&bodies, "for_comp_a", "for_comp_b");
    assert_same_body(&bodies, "for_do_a", "for_do_b");
    assert_same_body(&bodies, "lazy_let_a", "lazy_let_b");
}

#[test]
fn capture_sensitive_counterexamples_distinguish_inner_outer_and_global_bindings() {
    let source = "\
module Capture exposing (..)

x : Int
let x = 100

ref_inner : Int -> Int
let ref_inner x =
  let x = x + 1
  x

ref_inner_renamed : Int -> Int
let ref_inner_renamed outer =
  let inner = outer + 1
  inner

ref_outer : Int -> Int
let ref_outer outer =
  let inner = outer + 1
  outer

ref_global_same_spelling : Int -> Int
let ref_global_same_spelling outer =
  let inner = outer + 1
  x

local_fun_rec : Int -> Int
let local_fun_rec n =
  let f k = k * 2 + 10
  f : Int -> Int
  let rec f m = if m == 0 then 0 else f (m - 1)
  f n

local_fun_nonrec_calls_outer : Int -> Int
let local_fun_nonrec_calls_outer n =
  let f k = k * 2 + 10
  let f m = if m == 0 then 0 else f (m - 1)
  f n
";
    let bodies = project_values("Capture", source);
    assert_same_body(&bodies, "ref_inner", "ref_inner_renamed");
    assert_distinct_body(&bodies, "ref_inner", "ref_outer");
    assert_distinct_body(&bodies, "ref_inner", "ref_global_same_spelling");
    assert_distinct_body(&bodies, "ref_outer", "ref_global_same_spelling");
    assert_distinct_body(&bodies, "local_fun_rec", "local_fun_nonrec_calls_outer");

    let module = lower_text("Capture", source).expect("checked");
    let origins = base_origins("Capture");
    let global_id = ValueId {
        origin: "workspace:capture".to_owned(),
        module: "Capture".to_owned(),
        name: "x".to_owned(),
    };
    let ref_inner_item = module
        .items
        .iter()
        .find(|i| matches!(&i.kind, ItemKind::Value { name, .. } if name == "ref_inner"))
        .expect("ref_inner");
    let ref_global_item = module
        .items
        .iter()
        .find(
            |i| matches!(&i.kind, ItemKind::Value { name, .. } if name == "ref_global_same_spelling"),
        )
        .expect("ref_global_same_spelling");
    assert!(
        !canonical_body(ref_inner_item, &origins)
            .expect("inner")
            .references
            .contains(&global_id)
    );
    assert!(
        canonical_body(ref_global_item, &origins)
            .expect("global")
            .references
            .contains(&global_id)
    );
}

#[test]
fn exported_name_separation_keeps_distinct_def_ids_with_shared_body_hash() {
    let source = "\
module Exports exposing (alpha_entry, beta_entry)

type Choice =
  | First Int
  | Second Int

alpha_entry : Choice -> Int
let alpha_entry item =
  step : Int -> Int
  let rec step count =
    if count <= 0 then 0 else count + step (count - 1)
  match item with
  | First x | Second x -> step x

beta_entry : Choice -> Int
let beta_entry value =
  loop_sum : Int -> Int
  let rec loop_sum remaining =
    if remaining <= 0 then 0 else remaining + loop_sum (remaining - 1)
  match value with
  | First n | Second n -> loop_sum n
";
    let (module, iface) = check_text("Exports", source).expect("checked exports");
    validate_lowered(&module);
    let origins = base_origins("Exports");
    let module_map = BTreeMap::from([(
        "Exports".to_owned(),
        ModuleIdentity::Source(ModuleId {
            package: "workspace:exports".to_owned(),
            name: "Exports".to_owned(),
        }),
    )]);

    let def_for = |wanted: &str| {
        let export = iface
            .exports
            .iter()
            .find(|e| e.entity.name == wanted)
            .unwrap_or_else(|| panic!("missing export `{wanted}`"));
        DefId::from_export(export, &module_map).expect("resolved DefId")
    };
    let body_for = |wanted: &str| {
        let item = module
            .items
            .iter()
            .find(|i| matches!(&i.kind, ItemKind::Value { name, .. } if name == wanted))
            .unwrap_or_else(|| panic!("missing item `{wanted}`"));
        let body = canonical_body(item, &origins).expect("canonical body");
        assert_cbor_round_trip(&body);
        body
    };

    let def_alpha = def_for("alpha_entry");
    let def_beta = def_for("beta_entry");
    assert_ne!(def_alpha, def_beta);
    assert_eq!(def_alpha.entity().name, "alpha_entry");
    assert_eq!(def_beta.entity().name, "beta_entry");

    let body_alpha = body_for("alpha_entry");
    let body_beta = body_for("beta_entry");
    assert_eq!(body_alpha.bytes(), body_beta.bytes());
    assert_eq!(body_alpha.hash(), body_beta.hash());

    let closed = closed_code(&[module], &origins);
    let id_alpha = ValueId {
        origin: "workspace:exports".to_owned(),
        module: "Exports".to_owned(),
        name: "alpha_entry".to_owned(),
    };
    let id_beta = ValueId {
        origin: "workspace:exports".to_owned(),
        module: "Exports".to_owned(),
        name: "beta_entry".to_owned(),
    };
    assert_ne!(closed[&id_alpha].group, closed[&id_beta].group);
}
