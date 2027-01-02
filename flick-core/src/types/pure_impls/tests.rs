//! Unit tests for `@pure_impl` zero-overhead pure dispatch (`#2283`).

mod inferred;

use crate::ir::tests::{check_text, lower_text};
use flick_ir::{Expr, ExprKind, ItemKind, Lift, StorageOp};

fn collect_ir_facts(module: &flick_ir::Module, item_name: &str) -> (Vec<String>, usize, usize) {
    fn visit(expr: &Expr, globals: &mut Vec<String>, lifts: &mut usize, at_onces: &mut usize) {
        match &expr.kind {
            ExprKind::Global { module, name, .. } => globals.push(format!("{module}.{name}")),
            ExprKind::Lift(_, Lift::Stage { .. }) => *lifts += 1,
            ExprKind::Storage(storage) if matches!(storage.op, StorageOp::AtOnce) => {
                *at_onces += 1;
            }
            _ => {}
        }
        expr.each_child(&mut |child| visit(child, globals, lifts, at_onces));
    }

    let mut globals = Vec::new();
    let mut lifts = 0;
    let mut at_onces = 0;
    for item in &module.items {
        if let ItemKind::Value { name, body, .. } = &item.kind
            && name == item_name
        {
            visit(body, &mut globals, &mut lifts, &mut at_onces);
        }
    }
    (globals, lifts, at_onces)
}

#[test]
fn pure_list_map_dispatches_to_map_pure_with_zero_overhead() {
    let module = lower_text(
        "App",
        "module App exposing (bump, eff_bump)\n\n\
         import List\n\n\
         service Emit =\n  emit : Int -> Int\n\n\
         bump : List Int -> List Int\n\
         let bump xs = List.map (+ 1) xs\n\n\
         eff_bump : List Int ->{Emit} List Int\n\
         let eff_bump xs = List.map (fun x -> Emit.emit x) xs\n",
    )
    .expect("lowers");

    let (pure_globals, pure_lifts, pure_at_onces) = collect_ir_facts(&module, "bump");
    assert!(
        pure_globals.iter().any(|g| g == "List.map_pure"),
        "expected List.map_pure dispatch, got {pure_globals:?}"
    );
    assert!(
        !pure_globals.iter().any(|g| g == "List.map"),
        "pure call should not keep List.map, got {pure_globals:?}"
    );
    assert_eq!(pure_lifts, 0, "pure call should emit zero Lift::Stage");
    assert_eq!(
        pure_at_onces, 0,
        "pure call should emit zero StorageOp::AtOnce"
    );

    let (eff_globals, _, _) = collect_ir_facts(&module, "eff_bump");
    assert!(
        eff_globals.iter().any(|g| g == "List.map"),
        "effectful call should keep List.map, got {eff_globals:?}"
    );
    assert!(
        !eff_globals.iter().any(|g| g == "List.map_pure"),
        "effectful call must not dispatch to List.map_pure, got {eff_globals:?}"
    );
}

#[test]
fn linear_list_map_stays_on_effectful_implementation() {
    let module = lower_text(
        "App",
        "module App exposing (consume_all)\n\n\
         import List\n\n\
         linear type Ticket = Ticket Int\n\n\
         consume : Ticket -> Int\n\
         let consume (Ticket n) = n\n\n\
         consume_all : List Ticket -> List Int\n\
         let consume_all ts = List.map consume ts\n",
    )
    .expect("lowers");

    let (globals, _, _) = collect_ir_facts(&module, "consume_all");
    assert!(
        globals.iter().any(|g| g == "List.map"),
        "linear element map must stay on List.map, got {globals:?}"
    );
    assert!(
        !globals.iter().any(|g| g == "List.map_pure"),
        "linear element map must not dispatch to Dup-requiring List.map_pure, got {globals:?}"
    );
}

#[test]
fn pure_codec_transform_dispatches_to_transform_pure() {
    let module = lower_text(
        "App",
        "module App exposing (len_codec)\n\n\
         import Codec\n\
         import Json\n\
         import String\n\n\
         len_codec : PureCodec Json Int\n\
         let len_codec = Codec.transform String.length (show _) String.json\n",
    )
    .expect("lowers");

    let (globals, lifts, at_onces) = collect_ir_facts(&module, "len_codec");
    assert!(
        globals.iter().any(|g| g == "Codec.transform_pure"),
        "expected Codec.transform_pure dispatch, got {globals:?}"
    );
    assert_eq!(
        lifts, 0,
        "pure Codec.transform should emit zero Lift::Stage"
    );
    assert_eq!(
        at_onces, 0,
        "pure Codec.transform should emit zero StorageOp::AtOnce"
    );
}

#[test]
fn piped_codec_transform_and_check_dispatch_to_pure_helpers() {
    let module = lower_text(
        "App",
        r#"module App exposing (pure_codec, direct_check, trie_schema)

import Codec
import Json
import OrderedMap
import Schema
import String
import Trie

pure_codec : PureCodec Json Int
let pure_codec =
  String.json
  |> Codec.transform String.length (show _)
  |> Codec.check (> 0) "non-empty"

direct_check : PureCodec Json Int
let direct_check = Codec.check (fun x -> x > 0) "pos" (Codec.json Schema.int)

trie_schema : Schema (Trie.Trie Int)
let trie_schema = Schema.schema_of
"#,
    )
    .expect("lowers");

    let (direct_globals, _, _) = collect_ir_facts(&module, "direct_check");
    assert!(
        direct_globals.iter().any(|g| g == "Codec.check_pure"),
        "expected Codec.check_pure in direct call, got {direct_globals:?}"
    );
    let (globals, lifts, at_onces) = collect_ir_facts(&module, "pure_codec");
    assert!(
        globals.iter().any(|g| g == "Codec.transform_pure"),
        "expected Codec.transform_pure dispatch, got {globals:?}"
    );
    assert!(
        globals.iter().any(|g| g == "Codec.check_pure"),
        "expected Codec.check_pure dispatch, got {globals:?}"
    );
    assert_eq!(lifts, 0);
    assert_eq!(at_onces, 0);
}

#[test]
fn instance_codec_transform_dispatches_to_transform_pure() {
    let module = lower_text(
        "App",
        r"module App exposing (Wrap(..))

import Codec
import Schema

type Wrap a = Wrap a

unwrap : Wrap a -> a
let unwrap (Wrap x) = x

instance Schema.Serializable a => Schema.Serializable (Wrap a) =
  let schema_of =
    Codec.to_schema
      (Codec.transform
        (fun x -> Wrap x)
        unwrap
        (Codec.json (Schema.schema_of : Schema a)))
",
    )
    .expect("lowers");

    let mut globals = Vec::new();
    for item in &module.items {
        item.each_body(&mut |body| {
            fn visit(expr: &Expr, globals: &mut Vec<String>) {
                if let ExprKind::Global { module, name, .. } = &expr.kind {
                    globals.push(format!("{module}.{name}"));
                }
                expr.each_child(&mut |c| visit(c, globals));
            }
            visit(body, &mut globals);
        });
    }
    assert!(
        globals.iter().any(|g| g == "Codec.transform_pure"),
        "expected Codec.transform_pure in instance, got {globals:?}"
    );
}

#[test]
fn pure_list_map_inside_mut_block_dispatches_to_map_pure() {
    let module = lower_text(
        "App",
        r"module App exposing (offsets)

import List

type alias Counter = { mut value : Int }

counter : Int ->{mut s} Local s Counter
let counter value = { value }

increment : Local s Counter ->{mut s} Unit
let increment c = c.value = c.value + 1

offsets : List Int -> List Int
let offsets xs = mut {
  let base = counter 100
  increment base
  List.map
    (fun x -> mut {
      let c = counter x
      increment c
      c.value
    })
    xs
    ++ [base.value]
}
",
    )
    .expect("lowers");

    let (globals, lifts, at_onces) = collect_ir_facts(&module, "offsets");
    assert!(
        globals.iter().any(|g| g == "List.map_pure"),
        "expected List.map_pure inside mut block, got {globals:?}"
    );
    assert_eq!(lifts, 0, "expected 0 Stage lifts");
    assert_eq!(at_onces, 0, "expected 0 StorageOp::AtOnce");
}

#[test]
fn pure_result_bind_over_a_qualified_capture_dispatches_to_bind_pure() {
    // the callback captures `f` of qualifier `c`: its row names `c` beside
    // storage only its owner may use, which `^c` of `bind_pure` admits
    let module = lower_text(
        "App",
        "module App exposing (step)\n\n\
         import Result\n\n\
         step : (Int -> Result String Int)^c -> Result String Int -> Result String Int\n\
         let step f r = Result.bind (fun x -> f x) r\n",
    )
    .expect("lowers");

    let (globals, _, _) = collect_ir_facts(&module, "step");
    assert!(
        globals.iter().any(|g| g == "Result.bind_pure"),
        "expected Result.bind_pure dispatch, got {globals:?}"
    );
}

#[test]
fn unannotated_local_codecs_dispatch_to_pure_helpers() {
    let module = lower_text(
        "App",
        "module App exposing (decoded, looked_up)\n\n\
         import Codec\n\
         import Json\n\
         import String\n\n\
         service Names =\n  known : String -> Bool\n\n\
         decoded : Unknown -> Result SchemaError Int\n\
         let decoded json =\n\
         \x20 let len = Codec.transform String.length (show _) String.json\n\
         \x20 let positive = Codec.check (> 0) \"pos\" len\n\
         \x20 Codec.decode_result positive json\n\n\
         looked_up : Unknown ->{Names; SchemaError} String\n\
         let looked_up json =\n\
         \x20 let known = Codec.check Names.known \"unknown\" String.json\n\
         \x20 Codec.decode known json\n",
    )
    .expect("lowers");

    let (globals, _, _) = collect_ir_facts(&module, "decoded");
    for pure in ["Codec.transform_pure", "Codec.check_pure"] {
        assert!(
            globals.iter().any(|g| g == pure),
            "expected {pure}, got {globals:?}"
        );
    }
    for runtime in ["Codec.transform", "Codec.check"] {
        assert!(
            !globals.iter().any(|g| g == runtime),
            "kept {runtime}: {globals:?}"
        );
    }
    let (globals, _, _) = collect_ir_facts(&module, "looked_up");
    assert!(globals.iter().any(|g| g == "Codec.check"), "{globals:?}");
    assert!(
        !globals.iter().any(|g| g == "Codec.check_pure"),
        "{globals:?}"
    );
}

#[test]
fn one_flick_body_specializes_before_lowering() {
    let source = r"module App exposing (..)

service Log =
  emit : Int -> Int

apply : (a ->{r; e} b) -> a ->{r; e} b
let apply f x = f x

bump : Int -> Int
let bump x = apply (+ 1) x

logged : Int ->{Log} Int
let logged x = apply Log.emit x
";
    let (module, interface) = check_text("App", source).expect("checks");
    let (pure, lifts, at_once) = collect_ir_facts(&module, "bump");
    assert_eq!((lifts, at_once), (0, 0));
    assert!(pure.iter().any(|g| g == "App.apply_pure"), "{pure:?}");
    let (runtime, _, _) = collect_ir_facts(&module, "logged");
    assert!(runtime.iter().any(|g| g == "App.apply"), "{runtime:?}");
    assert!(
        interface
            .exports
            .iter()
            .all(|e| e.entity.name != "apply_pure")
    );
    assert!(module.items.iter().any(|item| matches!(&item.kind,
        ItemKind::Value { name, .. } if name == "apply_pure")));
}

#[test]
fn same_name_specialization_keeps_one_public_signature() {
    let source = r"module App exposing (..)

apply : (a ->{r; e} b) -> a ->{r; e} b
let apply f x = f x

@specialize pure
apply : (a -> b) -> a -> b
let apply f x = f x

bump : Int -> Int
let bump x = apply (+ 1) x
";
    let (module, interface) = check_text("App", source).expect("checks");
    assert_eq!(
        interface
            .exports
            .iter()
            .filter(|e| e.entity.name.starts_with("apply"))
            .count(),
        1
    );
    assert!(!interface.exports_value("apply_pure"));
    assert!(interface.exports_runtime_value("apply_pure"));
    assert_eq!(
        interface
            .runtime_values()
            .iter()
            .filter(|n| *n == "apply_pure")
            .count(),
        1
    );
    let (globals, lifts, at_once) = collect_ir_facts(&module, "bump");
    assert_eq!((lifts, at_once), (0, 0));
    assert!(globals.iter().any(|g| g == "App.apply_pure"), "{globals:?}");
    assert_eq!(
        module
            .items
            .iter()
            .filter(|item| matches!(&item.kind,
        ItemKind::Value { name, .. } if name == "apply_pure"))
            .count(),
        1
    );
}

#[test]
fn specialization_keeps_independent_lifts_at_shared_source_ranges() {
    fn reads_owner(expr: &Expr) -> bool {
        let mut found = matches!(expr.kind, ExprKind::ReadOwnerEvidence);
        expr.each_child(&mut |child| found |= reads_owner(child));
        found
    }

    let source = r"module App exposing (..)

service Emit =
  emit : Int -> Int

keep : (Int ->{Emit} Int) -> Int
let keep _ = 1

plus : Int -> Int
let plus x = x + 1

wrap : (Int ->{r; e} Int) -> Int ->{r; e} Int
let wrap f x = f (x + keep plus)

@optimize(none)
generic : (Int ->{r; e} Int) -> Int ->{r; e} Int
let generic f x = f x
";
    let (module, interface) = check_text("App", source).expect("checks");
    for name in ["wrap", "wrap_pure"] {
        // An operator section can be inferred at the requested stage.
        // The signed reference to plus necessarily crosses stages.
        let (globals, lifts, _) = collect_ir_facts(&module, name);
        assert!(
            globals.iter().any(|g| g == "App.plus"),
            "{name}: {globals:?}"
        );
        assert_eq!(lifts, 1, "{name} must lift the argument of keep");
        let body = module
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Value { name: n, body, .. } if n == name => Some(body),
                _ => None,
            })
            .expect("lowered definition");
        assert_eq!(
            reads_owner(body),
            name == "wrap",
            "owner evidence in {name}"
        );
    }
    assert!(
        interface
            .pure_impls
            .iter()
            .all(|(name, _)| name != "generic")
    );
}
