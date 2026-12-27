//! An inferred implementation has the same private symbol, calling convention
//! and type as its explicitly signed equivalent.

use super::collect_ir_facts;
use crate::diagnostics::codes;
use crate::ir::tests::{check_text, lower_text};
use flick_ir::{Binding, ForeignMode, ItemKind};

#[test]
fn fixed_service_bounds_require_a_supplied_pure_callback() {
    let source = r#"module App exposing (..)

service Emit =
  emit : Int -> Int

register : Int -> (Int ->{Emit} Int) -> Int
foreign pure register from "./host.js" "general"
  arity 2
  retention call
  @specialize pure "fast"

let direct = register 0 (fun x -> x + 1)
let effect = register 0 (fun x -> Emit.emit x)
let partial =
  let later = register 0
  later (fun x -> Emit.emit x)

alias : Int -> (Int ->{Emit} Int) -> Int
let alias = register

named : (Int ->{Emit} Int) -> Int
let named f = register 0 f
"#;
    let (module, _) = check_text("App", source).expect("fixed callback service bound");
    for name in ["effect", "partial", "alias", "named"] {
        let (refs, _, _) = collect_ir_facts(&module, name);
        assert!(refs.iter().any(|r| r == "App.register"), "{name}: {refs:?}");
    }
    let (refs, lifts, at_once) = collect_ir_facts(&module, "direct");
    assert!(refs.iter().any(|r| r == "App.register_pure"), "{refs:?}");
    assert_eq!((lifts, at_once), (0, 0));
}

#[test]
fn local_mutation_is_not_a_pure_callback_even_after_row_substitution() {
    let source = r"module App exposing (..)

type error Full = Full Int

register : (Int ->{mut s; Full} Int) -> Int
let register _ = 0

@specialize pure
let register _ = 0

probe : (Int ->{mut s; Full} Int) -> Int
let probe f = register f
";
    for bound in ["mut s; Full", "r; e"] {
        let text = source.replacen("mut s; Full", bound, 1);
        let (module, _) = check_text("App", &text).expect("a local callback");
        let (refs, lifts, at_once) = collect_ir_facts(&module, "probe");
        assert!(
            refs.iter().any(|r| r == "App.register"),
            "{bound}: {refs:?}"
        );
        assert_eq!((lifts, at_once), (0, 0));
    }
}

#[test]
fn a_top_level_codec_selects_its_decoder_before_export() {
    let source = r#"module App exposing (positive, decode)

import Codec
import Json

let positive = Codec.check (> 0) "pos" Float.json_finite

decode : Unknown -> Result SchemaError Float
let decode json = Codec.decode_result positive json
"#;
    let module = lower_text("App", source).expect("a pure codec at module scope");
    let (refs, _, _) = collect_ir_facts(&module, "positive");
    assert!(
        refs.iter().any(|name| name == "Codec.check_pure"),
        "{refs:?}"
    );
}

#[test]
fn a_runtime_callback_does_not_pin_unconstrained_result_rows() {
    let source = r#"module App exposing (..)

service Log =
  write : String -> Unit

type Command (r : ServiceRow) (e : ErrorRow)

register : (Unit ->{r; e} Unit) -> Command r e
foreign pure register from "./host.js" "register"
  retention call

handled : (Unit ->{r; e} Unit) -> Command r e
let handled f = register f

let command = handled (fun _ -> Log.write "hello")
"#;
    let (module, _) = check_text("App", source).expect("an effectful command");
    let (refs, _, _) = collect_ir_facts(&module, "command");
    assert!(refs.iter().any(|name| name == "App.handled"), "{refs:?}");
}

#[test]
fn foreign_symbol_inherits_metadata_but_rechecks_the_callback() {
    let source = r#"module App exposing (..)

apply : (a ->{r; e} b) -> a ->{r; e} b
foreign effect apply from "./host.js" "run"
  arity 2
  retention call
  passes r
  @specialize pure "fast"
  @specialize sync "eager"

use_it : Int -> Int
let use_it x = apply (+ 1) x
"#;
    let (module, interface) = check_text("App", source).expect("short foreign specialization");
    let lookup = |name: &str| {
        module
            .items
            .iter()
            .find_map(|i| match &i.kind {
                ItemKind::Foreign(f) if f.name == name => Some(f),
                _ => None,
            })
            .expect("foreign symbol")
    };
    let direct = lookup("apply_pure");
    let sync = lookup("apply_sync");
    let general = lookup("apply");
    assert_eq!(general.mode, ForeignMode::Effect);
    assert_eq!(sync.mode, ForeignMode::Effect);
    assert_eq!(sync.stages, [false, true]);
    assert!(matches!(&sync.binding, Binding::Module { name, .. } if name == "eager"));
    assert_eq!(direct.mode, ForeignMode::Pure);
    assert_eq!(direct.arity, 2);
    assert_eq!(direct.adapter.retention, general.adapter.retention);
    assert!(matches!(&direct.binding, Binding::Module { from, name }
        if from == "./host.js" && name == "fast"));
    assert!(matches!(&general.binding, Binding::Module { name, .. } if name == "run"));
    assert!(!interface.exports_value("apply_pure"));
    assert!(interface.exports_runtime_value("apply_pure"));
    let (refs, lifts, at_once) = collect_ir_facts(&module, "use_it");
    assert!(refs.iter().any(|name| name == "App.apply_pure"));
    assert_eq!((lifts, at_once), (0, 0));
}

#[test]
fn grouped_host_preserves_the_operations_own_effect() {
    let source = r#"module App exposing (..)

foreign effect from "./host.js"
  retention call
{
  update : (a ->{r; e} a) -> a ->{Async | r; e} a "slow"
    arity 2
    @specialize pure "fast"
}
"#;
    let (module, interface) = check_text("App", source).expect("grouped specialization");
    let direct = module
        .items
        .iter()
        .find_map(|i| match &i.kind {
            ItemKind::Foreign(f) if f.name == "update_pure" => Some(f),
            _ => None,
        })
        .expect("grouped direct binding");
    assert_eq!(direct.mode, ForeignMode::Effect);
    assert_eq!(direct.stages, [false, true]);
    assert_eq!(direct.arity, 2);
    assert!(matches!(&direct.binding, Binding::Module { from, name }
        if from == "./host.js" && name == "fast"));
    assert!(interface.exports_value("update"));
    assert!(!interface.exports_value("update_pure"));
}

#[test]
fn unsigned_variant_before_its_owner_uses_the_projected_scheme() {
    let source = r"module App exposing (..)

@specialize pure
let apply f x = x |> f

apply : (a ->{r; e} b) -> a ->{r; e} b
let apply f x = f x
";
    let (_, iface) = check_text("App", source).expect("inferred variant");
    let signed = source.replace(
        "let apply f x = x",
        "apply : (a -> b) -> a -> b\nlet apply f x = x",
    );
    let (_, expected) = check_text("App", &signed).expect("signed variant");
    assert_eq!(iface.pure_impls, expected.pure_impls);
    let wrong = source.replace("x |> f", "x");
    assert!(lower_text("App", &wrong).is_err());
}

#[test]
fn the_review_of_one_host_symbol_does_not_cover_another() {
    let source = r#"module App exposing (..)

apply : (a ->{r; e} b) -> a ->{r; e} b
foreign effect apply from "./host.js" "run"
  reviewed "host@1.0.0"
  @specialize pure "fast"
"#;
    let errors = lower_text("App", source).expect_err("separate reviews required");
    assert!(errors.iter().any(|d| d.code == codes::S014), "{errors:?}");
}

#[test]
fn explicit_and_inline_variants_cannot_claim_the_same_mode() {
    let source = r#"module App exposing (..)

apply : (a ->{r; e} b) -> a ->{r; e} b
foreign effect apply from "./host.js" "run"
  @specialize pure "fast"

@specialize pure
let apply f x = f x
"#;
    let errors = lower_text("App", source).expect_err("duplicate mode");
    assert!(errors.iter().any(|d| d.code == codes::S014), "{errors:?}");
}

#[test]
fn native_pure_only_replaces_the_direct_definition() {
    let source = r#"module App exposing (..)

apply : (a ->{r; e} b) -> a ->{r; e} b
let apply f x = f x
  @native pure "./host.js" "direct" when js
    arity 2
    retention call
"#;
    let (module, _) = check_text("App", source).expect("direct native override");
    assert!(module.items.iter().any(|i| matches!(&i.kind,
        ItemKind::Value { name, .. } if name == "apply")));
    assert!(module.items.iter().any(|i| matches!(&i.kind,
        ItemKind::Foreign(f) if f.name == "apply_pure" && f.mode == ForeignMode::Pure)));
    let invalid = source.replace("(a ->{r; e} b) -> a ->{r; e} b", "(a -> b) -> a -> b");
    let errors = lower_text("App", &invalid).expect_err("no callback to specialize");
    assert!(errors.iter().any(|d| d.code == codes::S014), "{errors:?}");
}
