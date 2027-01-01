//! The Go of bindings to functions of the runtime that take and give Go's
//! own types.

use std::collections::BTreeMap;

use super::tests::app;
use super::{Bindings, Input, go};
use crate::build::builtin_modules;
use crate::build::go::bindings;
use crate::codegen::Known;
use crate::ir::tests::lower_text;
use crate::ir::{ItemKind, Module, lang_items};
use crate::opt;
use crate::syntax::when;
use crate::types::builtins;

#[test]
fn record_spreads_keep_overwritten_typed_option_calls_and_winning_types() {
    let go = app(r#"module App exposing (main)

import Option
import Int
import String
import Host
import Platform

note : String -> Int ->{Host.Console} Int
let note label value =
  Platform.stdout_line label
  value

main : Unit ->{Host.Console} Unit
let main () =
  let changed = {
    ...{
      value = Option.with_default (note "fallback" 5) (Some (Int.abs (note "some" (-7))))
      kept = String.length "ok"
    }
    value = Option.is_some (Some (String.length "win"))
    count = Int.abs (note "count" (-4))
  }
  Platform.stdout_line "\{changed.value}:\{changed.kept}:\{changed.count}"
  let parsed = { parsed = Int.parse "41"; value = 0 }
  let preserved = { ...parsed; value = true }
  let direct = Option.with_default (note "preserved-fallback" 9) preserved.parsed
  let piped = preserved.parsed |> Option.with_default (note "piped-fallback" 10)
  Platform.stdout_line "\{direct}:\{piped}:\{preserved.value}"
"#);
    assert!(go.contains("flickrt.WithDefaultOpt"), "{go}");
    assert!(go.contains("flickrt.IsSomeOpt"), "{go}");
    assert!(!go.contains("flickrt.RecordOverlay("), "{go}");
    assert!(!go.contains("flickrt.Field("), "{go}");
    let mut previous = 0;
    for label in [
        "fallback",
        "some",
        "count",
        "preserved-fallback",
        "piped-fallback",
    ] {
        let literal = format!("\"{label}\"");
        assert_eq!(go.matches(&literal).count(), 1, "{go}");
        let position = go.find(&literal).expect("operand effect remains");
        assert!(position > previous, "{go}");
        previous = position;
    }
}

#[test]
fn a_binding_of_numbers_takes_and_gives_them_in_their_go_type() {
    let go = app(
        "module App exposing (main)\n\nimport Float\nimport Int\nimport List\nimport Host\nimport Platform\n\n\
         root : Int -> Float\nlet root n = Float.floor (Float.sqrt (Int.to_float n))\n\n\
         odd : Int -> Bool\nlet odd n = Int.bit_and n 1 == 1\n\n\
         apply1 : (a -> b) -> a -> b\nlet apply1 f x = f x\n\n\
         main : Unit ->{Host.Console; AppError} Unit\n\
         let main () = Platform.stdout_line (show (root 9, odd 3, apply1 Float.abs (-1.5), List.map Float.abs [1.5]))\n",
    );
    // a number goes from one function of the runtime to the next as it is
    assert!(
        go.contains("return F_Float__floor(fb, F_Float__sqrt(fb, F_Int__to_float(fb, l_n)))"),
        "{go}"
    );
    assert!(
        go.contains("return (F_Int__bit_and(fb, l_n, int32(1)) == int32(1))"),
        "{go}"
    );
    // given to a typed slice map, `F_Float__abs` is passed directly without boxing;
    // given as an erased value, it is wrapped in one of values
    assert!(
        go.contains("flickrt.ListMapSlice(fb, []float64{float64(1.5e0)}, F_Float__abs)"),
        "{go}"
    );
    assert!(
        go.contains("return F_Float__abs(fb, flickrt.AsFloat("),
        "{go}"
    );
}

fn fn_block<'a>(src: &'a str, header_prefix: &str) -> &'a str {
    let start = src
        .find(header_prefix)
        .unwrap_or_else(|| panic!("missing `{header_prefix}` in:\n{src}"));
    let rest = &src[start..];
    let end = rest
        .find("\n}\n")
        .map_or(rest.len(), |idx| idx + "\n}\n".len());
    &rest[..end]
}

#[test]
fn scan_by_places_compiles_with_no_flickrt_value() {
    let scan_src = include_str!("../../../../tools/bench/scan.fl");
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let items = lang_items();
    let lang = Known::of(&items);

    for release in [false, true] {
        let mut ir = lower_text("App.Main", scan_src).expect("scan.fl lowers");
        if release {
            opt::optimize(
                &mut ir,
                &|name: &str| name == "main",
                &|_: &str, _: &str| None,
                &|_, _| None,
            );
        }
        let out = go(&Input {
            own: &[&ir],
            builtins: &builtins,
            entry: &ir.name,
            suites: &[],
            test: false,
            paths: &BTreeMap::new(),
            lines: &[],
            sources: &[],
            foreign: &BTreeMap::new(),
            bindings: bindings(),
            lang: &lang,
        });
        assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);

        let main_go = out
            .files
            .iter()
            .find_map(|(name, go)| name.ends_with("m_App_Main.go").then_some(go.as_str()))
            .expect("m_App_Main.go");
        let by_places = fn_block(main_go, "func F_App_Main__by_places(");
        assert!(
            !by_places.contains("flickrt.Value"),
            "release={release}: by_places still mentions flickrt.Value:\n{by_places}"
        );

        let string_go = out
            .files
            .iter()
            .find_map(|(name, go)| name.ends_with("m_String.go").then_some(go.as_str()))
            .expect("m_String.go");
        assert!(
            string_go.contains("func F_String__length(fb *flickrt.Fiber, a0 string) int32 {\n\treturn flickrt.Length(fb, a0)\n}"),
            "release={release}: String.length signature mismatch:\n{string_go}"
        );
        assert!(
            string_go.contains(
                "func F_String__char_code_at(fb *flickrt.Fiber, a0 int32, a1 string) flickrt.Opt[int32] {\n\treturn flickrt.CharCodeAt(fb, a0, a1)\n}"
            ),
            "release={release}: String.char_code_at signature mismatch:\n{string_go}"
        );
    }
}

#[test]
fn mismatched_typed_binding_entry_fails_go_image_build_naming_entry() {
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let items = lang_items();
    let lang = Known::of(&items);

    let ir = lower_text(
        "App",
        "module App exposing (main)\n\nimport String\nimport Host\nimport Platform\n\
         main : Unit ->{Host.Console} Unit\n\
         let main () = Platform.stdout_line (String.trim \" hi \")\n",
    )
    .expect("lowers");
    let bad_std = Bindings::parse(["[flick:String]\ntrim Trim(int32) string\n"]);
    let out = go(&Input {
        own: &[&ir],
        builtins: &builtins,
        entry: &ir.name,
        suites: &[],
        test: false,
        paths: &BTreeMap::new(),
        lines: &[],
        sources: &[],
        foreign: &BTreeMap::new(),
        bindings: &bad_std,
        lang: &lang,
    });
    assert!(
        out.diagnostics.iter().any(|d| {
            d.message.contains("[flick:String] trim") && d.message.contains("String.trim")
        }),
        "expected diagnostic naming `[flick:String] trim`, got: {:?}",
        out.diagnostics
    );

    let own_ir = lower_text(
        "App",
        "module App exposing (main)\n\nimport Host\nimport Platform\n\
         f : Int -> Int\n\
         foreign pure f from \"custom:mod\" \"f\"\n\
         main : Unit ->{Host.Console} Unit\n\
         let main () = Platform.stdout_line (show (f 1))\n",
    )
    .expect("lowers");
    let bad_own = Bindings::parse([
        "[flick:rt]\nstdoutLine StdoutLine(string) flickrt.Unit\nshow Show\n\
         [custom:mod]\nf CustomF(string) int32\n",
    ]);
    let own_out = go(&Input {
        own: &[&own_ir],
        builtins: &builtins,
        entry: &own_ir.name,
        suites: &[],
        test: false,
        paths: &BTreeMap::new(),
        lines: &[],
        sources: &[],
        foreign: &BTreeMap::new(),
        bindings: &bad_own,
        lang: &lang,
    });
    assert!(
        own_out.diagnostics.iter().any(|d| {
            d.message.contains("[custom:mod] f") && d.message.contains("App.f") && d.span.is_some()
        }),
        "expected spanned diagnostic naming `[custom:mod] f`, got: {:?}",
        own_out.diagnostics
    );
}

#[test]
fn bindings_admitting_go_types_without_typed_signatures_only_shrink() {
    let available_on_go = |name: &str| {
        builtins()
            .iter()
            .find(|iface| iface.module == name)
            .and_then(|iface| iface.when.as_deref())
            .is_none_or(|cond| {
                when::parse(cond)
                    .expect("valid builtin @when condition")
                    .eval(&|tag| matches!(tag, "go" | "native"))
            })
    };
    let go_builtins: Vec<&Module> = builtin_modules()
        .iter()
        .filter(|m| available_on_go(&m.name))
        .collect();
    let actual = bindings().untyped_admitting_go_types(&Known::of(&lang_items()), &go_builtins);
    let expected: Vec<String> = include_str!("untyped_bindings.txt")
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(str::to_owned)
        .collect();

    let added: Vec<&str> = actual
        .iter()
        .filter(|entry| !expected.contains(entry))
        .map(String::as_str)
        .collect();
    let removed: Vec<&str> = expected
        .iter()
        .filter(|entry| !actual.contains(entry))
        .map(String::as_str)
        .collect();
    assert!(
        added.is_empty() && removed.is_empty(),
        "untyped Go-admissible bindings changed (count={}):\n  unexpectedly untyped ({}): {}\n  newly typed (remove from untyped_bindings.txt, {}): {}",
        actual.len(),
        added.len(),
        added.join("\n    "),
        removed.len(),
        removed.join(", "),
    );

    for &(module_name, fn_name) in &[
        ("List.Core", "length"),
        ("List.Core", "any"),
        ("List.Core", "all"),
        ("List.Core", "find_index"),
        ("List.Search", "find_last_index"),
        ("List.Search", "count_by"),
        ("List.Search", "contains_with"),
        ("List.Search", "join"),
        ("Bytes", "length"),
        ("Bytes", "at"),
        ("Bytes", "decode_utf8"),
        ("HashMap", "size"),
        ("HashMap", "is_empty"),
        ("HashSet", "size"),
        ("HashSet", "is_empty"),
        ("BigInt", "from_number"),
        ("BigInt", "to_number"),
        ("BigInt", "to_string"),
        ("BigInt", "parse"),
        ("BigInt", "abs"),
        ("BigInt", "sum"),
        ("BigInt", "sqrt"),
        ("BigInt", "to_safe_number"),
        ("Numeric", "bigint_of"),
        ("Numeric", "float_of_bigint"),
    ] {
        let module = go_builtins
            .iter()
            .find(|m| m.name == module_name)
            .expect(module_name);
        let foreign = module
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Foreign(f) if f.source_name.as_deref().unwrap_or(&f.name) == fn_name => {
                    Some(f)
                }
                _ => None,
            })
            .expect(fn_name);
        assert!(
            bindings().has_typed_sig(module_name, foreign),
            "expected `{module_name}.{fn_name}` to have a typed Go signature"
        );
    }
}
