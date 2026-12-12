//! Regression tests for issue #1783: typed `[]string` from `String.chars`,
//! native Go string ordering against pure-ASCII literals, and zero-allocation
//! `String.chars` loop fusion for `List.{all,any,count_by,fold_left}` and `for`.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::{self, Command};
use std::sync::atomic::{AtomicUsize, Ordering};

use super::specialize_tests::{build_go_program, run_emitted_go};
use super::{Bindings, Input, go};
use crate::build::{Artifact, builtin_modules};
use crate::codegen::Known;
use crate::ir::tests::lower_text;
use crate::ir::{Module, lang_items};

fn find_go<'a>(artifacts: &'a [Artifact], suffix: &str) -> &'a str {
    artifacts
        .iter()
        .find_map(|a| a.path.ends_with(suffix).then_some(a.contents.as_str()))
        .unwrap_or_else(|| {
            let paths: Vec<_> = artifacts.iter().map(|a| a.path.as_str()).collect();
            panic!("missing `{suffix}` in {paths:?}")
        })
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

struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_go_test_in_emitted(artifacts: &[Artifact], test_go_name: &str, test_go_src: &str) -> String {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("flick-go-str1783-{}-{id}", process::id()));
    let _guard = TempDirGuard(dir.clone());
    for art in artifacts {
        let full = dir.join(&art.path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("mkdir");
        }
        fs::write(&full, &art.contents).expect("write artifact");
    }
    let mod_dir = dir.join("go/main");
    fs::write(mod_dir.join(test_go_name), test_go_src).expect("write _test.go");
    let out = Command::new("go")
        .args(["test", "-v", "."])
        .current_dir(&mod_dir)
        .env("GOTOOLCHAIN", "local")
        .env("CGO_ENABLED", "0")
        .output()
        .expect("spawn `go test`");
    assert!(
        out.status.success(),
        "`go test` failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout).expect("utf-8 stdout")
}

#[test]
fn scan_benchmark_emits_no_chars_unboxing_or_compare_strings() {
    let scan_src = include_str!("../../../../tools/bench/scan.fl");
    for release in [false, true] {
        let (artifacts, diags) = build_go_program(scan_src, release);
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        let main_go = find_go(&artifacts, "m_App_Main.go");
        assert!(
            !main_go.contains("flickrt.AsListString(flickrt.Chars(")
                && !main_go.contains("flickrt.AsListString(F_String__chars("),
            "release={release}: scan.fl still unboxes String.chars:\n{main_go}"
        );
        assert!(
            !main_go.contains("flickrt.CompareStrings("),
            "release={release}: ASCII comparisons in scan.fl still call CompareStrings:\n{main_go}"
        );
        assert!(
            main_go.contains(">= \"0\"") && main_go.contains("<= \"9\""),
            "release={release}: expected native Go >= \"0\" and <= \"9\" in scan.fl:\n{main_go}"
        );
        if release {
            assert!(
                !main_go.contains("F_String__chars(") && !main_go.contains("flickrt.Chars("),
                "release scan.fl should fuse List.all over String.chars:\n{main_go}"
            );
            assert!(
                main_go.contains("flickrt.DecodeCharLen("),
                "release scan.fl should emit DecodeCharLen fallback in fused char loop:\n{main_go}"
            );
            for art in &artifacts {
                if let Some(file) = art.path.split("/flickrt/").nth(1) {
                    assert!(
                        !file.starts_with("bigint")
                            && file != "decimal.go"
                            && file != "regexp.go"
                            && !file.starts_with("datetime")
                            && !file.starts_with("graph")
                            && file != "schema.go",
                        "scan.fl release build unexpectedly reached flickrt/{file}"
                    );
                }
            }
        } else {
            let string_go = find_go(&artifacts, "m_String.go");
            assert!(
                string_go.contains(
                    "func F_String__chars(fb *flickrt.Fiber, a0 string) []string {\n\treturn flickrt.Chars(a0)\n}"
                ),
                "debug m_String.go should return []string from F_String__chars:\n{string_go}"
            );
        }
    }
}

#[test]
fn ascii_literal_comparisons_emit_native_order_and_non_ascii_keeps_compare_strings() {
    let src = r#"module App.Main exposing (main, is_digit, is_digit_lhs, cmp_non_ascii, cmp_dynamic)

import Host
import List
import Platform
import String

is_digit : Int -> String -> Bool
let rec is_digit n ch = if n <= 1 then ch >= "0" && ch <= "9" else is_digit (n - 1) ch

is_digit_lhs : Int -> String -> Bool
let rec is_digit_lhs n ch = if n <= 1 then "0" <= ch && "9" >= ch else is_digit_lhs (n - 1) ch

cmp_non_ascii : Int -> String -> Bool
let rec cmp_non_ascii n s = if n <= 1 then s > "\u{E000}" else cmp_non_ascii (n - 1) s

cmp_dynamic : Int -> String -> String -> Bool
let rec cmp_dynamic n a b = if n <= 1 then a > b else cmp_dynamic (n - 1) a b

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let k = List.length (Platform.args ()) + 1
  let hi = String.slice 1 2 "a😀b"
  let e000 = "\u{E000}"
  let u10000 = "\u{10000}"
  let res = [
    is_digit k "5",
    is_digit k "a",
    is_digit k "",
    is_digit k e000,
    is_digit k u10000,
    is_digit k hi,
    is_digit_lhs k "0",
    is_digit_lhs k "9",
    is_digit_lhs k "/",
    is_digit_lhs k ":",
    is_digit_lhs k u10000,
    cmp_non_ascii k u10000,
    cmp_non_ascii k "\u{FF61}",
    cmp_dynamic k e000 u10000,
    cmp_dynamic k u10000 e000,
    e000 > u10000,
    hi > "9",
    "" < "0",
  ]
  Platform.stdout_line (show res)
"#;
    let expected = "[true, false, false, false, false, false, true, true, false, false, false, false, true, true, false, true, true, true]";
    for release in [false, true] {
        let (artifacts, diags) = build_go_program(src, release);
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        let main_go = find_go(&artifacts, "m_App_Main.go");

        for fn_hdr in [
            "func F_App_Main__is_digit(",
            "func F_App_Main__is_digit_lhs(",
        ] {
            let blk = fn_block(main_go, fn_hdr);
            assert!(
                !blk.contains("flickrt.CompareStrings("),
                "release={release}: {fn_hdr} should not call CompareStrings:\n{blk}"
            );
        }
        for fn_hdr in [
            "func F_App_Main__cmp_non_ascii(",
            "func F_App_Main__cmp_dynamic(",
        ] {
            let blk = fn_block(main_go, fn_hdr);
            assert!(
                blk.contains("flickrt.CompareStrings("),
                "release={release}: {fn_hdr} MUST keep calling CompareStrings:\n{blk}"
            );
        }
        assert_eq!(
            run_emitted_go(&artifacts).trim(),
            expected,
            "release={release}"
        );
    }
}

const FUSED_CHARS_SRC: &str = r#"module App.Main exposing (main, check_all, check_any, count_digits, fold_codes, count_wild, piped_fold, for_collect, for_imp, first_class)

import Host
import List
import Option
import Platform
import String

check_all : Int -> String -> Bool
let rec check_all n s =
  if n <= 1 then List.all (_1 >= "0" && _1 <= "9") (String.chars s) else check_all (n - 1) s

check_any : Int -> String -> Bool
let rec check_any n s =
  if n <= 1 then s |> String.chars |> List.any (== "😀") else check_any (n - 1) s

count_digits : Int -> String -> Int
let rec count_digits n s =
  if n <= 1 then List.count_by (_1 >= "0" && _1 <= "9") (String.chars s) else count_digits (n - 1) s

count_wild : Int -> String -> Int
let rec count_wild n s =
  if n <= 1 then String.chars s |> List.count_by (fun _ -> true) else count_wild (n - 1) s

fold_codes : Int -> String -> Int
let rec fold_codes n s =
  if n <= 1 then
    List.fold_left (fun acc c -> acc * 31 + Option.with_default 0 (String.char_code_at 0 c)) 0 (String.chars s)
  else
    fold_codes (n - 1) s

piped_fold : Int -> String -> Int
let rec piped_fold n s =
  if n <= 1 then
    s |> String.chars |> List.fold_left (fun acc c -> acc + String.length c) 0
  else
    piped_fold (n - 1) s

for_collect : Int -> String -> List String
let rec for_collect n s =
  if n <= 1 then [for c <- String.chars s yield c] else for_collect (n - 1) s

for_imp : Int -> String -> Int
let rec for_imp n s =
  if n <= 1 then
    let mut total = 0
    let mut hits = 0
    for c <- String.chars s do
      total = total + 1
      if c >= "0" && c <= "9" then hits = hits + 1 else ()
    total * 100 + hits
  else
    for_imp (n - 1) s

apply1 : (a -> b) -> a -> b
let apply1 f x = f x

first_class : List String -> (List (List String), List String)
let first_class xs = (List.map String.chars xs, apply1 String.chars "a😀")

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let k = List.length (Platform.args ()) + 1
  let hi = String.slice 1 2 "a😀b"
  let lo = String.slice 2 3 "a😀b"
  let lone_pair = "9" ++ hi ++ "0" ++ lo
  let samples = ["", "0123456789", "012a9", "aé\u{E000}😀b", lone_pair]
  let rows = List.map
    (fun s -> (
      check_all k s,
      check_any k s,
      count_digits k s,
      count_wild k s,
      fold_codes k s,
      piped_fold k s,
      for_collect k s == String.chars s,
      for_imp k s
    ))
    samples
  Platform.stdout_line (show (rows, first_class ["ab", hi]))
"#;

const FUSED_CHARS_ALLOC_TEST: &str = r#"package main

import (
	"testing"
	"flick.app/flickrt"
)

var sinkBool bool
var sinkInt int32

func TestFusedStringCharsZeroAllocs(t *testing.T) {
	var fb flickrt.Fiber
	ascii := "01234567890123456789"
	unicode := "aé\uE000😀b0123456789"
	for _, s := range []string{ascii, unicode} {
		if n := testing.AllocsPerRun(100, func() { sinkBool = F_App_Main__check_all(&fb, 1, s) }); n != 0 {
			t.Fatalf("check_all(%q) allocated %v, want 0", s, n)
		}
		if n := testing.AllocsPerRun(100, func() { sinkBool = F_App_Main__check_any(&fb, 1, s) }); n != 0 {
			t.Fatalf("check_any(%q) allocated %v, want 0", s, n)
		}
		if n := testing.AllocsPerRun(100, func() { sinkInt = F_App_Main__count_digits(&fb, 1, s) }); n != 0 {
			t.Fatalf("count_digits(%q) allocated %v, want 0", s, n)
		}
		if n := testing.AllocsPerRun(100, func() { sinkInt = F_App_Main__count_wild(&fb, 1, s) }); n != 0 {
			t.Fatalf("count_wild(%q) allocated %v, want 0", s, n)
		}
		if n := testing.AllocsPerRun(100, func() { sinkInt = F_App_Main__piped_fold(&fb, 1, s) }); n != 0 {
			t.Fatalf("piped_fold(%q) allocated %v, want 0", s, n)
		}
		if n := testing.AllocsPerRun(100, func() { sinkInt = F_App_Main__for_imp(&fb, 1, s) }); n != 0 {
			t.Fatalf("for_imp(%q) allocated %v, want 0", s, n)
		}
	}
}
"#;

#[test]
fn fused_string_chars_consumers_match_semantics_and_allocate_zero() {
    let (dbg_art, dbg_diags) = build_go_program(FUSED_CHARS_SRC, false);
    let (rel_art, rel_diags) = build_go_program(FUSED_CHARS_SRC, true);
    assert!(dbg_diags.is_empty(), "debug: {dbg_diags:#?}");
    assert!(rel_diags.is_empty(), "release: {rel_diags:#?}");

    let dbg_out = run_emitted_go(&dbg_art);
    let rel_out = run_emitted_go(&rel_art);
    assert_eq!(rel_out, dbg_out, "release vs debug mismatch");
    assert!(
        rel_out.contains("(true, false, 0, 0, 0, 0, true, 0)"),
        "empty sample wrong:\n{rel_out}"
    );
    assert!(
        rel_out.contains("(true, false, 10, 10,"),
        "ascii digits sample wrong:\n{rel_out}"
    );
    assert!(
        rel_out.contains("(false, true, 0, 5,") && rel_out.contains(", 6, true, 500)"),
        "unicode + emoji sample wrong:\n{rel_out}"
    );
    assert!(
        rel_out.contains("(false, false, 2, 4,") && rel_out.contains(", 4, true, 402)"),
        "lone surrogate sample wrong:\n{rel_out}"
    );

    let main_go = find_go(&rel_art, "m_App_Main.go");
    for fn_hdr in [
        "func F_App_Main__check_all(",
        "func F_App_Main__check_any(",
        "func F_App_Main__count_digits(",
        "func F_App_Main__count_wild(",
        "func F_App_Main__fold_codes(",
        "func F_App_Main__piped_fold(",
        "func F_App_Main__for_imp(",
    ] {
        let blk = fn_block(main_go, fn_hdr);
        assert!(
            !blk.contains("F_String__chars(") && !blk.contains("flickrt.Chars("),
            "release {fn_hdr} should fuse String.chars without allocating []string:\n{blk}"
        );
    }

    let out = run_go_test_in_emitted(&rel_art, "chars_alloc_test.go", FUSED_CHARS_ALLOC_TEST);
    assert!(out.contains("PASS"), "{out}");
}

#[test]
fn typed_list_binding_signature_rejects_mismatched_element_type() {
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let items = lang_items();
    let lang = Known::of(&items);
    let ir = lower_text(
        "App",
        "module App exposing (main)\n\nimport String\nimport Host\nimport Platform\n\
         main : Unit ->{Host.Console} Unit\n\
         let main () = Platform.stdout_line (show (String.chars \"hi\"))\n",
    )
    .expect("lowers");
    let bad = Bindings::parse(["[flick:rt]\nstringChars Chars(string) []int32\n"]);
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
        bindings: &bad,
        lang: &lang,
    });
    assert!(
        out.diagnostics.iter().any(|d| {
            d.message.contains("[flick:rt] stringChars") && d.message.contains("String.chars")
        }),
        "expected mismatch diagnostic for []int32 vs List String, got: {:?}",
        out.diagnostics
    );
}
