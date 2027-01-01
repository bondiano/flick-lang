//! Codegen and runtime regression tests for owned/by-value built-in std ADTs
//! (`ByteSize`, `Trie`, `Fln`) and by-value `Option Record` (`OptPayload::Record`).

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::{env, fs, process};

use super::tests::{build, run_fixture};
use super::{Input, Output, RUNTIME, go, go_mod};
use crate::build::builtin_modules;
use crate::build::go::bindings;
use crate::codegen::Known;
use crate::ir::tests::lower_text;
use crate::ir::{Module, lang_items};
use crate::opt;

fn file<'a>(out: &'a Output, suffix: &str) -> &'a str {
    out.files
        .iter()
        .find(|(name, _)| name.ends_with(suffix))
        .map_or_else(
            || panic!("missing file ending with `{suffix}`"),
            |(_, content)| content.as_str(),
        )
}

fn fn_body<'a>(go_src: &'a str, full_name: &str) -> &'a str {
    let start = go_src
        .find(&format!("func {full_name}("))
        .unwrap_or_else(|| panic!("missing {full_name}:\n{go_src}"));
    let rest = &go_src[start..];
    let end = rest.find("\n\nfunc ").unwrap_or(rest.len());
    &rest[..end]
}

fn build_release(text: &str) -> Output {
    let mut ir = lower_text("App", text).expect("lowers");
    let exported = |name: &str| name == "main";
    opt::optimize(&mut ir, &exported, &|_: &str, _: &str| None, &|_, _| None);
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    go(&Input {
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
        lang: &Known::of(&lang_items()),
    })
}

fn run_emitted(tag: &str, out: &Output) -> String {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir: PathBuf = env::temp_dir().join(format!("flick-std-adt-{tag}-{}-{id}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("flickrt")).expect("mkdir flickrt");
    fs::write(dir.join("go.mod"), go_mod(&[])).expect("write go.mod");
    for (rel, contents) in &out.files {
        let dest = dir.join(rel);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent).expect("mkdir parent");
        }
        fs::write(dest, contents).expect("write emitted go");
    }
    for (rel, contents) in RUNTIME {
        let dest = dir.join("flickrt").join(rel);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent).expect("mkdir runtime parent");
        }
        fs::write(dest, contents).expect("write runtime go");
    }
    let res = run_fixture(&dir, &[("CGO_ENABLED", "0")]);
    let stdout = String::from_utf8_lossy(&res.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&res.stderr).into_owned();
    let _ = fs::remove_dir_all(&dir);
    assert!(
        res.status.success(),
        "Go fixture `{tag}` failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    stdout
}

#[test]
fn bytesize_unit_is_by_value_adt_without_istag_in_place() {
    let src = r#"module App exposing (main)

import ByteSize
import Host
import Option
import Platform

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let a = Option.with_default ByteSize.zero (ByteSize.from_string "1.5 KiB")
  let b = Option.with_default ByteSize.zero (ByteSize.megabytes 2.5)
  let opts = { precision = Some 2; trailingZeros = None; binary = false; unit = None }
  let rendered = ByteSize.format ByteSize.default_format a ++ "|" ++ ByteSize.format opts b
  let same = ByteSize.KiB == ByteSize.KiB && ByteSize.KiB != ByteSize.KB
  let mi = ByteSize.to_unit ByteSize.KiB a > 1.0
  Platform.stdout_line (rendered ++ "|" ++ show same ++ "|" ++ show mi)
"#;
    let out = build(src);
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);

    let adts = file(&out, "adt_types.go");
    assert!(
        adts.contains("type A_ByteSize__ByteUnit struct {\n\ttag uint8\n}"),
        "{adts}"
    );

    let bs = file(&out, "m_ByteSize.go");
    let place = fn_body(bs, "F_ByteSize__place");
    assert!(
        !place.contains("flickrt.IsTag"),
        "ByteSize.place must not call flickrt.IsTag:\n{place}"
    );
    assert!(
        place.contains(".tag"),
        "ByteSize.place must switch/compare on integer .tag:\n{place}"
    );

    let stdout = run_emitted("bytesize", &out);
    assert_eq!(stdout.trim(), "1.5 KiB|2.5 MB|true|true");
}

#[test]
fn trie_uses_owned_structs_without_data_or_istag() {
    let src = r#"module App exposing (main)

import Host
import List
import Option
import Platform
import String
import Trie

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let t0 =
    Trie.empty
      |> Trie.insert "" 100
      |> Trie.insert "app" 1
      |> Trie.insert "apple" 2
      |> Trie.insert "apricot" 3
      |> Trie.insert "banana" 4
      |> Trie.insert "apple" 20
  let g1 = Option.with_default (-1) (Trie.get "" t0)
  let g2 = Option.with_default (-1) (Trie.get "apple" t0)
  let g3 = Option.with_default (-1) (Trie.get "missing" t0)
  let pref = Trie.keys_with_prefix "ap" t0
  let lp =
    match Trie.longest_prefix_of "applesauce" t0 with
    | Some (k, v) -> k ++ ":" ++ show v
    | None -> "none"
  let t1 = t0 |> Trie.remove "missing" |> Trie.remove "apricot" |> Trie.remove ""
  let t2 = Trie.modify "app" (fun x -> x + 9) t1
  let total = Trie.reduce 0 (fun acc v k -> acc + v + String.length k) t2
  let mapped = Trie.map (fun v _ -> v * 2) t2
  let filtered = Trie.filter (fun v _ -> v >= 40) mapped
  let eq_ok = filtered == Trie.from_list [("apple", 40)]
  Platform.stdout_line
    (show (Trie.size t0, g1, g2, g3, pref, lp, Trie.size t1, total, Trie.size filtered, eq_ok))
"#;
    let dbg = build(src);
    assert!(dbg.diagnostics.is_empty(), "{:?}", dbg.diagnostics);

    let owned = file(&dbg, "own_types.go");
    assert!(owned.contains("type T_Trie_Node__Tip struct{}"), "{owned}");
    assert!(owned.contains("type T_Trie_Node__Node struct {"), "{owned}");
    assert!(owned.contains("type T_Trie__Trie struct {"), "{owned}");

    let trie_go = file(&dbg, "m_Trie.go");
    assert!(
        !trie_go.contains("*flickrt.Data"),
        "m_Trie.go must not touch *flickrt.Data:\n{trie_go}"
    );
    assert!(
        !trie_go.contains("flickrt.IsTag"),
        "m_Trie.go must not call flickrt.IsTag:\n{trie_go}"
    );
    assert!(
        !trie_go.contains("flickrt.NewData(\"Node#")
            && !trie_go.contains("flickrt.NewData(\"Trie#")
            && !trie_go.contains("flickrt.Nullary(\"Tip#"),
        "m_Trie.go must not construct Trie/Node/Tip via flickrt.NewData/Nullary:\n{trie_go}"
    );

    let expected =
        "(5, 100, 20, -1, [\"app\", \"apple\", \"apricot\"], \"apple:20\", 3, 48, 1, true)";
    assert_eq!(run_emitted("trie-dbg", &dbg).trim(), expected);

    let rel = build_release(src);
    assert!(rel.diagnostics.is_empty(), "{:?}", rel.diagnostics);
    assert_eq!(run_emitted("trie-rel", &rel).trim(), expected);
}

#[test]
fn list_get_over_closed_record_avoids_ref_boxing() {
    let src = r#"module App exposing (main)

import Host
import List
import Option
import Platform

type alias Entry = { a : Int; b : String }

blank : Entry
let blank = { a = -1; b = "" }

read_a : Int -> List Entry -> Int
let read_a i xs = (Option.with_default blank (List.at i xs)).a

opt_entry : Bool -> Entry -> Option Entry
let opt_entry ok e = if ok then Some e else None

open_opt : Bool -> { a : Int | r } -> Option { a : Int | r }
let open_opt ok r = if ok then Some r else None

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let xs = [{ a = 10; b = "x" }, { a = 20; b = "y" }]
  let v0 = read_a 0 xs
  let v1 = read_a 1 xs
  let v2 = read_a 5 xs
  let o1 = opt_entry true { a = 7; b = "ok" }
  let o2 = opt_entry false blank
  let eq_same = o1 == Some { a = 7; b = "ok" } && o1 != o2 && o2 == None
  let cmp_ok = compare o2 o1 == LT
  let open_a =
    match open_opt true { a = 42; b = "z" } with
    | Some r -> r.a
    | None -> 0
  Platform.stdout_line (show (v0, v1, v2, eq_same, cmp_ok, open_a, show o1))
"#;
    let out = build(src);
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);

    let app_go = file(&out, "m_App.go");
    let read_a = fn_body(app_go, "F_App__read_a");
    assert!(
        read_a.contains("flickrt.ListGetOpt("),
        "List.at on List Record must use flickrt.ListGetOpt:\n{read_a}"
    );
    assert!(
        read_a.contains("flickrt.WithDefaultOpt("),
        "Option.with_default on Option Record must use flickrt.WithDefaultOpt:\n{read_a}"
    );
    assert!(
        !read_a.contains("flickrt.ListGetRef("),
        "List.at on List Record must not box via ListGetRef:\n{read_a}"
    );
    assert!(
        app_go.contains("func F_App__opt_entry(fb *flickrt.Fiber, l_ok bool, l_e R_a_b_")
            && app_go.contains(") flickrt.Opt[R_a_b_"),
        "{app_go}"
    );
    assert!(
        app_go.contains(
            "func F_App__open_opt(fb *flickrt.Fiber, l_ok bool, l_r flickrt.Value) flickrt.Value"
        ),
        "{app_go}"
    );

    let expected = "(10, 20, -1, true, true, 42, \"Some { a = 7, b = \\\"ok\\\" }\")";
    assert_eq!(run_emitted("opt-rec", &out).trim(), expected);
}

#[test]
fn fln_codec_and_std_adt_dynamic_boundaries_match_in_debug_and_release() {
    let src = r#"module App exposing (main)

import ByteSize
import Fln
import Fln.Codec
import Host
import Option
import Platform
import Schema

type Mode = Fast | Slow Int
  deriving Eq, Ord, Show, Schema

type Config = Config { count : Int; small : Int8; mode : Mode; note : Option String }
  deriving Eq, Show, Schema

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let cfg = Config { count = 7; small = 12i8; mode = Slow 3; note = Some "hi" }
  let encoded = Fln.Codec.encode Config.schema cfg
  let ok_rt =
    match encoded with
    | Ok text -> Fln.Codec.decode Config.schema text == Ok cfg
    | Err _ -> false
  let suf_ok = Fln.I8 == Fln.I8 && show Fln.U64 == "U64"
  let parsed = Fln.parse "{ a = 1i8; b = Some true }"
  let parsed_ok =
    match parsed with
    | Ok (Fln.Record [(_, Fln.Int _ (Some Fln.I8)), (_, Fln.Constructor _ "Some" [Fln.Bool true])]) ->
      true
    | _ -> false
  let unit_eq = [ByteSize.B, ByteSize.KiB] == [ByteSize.B, ByteSize.KiB]
  Platform.stdout_line (show (ok_rt, suf_ok, parsed_ok, unit_eq))
"#;
    let dbg = build(src);
    assert!(dbg.diagnostics.is_empty(), "{:?}", dbg.diagnostics);

    let adts = file(&dbg, "adt_types.go");
    assert!(adts.contains("type A_Fln__NumSuffix struct {"), "{adts}");
    assert!(
        adts.contains("type A_ByteSize__ByteUnit struct {"),
        "{adts}"
    );

    let owned = file(&dbg, "own_types.go");
    assert!(owned.contains("type T_Fln__I8 struct{}"), "{owned}");
    assert!(owned.contains("type T_Fln__Int struct {"), "{owned}");
    assert!(owned.contains("type T_Fln__Bool struct {"), "{owned}");
    assert!(
        owned.contains("type T_Fln__Constructor struct {"),
        "{owned}"
    );

    let expected = "(true, true, true, true)";
    assert_eq!(run_emitted("fln-dyn-dbg", &dbg).trim(), expected);

    let rel = build_release(src);
    assert!(rel.diagnostics.is_empty(), "{:?}", rel.diagnostics);
    assert_eq!(run_emitted("fln-dyn-rel", &rel).trim(), expected);
}
