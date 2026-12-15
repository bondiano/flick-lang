//! End-to-end JS and Go release optimizer tests for known top-level records of
//! functions, composed `Optic` chains, distinct closure captures, dynamic
//! module-ordered initialization, known-context dictionaries, and recursion
//! budgets (#1052).

use std::collections::{BTreeMap, HashMap, HashSet};
use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::sync::atomic::{AtomicUsize, Ordering};

use super::tests::{builtin_arity, builtin_generic, release};
use crate::build::{self, Artifact, Settings};
use crate::codegen::test_options::resolved_by;
use crate::codegen::{EffectBridge, Known, Labels, Options, js};
use crate::diagnostics::Severity;
use crate::ir::tests::check_text;
use crate::ir::{Module, lang_items};
use crate::project::{self, Host};
use crate::source::{FileId, SourceMap};
use crate::types;
use flick_backend_support::opt as portable;

struct MemHost {
    files: BTreeMap<PathBuf, Vec<u8>>,
}

impl Host for MemHost {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.files
            .get(path)
            .cloned()
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, path.display().to_string()))
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

fn build_project(
    entry_module: &str,
    entry_path: &str,
    files: &[(&str, &str)],
    release: bool,
) -> (Vec<Artifact>, Vec<Artifact>) {
    let mut map = BTreeMap::new();
    for (path, content) in files {
        map.insert(PathBuf::from(path), content.as_bytes().to_vec());
    }
    let host = MemHost { files: map };
    let mut sources = SourceMap::default();
    let root = PathBuf::from(entry_path);
    let (diags, compilation) = project::compile(&host, &mut sources, None, &[root]);
    let errs: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errs.is_empty(), "compile errors: {errs:#?}");

    let entries = [("main".to_owned(), entry_module.to_owned())];
    let source_path = |f: FileId| format!("file:{}", f.index());
    let source_dir = |_: &str| Some(PathBuf::from("src"));
    let settings = Settings {
        package: None,
        entries: &entries,
        typescript: false,
        release,
        extras: build::Extras {
            dts: false,
            promise_facade: false,
            rt: false,
            schema_aot: false,
            labels: Labels::None,
        },
        source_path: &source_path,
        source_dir: &source_dir,
        out_dir: Path::new("dist"),
        root: None,
        backend: build::Backend::Rt,
        effect_bridge: EffectBridge::Absent,
        ui: None,
        runners: &[],
        environment: None,
    };
    let (js_out, js_diags) = build::emit(&compilation, &sources, &settings);
    assert!(js_diags.is_empty(), "js diagnostics: {js_diags:#?}");
    let (go_out, go_diags) =
        build::go::emit(&compilation, &sources, &settings, &[], false, &|_| None);
    assert!(go_diags.is_empty(), "go diagnostics: {go_diags:#?}");
    (js_out, go_out)
}

fn find_artifact<'a>(artifacts: &'a [Artifact], suffix: &str) -> &'a str {
    artifacts
        .iter()
        .find_map(|a| a.path.ends_with(suffix).then_some(a.contents.as_str()))
        .unwrap_or_else(|| {
            let names: Vec<_> = artifacts.iter().map(|a| a.path.as_str()).collect();
            panic!("missing `{suffix}` in {names:?}");
        })
}

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_emitted_go(artifacts: &[Artifact]) -> String {
    static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
    let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("flick-eval-fn-records-{}-{id}", process::id()));
    let _guard = TempDir(dir.clone());
    for art in artifacts {
        let full = dir.join(&art.path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("mkdir");
        }
        fs::write(&full, &art.contents).expect("write artifact");
    }
    let out = Command::new("go")
        .args(["run", "."])
        .current_dir(dir.join("go/main"))
        .env("GOTOOLCHAIN", "local")
        .env("CGO_ENABLED", "0")
        .output()
        .expect("run emitted go");
    assert!(
        out.status.success(),
        "Go fixture failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout).expect("utf-8 stdout")
}

fn definition_slice<'a>(js_code: &'a str, name: &str) -> &'a str {
    let start = js_code
        .find(&format!("export const {name} "))
        .or_else(|| js_code.find(&format!("const {name} ")))
        .unwrap_or_else(|| panic!("`{name}` not found in\n{js_code}"));
    let rest = &js_code[start..];
    let end = [
        rest[1..].find("\nexport const "),
        rest[1..].find("\nconst "),
    ]
    .into_iter()
    .flatten()
    .min()
    .map_or(rest.len(), |i| i + 1);
    &rest[..end]
}

fn go_func_slice<'a>(go_code: &'a str, name: &str) -> &'a str {
    let start = go_code
        .find(&format!("func {name}("))
        .unwrap_or_else(|| panic!("`func {name}(` not found in\n{go_code}"));
    let rest = &go_code[start..];
    let end = rest[1..].find("\nfunc ").map_or(rest.len(), |i| i + 1);
    &rest[..end]
}

fn emit_release_js(ir: &Module, known: &Known<'_>) -> String {
    let resolved = resolved_by(ir, &str::to_owned);
    let options = Options {
        builtins: &[],
        paths: None,
        packages: &BTreeMap::new(),
        resolved: &resolved,
        typescript: None,
        release: true,
        workers: &HashMap::new(),
        direct: &HashSet::new(),
        labels: Labels::default(),
        rt: false,
        effect_bridge: EffectBridge::Absent,
        lang: known,
        adapter_stubs: None,
        types: None,
        sync_foreigns: None,
    };
    js(ir, &options).code
}

fn emit_js_with_config(
    text: &str,
    config: &portable::eval::EvalConfig,
) -> (String, portable::eval::EvalCounters) {
    let (mut ir, interface) = check_text("App", text).expect("lowers");
    let table = lang_items();
    let known = Known::of(&table);
    let builtin = |module: &str| {
        types::builtin_sources()
            .iter()
            .any(|(name, _)| *name == module)
    };
    let counters = portable::optimize_with_eval(
        &mut ir,
        &|name: &str| interface.exports_value(name),
        &builtin_generic,
        &builtin_arity,
        &known,
        &builtin,
        config,
        &portable::eval::NoPrimitives,
    );
    (emit_release_js(&ir, &known), counters)
}

#[test]
fn bench_optic_one_collapses_all_optic_chains_on_js_and_go() {
    let optic_source = include_str!("../../../packages/std/src/Optic.fl");
    let bench_raw = include_str!("../../../tools/bench/optic.fl");
    let bench_source = bench_raw
        .replacen(
            "module App.Main exposing (main)",
            "module App.Main exposing (main, one)",
            1,
        )
        .replacen(
            "even : Optic.Prism Int Int",
            "identity : a -> a\nlet identity x = x\n\neven : Optic.Prism Int Int",
            1,
        );

    let (js_rel, go_rel) = build_project(
        "App.Main",
        "src/App/Main.fl",
        &[
            ("src/Optic.fl", optic_source),
            ("src/App/Main.fl", &bench_source),
        ],
        true,
    );

    let main_js = find_artifact(&js_rel, "App/Main.js");
    let one_js = definition_slice(main_js, "one");
    assert!(
        !one_js.contains("$m_Optic") && !one_js.contains("Optic"),
        "expected zero Optic calls in JS `one`, got:\n{one_js}"
    );
    assert!(
        !one_js.contains("$rt.ok") && !one_js.contains("$rt.err") && !one_js.contains("_tag"),
        "expected zero Result/Optic wrapper allocations in JS `one`, got:\n{one_js}"
    );
    for line in one_js.lines().skip(1) {
        assert!(
            !line.contains("=>") || line.contains("$m_List"),
            "unexpected closure `{line}` in JS `one`:\n{one_js}"
        );
    }
    assert!(
        one_js.contains("shape.corner.x + 1"),
        "expected direct record projection/update in JS `one`, got:\n{one_js}"
    );

    let main_go = find_artifact(&go_rel, "m_App_Main.go");
    let one_go = go_func_slice(main_go, "F_App_Main__one");
    assert!(
        !one_go.contains("F_Optic__"),
        "expected no F_Optic__* calls or values in Go `one`, got:\n{one_go}"
    );
    assert!(
        !one_go.contains("flickrt.Apply"),
        "expected no flickrt.Apply in Go `one`, got:\n{one_go}"
    );
    assert!(
        !one_go.contains("Optic"),
        "expected no Optic references in Go `one`, got:\n{one_go}"
    );
}

#[test]
fn cross_module_top_level_record_of_functions_and_dynamic_read() {
    let lib_source = "\
module Lib exposing (Lens, make_lens, compose_lens, get, set, box_val, inner_x)

opaque type Lens s a = Lens { read : s -> a; write : a -> s -> s }

make_lens : (s -> a) -> (a -> s -> s) -> Lens s a
let make_lens r w = Lens { read = r; write = w }

compose_lens : Lens a b -> Lens s a -> Lens s b
let compose_lens (Lens inner) (Lens outer) =
  Lens {
    read = fun s -> inner.read (outer.read s);
    write = fun b s -> outer.write (inner.write b (outer.read s)) s
  }

get : Lens s a -> s -> a
let get (Lens l) s = l.read s

set : Lens s a -> a -> s -> s
let set (Lens l) a s = l.write a s

box_val : Lens { inner : { x : Int; y : Int }; tag : String } { x : Int; y : Int }
let box_val = make_lens .inner (fun inner r -> { inner = inner; tag = r.tag })

inner_x : Lens { x : Int; y : Int } Int
let inner_x = make_lens .x (fun x p -> { x = x; y = p.y })
";
    let app_source = "\
module App exposing (main, update_x, pass_dynamically)
import Host
import Lib exposing (Lens)
import Platform

full_lens : Lens { inner : { x : Int; y : Int }; tag : String } Int
let full_lens = Lib.compose_lens Lib.inner_x Lib.box_val

update_x : { inner : { x : Int; y : Int }; tag : String } -> Int -> { inner : { x : Int; y : Int }; tag : String }
let update_x item v = Lib.set full_lens v item

pass_dynamically : (Lens { x : Int; y : Int } Int -> Int) -> Int
let pass_dynamically consumer = consumer Lib.inner_x

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let updated = update_x { inner = { x = 1; y = 2 }; tag = \"ok\" } 9
  let dyn = pass_dynamically (fun l -> Lib.get l updated.inner)
  Platform.stdout_line (show (updated.inner.x, updated.inner.y, updated.tag, dyn))
";
    let (js_rel, go_rel) = build_project(
        "App",
        "src/App.fl",
        &[("src/Lib.fl", lib_source), ("src/App.fl", app_source)],
        true,
    );
    let js_code = find_artifact(&js_rel, "App.js");
    let update_js = definition_slice(js_code, "update_x$2");
    assert!(
        !update_js.contains("$m_Lib") && !update_js.contains("=> {\n"),
        "expected cross-module optic chain in `update_x` to inline directly, got:\n{update_js}"
    );
    assert!(
        update_js.contains("item.inner.y") && update_js.contains("item.tag"),
        "expected direct nested record update in `update_x`, got:\n{update_js}"
    );
    let dyn_js = definition_slice(js_code, "pass_dynamically");
    assert!(
        dyn_js.contains("consumer($m_Lib.inner_x)"),
        "expected dynamic optic read to pass exported $m_Lib.inner_x intact, got:\n{dyn_js}"
    );
    assert_eq!(run_emitted_go(&go_rel), "(9, 2, \"ok\", 9)\n");
}

#[test]
fn top_level_optics_preserve_distinct_captures_and_runtime_captured_lens() {
    let source = "\
module App exposing (offset10, offset20, both_static, apply_dynamic, runtime_lens_use)

type Lens s a = Lens { read : s -> a; write : a -> s -> s }

make_offset : Int -> Lens { x : Int; y : Int } Int
let make_offset delta =
  Lens {
    read = (_.x + delta);
    write = fun v r -> { x = v - delta; y = r.y }
  }

offset10 : Lens { x : Int; y : Int } Int
let offset10 = make_offset 10

offset20 : Lens { x : Int; y : Int } Int
let offset20 = make_offset 20

both_static : { x : Int; y : Int } -> Int
let both_static r =
  let (Lens l1) = offset10
  let (Lens l2) = offset20
  l1.read r + l2.read r

apply_dynamic : (Lens { x : Int; y : Int } Int -> Int) -> Int
let apply_dynamic f = f offset10 + f offset20

runtime_lens_use : Int -> { x : Int; y : Int } -> { x : Int; y : Int }
let runtime_lens_use scale r =
  let (Lens scaled) = make_offset scale
  scaled.write (scaled.read r * 2) r
";
    let js_code = release(source);
    let static_js = definition_slice(&js_code, "both_static");
    assert!(
        static_js.contains("10") && static_js.contains("20"),
        "distinct captured deltas 10 and 20 must stay distinct:\n{static_js}"
    );
    assert!(
        !static_js.contains("make_offset"),
        "expected specialized field reads without `make_offset` call:\n{static_js}"
    );

    let off10_js = definition_slice(&js_code, "offset10");
    let off20_js = definition_slice(&js_code, "offset20");
    assert!(
        off10_js.contains("+ 10")
            && off10_js.contains("- 10")
            && !off10_js.contains("+ 20")
            && !off10_js.contains("- 20"),
        "offset10 must capture only 10:\n{off10_js}"
    );
    assert!(
        off20_js.contains("+ 20")
            && off20_js.contains("- 20")
            && !off20_js.contains("+ 10")
            && !off20_js.contains("- 10"),
        "offset20 must capture only 20:\n{off20_js}"
    );

    let runtime_js = definition_slice(&js_code, "runtime_lens_use");
    assert!(
        runtime_js.contains("scale"),
        "runtime-captured parameter must be preserved in lens use:\n{runtime_js}"
    );
}

#[test]
fn dynamic_runtime_read_optic_preserves_declaration_order_and_go_debug_release_parity() {
    let order_source = "\
module App exposing (first_rec, second_rec, third_rec, read_all)

type Ops = Ops { f : Int -> Int; tag : Int }

make_ops : Int -> Ops
let make_ops n = Ops { f = fun x -> x + n; tag = n }

first_rec : Ops
let first_rec = make_ops 1

second_rec : Ops
let second_rec = make_ops 2

third_rec : Ops
let third_rec = make_ops 3

read_all : (Ops -> Int) -> Int
let read_all g = g first_rec + g second_rec + g third_rec
";
    let js_code = release(order_source);
    let p1 = js_code.find("export const first_rec").expect("first_rec");
    let p2 = js_code.find("export const second_rec").expect("second_rec");
    let p3 = js_code.find("export const third_rec").expect("third_rec");
    let p4 = js_code.find("export const read_all").expect("read_all");
    assert!(
        p1 < p2 && p2 < p3 && p3 < p4,
        "module top-level initialization order must be preserved:\n{js_code}"
    );

    // End-to-end Go debug vs release parity for distinct captures, runtime-captured
    // lens write, and dynamically read top-level optics.
    let runnable = "\
module Main exposing (main)

import Host
import Platform

type Lens s a = Lens { read : s -> a; write : a -> s -> s }

make_offset : Int -> Lens { x : Int; y : Int } Int
let make_offset delta =
  Lens {
    read = (_.x + delta);
    write = fun v r -> { x = v - delta; y = r.y }
  }

offset10 : Lens { x : Int; y : Int } Int
let offset10 = make_offset 10

offset20 : Lens { x : Int; y : Int } Int
let offset20 = make_offset 20

apply_lens : Lens { x : Int; y : Int } Int -> { x : Int; y : Int } -> Int
let apply_lens (Lens l) r =
  let updated = l.write (l.read r + 5) r
  updated.x * 100 + updated.y

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let pt = { x = 7; y = 3 }
  let (Lens l1) = offset10
  let (Lens l2) = offset20
  let static_sum = l1.read pt + l2.read pt
  let dyn_sum = apply_lens offset10 pt + apply_lens offset20 pt
  let runtime_delta = if pt.x > 0 then pt.y * 4 else 1
  let (Lens rt) = make_offset runtime_delta
  let written = rt.write (rt.read pt * 2) pt
  Platform.stdout_line (show (static_sum, dyn_sum, written.x, written.y))
";
    let (_, go_dbg) = build_project("Main", "src/Main.fl", &[("src/Main.fl", runnable)], false);
    let (_, go_rel) = build_project("Main", "src/Main.fl", &[("src/Main.fl", runnable)], true);
    // static_sum: (7+10) + (7+20) = 44
    // apply_lens offset10 pt: read=17, write(22) -> x=12, y=3 -> 1203; offset20: read=27, write(32) -> x=12, y=3 -> 1203; sum=2406
    // runtime_delta = 12; rt.read(pt) = 19; rt.write(38, pt) -> x = 26, y = 3
    let expected = "(44, 2406, 26, 3)\n";
    assert_eq!(run_emitted_go(&go_dbg), expected);
    assert_eq!(run_emitted_go(&go_rel), expected);
}

#[test]
fn known_instance_dictionary_with_context_evaluates_cleanly() {
    let source = "\
module App exposing (ops, use_ops, show_ops, use_show)

type Box a = Box a

class Describe a =
  describe : a -> String

instance Describe Int =
  let describe n = show n

instance Describe a => Describe (Box a) =
  let describe (Box x) = \"Box(\" ++ describe x ++ \")\"

ops : { render : Box (Box Int) -> String }
let ops = { render = fun x -> describe x }

use_ops : String
let use_ops = ops.render (Box (Box 42))

show_ops : { render : Option (Result String Int) -> String }
let show_ops = { render = fun x -> show x }

use_show : String
let use_show = show_ops.render (Some (Ok 7))
";
    let (js_code, counters) = super::eval_primitives_tests::emit_js_with_reviewed_primitives(
        source,
        &portable::eval::EvalConfig::default(),
    );
    let use_js = definition_slice(&js_code, "use_ops");
    assert!(
        use_js.contains("\"Box(Box(42))\""),
        "expected known instance with nested context to fold to \"Box(Box(42))\" (counters: {counters:?}):\n{use_js}\nfull:\n{js_code}"
    );
    let show_js = definition_slice(&js_code, "use_show");
    assert!(
        show_js.contains("\"Some (Ok 7)\""),
        "expected #807 Show dictionary inside record of functions to fold cleanly:\n{show_js}\nfull:\n{js_code}"
    );
}

#[test]
fn recursive_record_build_stops_cleanly_at_evaluator_budget() {
    let source = "\
module App exposing (build, result)

type Fn = Fn (Int -> Int)

build : Int -> Fn
let rec build n =
  if n <= 0 then
    Fn (fun x -> x)
  else
    let (Fn inner) = build (n - 1)
    Fn (fun x -> inner (x + 1))

result : Int
let result =
  let (Fn f) = build 100
  f 5
";
    let config = portable::eval::EvalConfig {
        max_trial_steps: 25,
        ..Default::default()
    };
    let (js_code, counters) = emit_js_with_config(source, &config);
    assert!(
        counters.budget > 0,
        "expected deep recursive function-record build to stop at budget: {counters:?}"
    );
    assert!(
        js_code.contains("build("),
        "expected residual runtime call to `build` after hitting budget:\n{js_code}"
    );
}
