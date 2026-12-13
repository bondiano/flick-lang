//! End-to-end JS and Go regression tests for the unified call-site cost
//! decision engine (#810): closed vs mixed `age`, known vs unknown callbacks on
//! dynamic `Option`, distinct closure environments, captured `let mut` values,
//! stopped concrete evaluation falling through to dynamic inlining and list
//! fusion, and retained dynamic worker paths.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::build::{self, Artifact, Settings};
use crate::codegen::Labels;
use crate::diagnostics::Severity;
use crate::project::{self, Host};
use crate::source::{FileId, SourceMap};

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
        effect_bridge: flick_backend_support::EffectBridge::Absent,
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
    let dir = env::temp_dir().join(format!("flick-opt-810-{}-{id}", process::id()));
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

const CLOSED_AGE_SRC: &str = r#"module App.Main exposing (main)

import Host
import Int
import Platform

age : String -> Result String Int
let age text =
  match Int.parse text with
  | Some n when n >= 0 -> Ok n
  | Some _ -> Err "an age is not negative"
  | None -> Err "not a number: \{text}"

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line (show (age "36"))
  Platform.stdout_line (show (age "-5"))
  Platform.stdout_line (show (age "ada"))
"#;

const MIXED_AGE_SRC: &str = r#"module App.Main exposing (main)

import Host
import Int
import List
import Platform

age : String -> Result String Int
let age text =
  match Int.parse text with
  | Some n when n >= 0 -> Ok n
  | Some _ -> Err "an age is not negative"
  | None -> Err "not a number: \{text}"

main : Unit ->{Host.Console, Host.Arguments} Unit
let main () =
  let first =
    match Platform.args () with
    | [x, ..._] -> x
    | [] -> "21"
  let second =
    match Platform.args () with
    | [_, y, ..._] -> y
    | _ -> "-4"
  Platform.stdout_line (show (age "36"))
  Platform.stdout_line (show (age first))
  Platform.stdout_line (show (age second))
"#;

#[test]
fn closed_age_folds_and_drops_callee_while_mixed_age_retains_runtime_callee() {
    let (closed_js, closed_go) = build_project(
        "App.Main",
        "src/App/Main.fl",
        &[("src/App/Main.fl", CLOSED_AGE_SRC)],
        true,
    );
    let (_, closed_go_dbg) = build_project(
        "App.Main",
        "src/App/Main.fl",
        &[("src/App/Main.fl", CLOSED_AGE_SRC)],
        false,
    );
    let c_js = find_artifact(&closed_js, "App/Main.js");
    let c_go = find_artifact(&closed_go, "m_App_Main.go");
    for (label, code) in [("JS", c_js), ("Go", c_go)] {
        assert!(code.contains("\"Ok 36\""), "{label}:\n{code}");
        assert!(
            code.contains("\"Err \\\"an age is not negative\\\"\""),
            "{label}:\n{code}"
        );
        assert!(
            code.contains("\"Err \\\"not a number: ada\\\"\""),
            "{label}:\n{code}"
        );
        assert!(
            !code.contains("const age =") && !code.contains("func F_App_Main__age("),
            "{label} should drop dead private age when all calls fold:\n{code}"
        );
    }
    let closed_want = "Ok 36\nErr \"an age is not negative\"\nErr \"not a number: ada\"\n";
    assert_eq!(run_emitted_go(&closed_go_dbg), closed_want);
    assert_eq!(run_emitted_go(&closed_go), closed_want);

    let (mixed_js, mixed_go) = build_project(
        "App.Main",
        "src/App/Main.fl",
        &[("src/App/Main.fl", MIXED_AGE_SRC)],
        true,
    );
    let (_, mixed_go_dbg) = build_project(
        "App.Main",
        "src/App/Main.fl",
        &[("src/App/Main.fl", MIXED_AGE_SRC)],
        false,
    );
    let m_js = find_artifact(&mixed_js, "App/Main.js");
    let m_go = find_artifact(&mixed_go, "m_App_Main.go");
    assert!(
        m_js.contains("\"Ok 36\"") && m_js.contains("const age ="),
        "mixed JS must fold closed call and keep shared runtime age:\n{m_js}"
    );
    assert!(
        m_go.contains("\"Ok 36\"") && m_go.contains("func F_App_Main__age("),
        "mixed Go must fold closed call and keep shared runtime age:\n{m_go}"
    );
    let mixed_want = "Ok 36\nOk 21\nErr \"an age is not negative\"\n";
    assert_eq!(run_emitted_go(&mixed_go_dbg), mixed_want);
    assert_eq!(run_emitted_go(&mixed_go), mixed_want);
}

const DYNAMIC_OPTION_AND_INTEGRATION_SRC: &str = r"module App.Main exposing (main, known_cb, unknown_cb, poly_unknown_cb, kept_after_mutation, stopped_eval_fuses)

import Host
import List
import Option
import Platform

known_cb : Option Int -> Option Int
let known_cb opt = Option.map (+ 1) opt

unknown_cb : (Int -> Int) -> Option Int -> Option Int
let unknown_cb f opt = Option.map f opt

poly_unknown_cb : (a -> b) -> Option a -> Option b
let poly_unknown_cb f opt = Option.map f opt

counters : List (Unit -> Int)
let counters = List.map (fun i -> fun () -> i * i) [1, 2, 3]

keep : Int -> (Unit -> Int)
let keep a = fun () -> a

kept_after_mutation : Int -> Int
let kept_after_mutation n =
  let mut x = n
  let f = keep x
  x = x + 100
  f ()

stopped_eval_fuses : Int -> Int
let stopped_eval_fuses limit =
  let large =
    List.range 0 600
    |> List.filter (_ % 2 == 0)
    |> List.map (+ 1)
    |> List.fold_left (+) 0
  let opt = if limit > 0 then Some limit else None
  large + Option.with_default 0 (Option.map (* 2) opt)

main : Unit ->{Host.Console, Host.Arguments} Unit
let main () =
  let n = List.length (Platform.args ())
  let opt = if n == 0 then Some 5 else None
  let dyn_f = if n == 0 then (+ 2) else (+ 3)
  let squares = List.map (_ ()) counters
  let a = known_cb opt
  let b = unknown_cb dyn_f opt
  let c = poly_unknown_cb (+ 3) opt
  Platform.stdout_line (show (squares, kept_after_mutation 7, a, b, c, stopped_eval_fuses (n + 4)))
";

fn js_decl<'a>(js: &'a str, name: &str) -> &'a str {
    let start = js
        .find(&format!("export const {name} ="))
        .unwrap_or_else(|| panic!("missing `{name}` in:\n{js}"));
    let rest = &js[start..];
    let end = rest[1..]
        .find("\nexport const ")
        .map_or(rest.len(), |i| i + 1);
    &rest[..end]
}

fn go_fn<'a>(go_src: &'a str, name: &str) -> &'a str {
    let start = go_src
        .find(&format!("func {name}("))
        .unwrap_or_else(|| panic!("missing `{name}` in:\n{go_src}"));
    let rest = &go_src[start..];
    let end = rest
        .find("\n}\n")
        .map_or(rest.len(), |idx| idx + "\n}\n".len());
    &rest[..end]
}

#[test]
fn dynamic_option_callbacks_distinct_closures_keep_mutation_and_stopped_eval_fusion() {
    let (js_rel, go_rel) = build_project(
        "App.Main",
        "src/App/Main.fl",
        &[("src/App/Main.fl", DYNAMIC_OPTION_AND_INTEGRATION_SRC)],
        true,
    );
    let (_, go_dbg) = build_project(
        "App.Main",
        "src/App/Main.fl",
        &[("src/App/Main.fl", DYNAMIC_OPTION_AND_INTEGRATION_SRC)],
        false,
    );
    let main_js = find_artifact(&js_rel, "App/Main.js");
    let main_go = find_artifact(&go_rel, "m_App_Main.go");

    // Known callback on dynamic Option eliminates call/closure on JS & Go.
    let js_known = js_decl(main_js, "known_cb");
    assert!(
        !js_known.contains("$m_Option.map"),
        "known_cb must inline Option.map on JS:\n{js_known}"
    );
    let go_main = go_fn(main_go, "F_App_Main__main");
    assert!(
        !go_main.contains("F_Option__map") && !go_main.contains("BoxOptInt"),
        "typed Option.map in Go main must inline without boxing:\n{go_main}"
    );

    // Unknown callback stays a call on JS when expansion buys nothing,
    // and retains its exported multi-arg worker (`unknown_cb$2`, `poly_unknown_cb$2`).
    let js_unknown = js_decl(main_js, "unknown_cb$2");
    assert!(
        js_unknown.contains("$m_Option.map"),
        "unknown_cb$2 should stay a call on JS:\n{js_unknown}"
    );
    let js_poly = js_decl(main_js, "poly_unknown_cb$2");
    assert!(
        js_poly.contains("$m_Option.map"),
        "poly_unknown_cb$2 should stay a call on JS:\n{js_poly}"
    );

    // Distinct closure environments fold to [1, 4, 9] in source order.
    assert!(
        main_js.contains("[1, 4, 9]") && main_go.contains("int32(1)"),
        "distinct closures should fold cleanly:\nJS:\n{main_js}"
    );

    // Captured mutable `x` preserves its pre-mutation value (never `() => x`).
    let js_kept = js_decl(main_js, "kept_after_mutation");
    assert!(
        !js_kept.contains("() => x"),
        "captured let mut must not capture mutable binding by reference:\n{js_kept}"
    );

    // Stopped concrete eval on 600-element range still fuses via `fuse_list` AND
    // allows dynamic `Option.map` + `Option.with_default` to inline!
    let js_stopped = js_decl(main_js, "stopped_eval_fuses");
    assert!(
        !js_stopped.contains("$m_List.filter")
            && !js_stopped.contains("$m_List.map")
            && !js_stopped.contains("$m_Option.map")
            && !js_stopped.contains("$m_Option.with_default"),
        "stopped eval must still allow list fusion and dynamic Option inlining on JS:\n{js_stopped}"
    );
    let go_stopped = go_fn(main_go, "F_App_Main__stopped_eval_fuses");
    assert!(
        !go_stopped.contains("F_List_Core__filter")
            && !go_stopped.contains("F_Option__map")
            && !go_stopped.contains("F_Option__with_default"),
        "stopped eval must still allow list fusion and dynamic Option inlining on Go:\n{go_stopped}"
    );

    // Debug and release Go stdout match exact independent expectation.
    // sum_{k=0..299} (2k + 1) = 300^2 = 90000; 90000 + (4 * 2) = 90008.
    let expected = "([1, 4, 9], 7, Some 6, Some 7, Some 8, 90008)\n";
    assert_eq!(run_emitted_go(&go_dbg), expected);
    assert_eq!(run_emitted_go(&go_rel), expected);
}
