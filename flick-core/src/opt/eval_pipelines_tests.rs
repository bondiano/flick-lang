//! End-to-end JS and Go release optimizer tests for known callbacks and short
//! pure collection pipelines (#808).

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
use crate::ir::lang_items;
use crate::project::{self, Host};
use crate::source::{FileId, SourceMap};
use flick_backend_support::opt::eval::{
    ListCombinator, NativePrimitive, PrimitiveEval, ReviewedPrimitives,
};
use flick_backend_support::{EffectBridge, Known};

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
    let dir = env::temp_dir().join(format!("flick-eval-pipe-{}-{id}", process::id()));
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

#[test]
fn reviewed_list_combinators_match_js_and_go_contracts() {
    use crate::build::builtin_modules;
    use crate::build::go::bindings;

    let table = lang_items();
    let known = Known::of(&table);
    let builtins = builtin_modules();
    let expected = [
        ("List", "map", NativePrimitive::ListMap, ListCombinator::Map),
        (
            "List.Core",
            "map_indexed",
            NativePrimitive::ListMapIndexed,
            ListCombinator::MapIndexed,
        ),
        (
            "List.Core",
            "filter",
            NativePrimitive::ListFilter,
            ListCombinator::Filter,
        ),
        (
            "List.Core",
            "filter_map",
            NativePrimitive::ListFilterMap,
            ListCombinator::FilterMap,
        ),
        (
            "List.Core",
            "flat_map",
            NativePrimitive::ListFlatMap,
            ListCombinator::FlatMap,
        ),
        (
            "List.Core",
            "fold_left",
            NativePrimitive::ListFoldLeft,
            ListCombinator::FoldLeft,
        ),
        (
            "List.Core",
            "fold_right",
            NativePrimitive::ListFoldRight,
            ListCombinator::FoldRight,
        ),
        (
            "List.Core",
            "any",
            NativePrimitive::ListAny,
            ListCombinator::Any,
        ),
        (
            "List.Core",
            "all",
            NativePrimitive::ListAll,
            ListCombinator::All,
        ),
    ];

    let js_prims = ReviewedPrimitives::for_js(
        builtins,
        &|_| true,
        &known,
        true,
        EffectBridge::Absent,
        &|_, _| None,
    );
    let go_bindings = bindings();
    let go_prims = ReviewedPrimitives::build(builtins, &|_| true, &known, &|m, f, p| {
        go_bindings.allows_primitive(m, f, p)
    });

    for (label, prims) in [("JS", &js_prims), ("Go", &go_prims)] {
        for &(module, name, want_prim, want_comb) in &expected {
            assert_eq!(
                prims.lookup(module, name),
                Some(want_prim),
                "{label}: {module}.{name} lookup failed"
            );
            assert_eq!(
                prims.arity(module, name, &known),
                Some(want_prim.arity()),
                "{label}: {module}.{name} arity failed"
            );
            assert_eq!(
                prims.list_combinator(module, name, &known),
                Some(want_comb),
                "{label}: {module}.{name} list_combinator failed"
            );
        }
    }
}

#[test]
fn pipes_tour_fixture_reduces_to_27_on_js_and_go() {
    let pipes_src = include_str!("../../../docs/tour/basics/pipes.fl")
        .replace("import Platform\n", "import Platform\nimport List\n");
    let (js_rel, go_rel) =
        build_project("Main", "src/Main.fl", &[("src/Main.fl", &pipes_src)], true);
    let (_, go_dbg) = build_project("Main", "src/Main.fl", &[("src/Main.fl", &pipes_src)], false);
    let main_js = find_artifact(&js_rel, "Main.js");
    let main_go = find_artifact(&go_rel, "m_Main.go");
    for (label, code) in [("JS", main_js), ("Go", main_go)] {
        assert!(
            code.contains("\"15\""),
            "{label} missing folded 15:\n{code}"
        );
        assert!(
            code.contains("\"27\""),
            "{label} missing folded 27:\n{code}"
        );
        assert!(
            !code.contains("listMap") && !code.contains("listFilter") && !code.contains("listFold"),
            "{label} should eliminate short static list pipeline:\n{code}"
        );
    }
    let want = "15\n27\n";
    assert_eq!(run_emitted_go(&go_dbg), want);
    assert_eq!(run_emitted_go(&go_rel), want);
}

const PIPELINES_SEMANTICS_SRC: &str = r"module App.Main exposing (main)

import Duration
import Effect
import Host
import List
import Option
import Platform
import Result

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

short_any : Bool
let short_any = List.any (if _1 == 2 then true else if _1 == 3 then (1 / 0) == 0 else false) [1, 2, 3]

short_all : Bool
let short_all = List.all (if _1 == 2 then false else if _1 == 3 then (1 / 0) == 0 else true) [1, 2, 3]

opt_chain : Option Int
let opt_chain = Some 4 |> Option.map (* 3) |> Option.bind (fun n -> Some (n + 1))

dyn_opt_map : Option Int -> Option Int
let dyn_opt_map = Option.map (+ 1) _

make_empty_cb : List String -> (Int -> Int)
let make_empty_cb args =
  match args with
  | [] -> (+ 1)
  | _ -> (+ 2)

pure_arg_in_task : Unit ->{Host.Console, Async} Unit
let pure_arg_in_task () =
  let folded_ms = List.sum (List.filter (> 0.0) (List.map (* 2.0) [-1.0, 1.0]))
  let t = task {
    Effect.sleep (Result.with_default Duration.zero (Duration.millis folded_ms))
    show folded_ms
  }
  Platform.stdout_line (await t)

main : Unit ->{Host.Console, Host.Arguments, Async} Unit
let main () =
  let squares = List.map (_ ()) counters
  let dynamic_cb = if List.is_empty (Platform.args ()) then (+ 10) else (+ 20)
  let with_dyn_cb = List.map dynamic_cb [1, 2]
  let empty_cb_eval = List.map (make_empty_cb (Platform.args ())) []
  let big_sum = List.fold_left (+) 0 (List.range 0 1000)
  Platform.stdout_line (show squares)
  Platform.stdout_line (show (kept_after_mutation 7))
  Platform.stdout_line (show short_any)
  Platform.stdout_line (show short_all)
  Platform.stdout_line (show opt_chain)
  Platform.stdout_line (show (dyn_opt_map (if List.is_empty (Platform.args ()) then Some 5 else None)))
  Platform.stdout_line (show with_dyn_cb)
  Platform.stdout_line (show empty_cb_eval)
  Platform.stdout_line (show big_sum)
  pure_arg_in_task ()
";

#[test]
fn callbacks_counters_keep_mutation_short_circuit_and_budget_safety() {
    let (js_rel, go_rel) = build_project(
        "App.Main",
        "src/App/Main.fl",
        &[("src/App/Main.fl", PIPELINES_SEMANTICS_SRC)],
        true,
    );
    let (_, go_dbg) = build_project(
        "App.Main",
        "src/App/Main.fl",
        &[("src/App/Main.fl", PIPELINES_SEMANTICS_SRC)],
        false,
    );
    let main_js = find_artifact(&js_rel, "App/Main.js");
    let main_go = find_artifact(&go_rel, "m_App_Main.go");

    // Distinct closures in `counters` fold `List.map (fun f -> f ()) counters` to `[1, 4, 9]`.
    assert!(
        main_js.contains("\"[1, 4, 9]\"") && main_go.contains("\"[1, 4, 9]\""),
        "counters did not fold to [1, 4, 9]:\nJS:\n{main_js}\nGo:\n{main_go}"
    );
    // Short-circuiting `List.any` / `List.all` fold without evaluating the trapping 3rd element.
    assert!(
        main_js.contains("\"true\"") && main_go.contains("\"true\""),
        "short_any did not fold:\nJS:\n{main_js}\nGo:\n{main_go}"
    );
    assert!(
        main_js.contains("\"false\"") && main_go.contains("\"false\""),
        "short_all did not fold:\nJS:\n{main_js}\nGo:\n{main_go}"
    );
    // Known `Option.map` + `Option.bind` fold to `Some 13`.
    assert!(
        main_js.contains("\"Some 13\"") && main_go.contains("\"Some 13\""),
        "opt_chain did not fold:\nJS:\n{main_js}\nGo:\n{main_go}"
    );
    // Empty-list callback producer depending on `Platform.args ()` must still be evaluated.
    assert!(
        main_js.contains("make_empty_cb") && main_go.contains("make_empty_cb"),
        "empty-list callback expression was wrongly dropped:\nJS:\n{main_js}\nGo:\n{main_go}"
    );
    // Pure argument inside effectful `task` folds `folded_ms` to `2` without running `sleep`.
    assert!(
        main_js.contains("\"2\"") && main_go.contains("\"2\""),
        "pure argument inside effectful task did not fold:\nJS:\n{main_js}\nGo:\n{main_go}"
    );
    assert!(
        main_js.contains("sleep") && main_go.contains("F_Effect_Core__sleep"),
        "effectful sleep must remain in task:\nJS:\n{main_js}\nGo:\n{main_go}"
    );
    // Dynamic `Option.map (fun x -> x + 1)` keeps its existing allocation win (no $m_Option.map).
    assert!(
        !main_js.contains("$m_Option.map"),
        "dynamic Option.map regressed:\n{main_js}"
    );

    let want = "\
[1, 4, 9]
7
true
false
Some 13
Some 6
[11, 12]
[]
499500
2
";
    assert_eq!(run_emitted_go(&go_dbg), want);
    assert_eq!(run_emitted_go(&go_rel), want);
}
