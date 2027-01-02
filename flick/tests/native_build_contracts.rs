//! End-to-end native CLI contract tests covering:
//! - `#2550`: objects kept after an edit of a comment + body/signature invalidation
//! - `#1490`: independent link action cache vs per-CGU object hits
//! - `#671`: structural `[target.native]` `stubs`/`include`/`link`/`cflags`/`ldflags`
//!   and root-only raw flag refusal in dependencies (`FLICK-P058`)
//! - `#1314`: storage capability negotiation (`flick/native` ELF vs `wasm32` + `flick/wasm`)

#[path = "native_build_contracts/clean_builds.rs"]
mod clean_builds;
mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::{env, fs, process};

fn temp_dir(tag: &str) -> PathBuf {
    let dir = env::temp_dir().join(format!("flick-native-contracts-{tag}-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("temp dir");
    dir
}

fn has_llvm_tools() -> bool {
    ["opt", "llc", "clang"].iter().all(|tool| {
        Command::new(tool)
            .arg("--version")
            .output()
            .is_ok_and(|out| out.status.success())
    })
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn run_flick(dir: &Path, cache_dir: &Path, args: &[&str]) -> Output {
    let root = repo_root();
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .env("FLICK_STD_PATH", root.join("packages/std"))
        .env("FLICK_BACKENDS_PATH", root.join("backends"))
        .env("XDG_CACHE_HOME", cache_dir)
        .env(
            "FLICK_WASMTIME_CACHE_DIR",
            root.join("target/tmp/wasmtime-cache"),
        )
        .env_remove("NO_COLOR")
        .output()
        .expect("flick executes")
}

#[test]
fn raw_flags_in_dependency_refused_while_root_structural_stubs_and_flags_build_671() {
    let root = temp_dir("671");
    let cache = root.join("xdg");
    let dep = root.join("dep-bad");
    let app = root.join("app");
    fs::create_dir_all(dep.join("src/Dep")).expect("dep src");
    fs::create_dir_all(app.join("src/App")).expect("app src");
    fs::create_dir_all(app.join("include")).expect("include dir");
    fs::create_dir_all(app.join("csrc")).expect("csrc dir");

    // 1. Dependency declaring raw `cflags` must be refused with FLICK-P058 naming it.
    fs::write(
        dep.join("flick.toml"),
        "schema-version = 1\n[package]\nname = \"dep-bad\"\nversion = \"0.1.0\"\n[project]\nkind = \"lib\"\n[target.native]\ncflags = [\"-DFROM_DEP=1\"]\n",
    )
    .expect("dep manifest");
    fs::write(
        dep.join("src/Dep/Val.fl"),
        "module Dep.Val exposing (x)\nx : Int\nlet x = 1\n",
    )
    .expect("dep source");
    fs::write(
        app.join("flick.toml"),
        format!(
            "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n[dependencies]\ndep-bad = {{ path = \"{}\" }}\n",
            dep.display()
        ),
    )
    .expect("app manifest with bad dep");
    fs::write(
        app.join("src/App/Main.fl"),
        "module App.Main exposing (main)\nimport Dep.Val\nmain : Unit -> Unit\nlet main () = ignore Dep.Val.x\n",
    )
    .expect("app main");

    let check = run_flick(&app, &cache, &["check"]);
    assert!(
        !check.status.success(),
        "expected dependency raw cflags to fail"
    );
    let stderr = String::from_utf8_lossy(&check.stderr);
    assert!(
        stderr.contains("FLICK-P058") && stderr.contains("dep-bad") && stderr.contains("cflags"),
        "expected FLICK-P058 naming dep-bad and cflags, got:\n{stderr}"
    );

    if !has_llvm_tools() {
        let _ = fs::remove_dir_all(&root);
        return;
    }

    // 2. Root project structural `stubs`, `include`, `link`, and root-only `cflags`/`ldflags`.
    fs::write(app.join("include/helper.h"), "#define STUB_MAGIC 7\n").expect("header");
    fs::write(app.join("secret.h"), "#define SECRET 99\n").expect("undeclared header");
    fs::write(
        app.join("csrc/stub.c"),
        "#include \"helper.h\"\nint flick_test_stub_symbol(void) { return STUB_MAGIC + ROOT_FLAG; }\n",
    )
    .expect("stub");
    fs::write(
        app.join("flick.toml"),
        "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n[build]\ntarget = \"native\"\n[dependencies]\nstd = \"0.5.0\"\n[tools]\n\"flick/native\" = [\"opt\", \"llc\", \"clang\"]\n[target.native]\nstubs = [\"csrc/stub.c\"]\ninclude = [\"include\"]\nlink = [\"m\"]\ncflags = [\"-DROOT_FLAG=5\"]\nldflags = [\"-Wl,--as-needed\"]\n",
    )
    .expect("root manifest");
    fs::write(
        app.join("src/App/Main.fl"),
        "module App.Main exposing (main)\nimport Console\nimport Host\nmain : Unit ->{Host.Console} Unit\nlet main () = Console.log \"ok-671\"\n",
    )
    .expect("main");

    let build1 = run_flick(
        &app,
        &cache,
        &["build", "--target", "native", "--profile", "dev"],
    );
    assert!(
        build1.status.success(),
        "root structural stub build failed:\n{}",
        String::from_utf8_lossy(&build1.stderr)
    );
    let exe = app.join("dist/flick-main");
    let run1 = Command::new(&exe).output().expect("exe runs");
    assert!(run1.status.success());
    assert_eq!(String::from_utf8_lossy(&run1.stdout).trim(), "ok-671");

    // 3. Undeclared file cannot be included by stub step (strict isolation).
    fs::write(
        app.join("csrc/stub.c"),
        "#include \"../secret.h\"\nint flick_test_stub_symbol(void) { return SECRET; }\n",
    )
    .expect("bad stub");
    let build_bad = run_flick(
        &app,
        &cache,
        &["build", "--target", "native", "--profile", "dev"],
    );
    assert!(
        !build_bad.status.success(),
        "stub must not be able to read undeclared ../secret.h"
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end sequential edit fixture exercising comment reuse, leaf edit, and relink"
)]
fn comment_reuses_executable_while_leaf_edit_hits_caller_objects_and_misses_link_2550_1490() {
    if !has_llvm_tools() {
        return;
    }
    let root = temp_dir("2550-1490");
    let cache = root.join("xdg");
    fs::create_dir_all(root.join("src/App")).expect("src dir");
    fs::write(
        root.join("flick.toml"),
        "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n[build]\ntarget = \"native\"\n[dependencies]\nstd = \"0.5.0\"\n[tools]\n\"flick/native\" = [\"opt\", \"llc\", \"clang\"]\n",
    )
    .expect("manifest");
    let calc = root.join("src/App/Calc.fl");
    let caller = root.join("src/App/Caller.fl");
    let main = root.join("src/App/Main.fl");
    fs::write(
        &calc,
        "module App.Calc exposing (calculate)\ncalculate : Int -> Int\nlet calculate x = x * 2\n",
    )
    .expect("calc");
    fs::write(
        &caller,
        "module App.Caller exposing (run_calc)\nimport App.Calc\nrun_calc : Int -> Int\nlet run_calc n = App.Calc.calculate n + 1\n",
    )
    .expect("caller");
    fs::write(
        &main,
        "module App.Main exposing (main)\nimport App.Caller\nimport Console\nimport Host\nmain : Unit ->{Host.Console} Unit\nlet main () = Console.log (show (App.Caller.run_calc 20))\n",
    )
    .expect("main");

    let build1 = run_flick(
        &root,
        &cache,
        &["build", "--target", "native", "--profile", "dev"],
    );
    assert!(
        build1.status.success(),
        "initial build failed:\n{}",
        String::from_utf8_lossy(&build1.stderr)
    );
    let exe = root.join("dist/flick-main");
    assert_eq!(
        String::from_utf8_lossy(&Command::new(&exe).output().expect("run1").stdout).trim(),
        "41"
    );

    // 1. Trailing comment edit (#2550): every step gives what it gave
    fs::write(
        &calc,
        "module App.Calc exposing (calculate)\ncalculate : Int -> Int\nlet calculate x = x * 2\n// trailing comment only\n",
    )
    .expect("comment edit");
    let comment_build = run_flick(
        &root,
        &cache,
        &[
            "build",
            "--target",
            "native",
            "--profile",
            "dev",
            "--timings",
        ],
    );
    assert!(
        comment_build.status.success(),
        "comment build failed:\n{}",
        String::from_utf8_lossy(&comment_build.stderr)
    );
    let comment_stderr = String::from_utf8_lossy(&comment_build.stderr);
    assert!(
        comment_stderr.contains("step cache object hits")
            && !comment_stderr.contains("step cache object misses")
            && !comment_stderr.contains("step cache link misses"),
        "a trailing comment rebuilds no object and links nothing:\n{comment_stderr}"
    );
    assert_eq!(
        String::from_utf8_lossy(&Command::new(&exe).output().expect("run comment").stdout).trim(),
        "41"
    );

    // 2. Leaf body edit (#2550 & #1490): unchanged caller objects hit step cache, link misses,
    // and the new executable runs the updated multiplier.
    fs::write(
        &calc,
        "module App.Calc exposing (calculate)\ncalculate : Int -> Int\nlet calculate x = x * 3\n",
    )
    .expect("body edit");
    let body_build = run_flick(
        &root,
        &cache,
        &[
            "build",
            "--target",
            "native",
            "--profile",
            "dev",
            "--timings",
        ],
    );
    assert!(
        body_build.status.success(),
        "body edit build failed:\n{}",
        String::from_utf8_lossy(&body_build.stderr)
    );
    let body_stderr = String::from_utf8_lossy(&body_build.stderr);
    assert!(
        body_stderr.contains("step cache object hits")
            && body_stderr.contains("step cache link misses"),
        "expected unchanged object hits and a link miss on leaf body edit:\n{body_stderr}"
    );
    assert_eq!(
        String::from_utf8_lossy(&Command::new(&exe).output().expect("run body").stdout).trim(),
        "61"
    );

    // 3. Changing linker flags invalidates link action while keeping objects cached (#1490).
    fs::write(
        root.join("flick.toml"),
        "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n[build]\ntarget = \"native\"\n[dependencies]\nstd = \"0.5.0\"\n[tools]\n\"flick/native\" = [\"opt\", \"llc\", \"clang\"]\n[target.native]\nldflags = [\"-Wl,--as-needed\"]\n",
    )
    .expect("ldflags edit");
    let relink_build = run_flick(
        &root,
        &cache,
        &[
            "build",
            "--target",
            "native",
            "--profile",
            "dev",
            "--timings",
        ],
    );
    assert!(
        relink_build.status.success(),
        "relink build failed:\n{}",
        String::from_utf8_lossy(&relink_build.stderr)
    );
    let relink_stderr = String::from_utf8_lossy(&relink_build.stderr);
    assert!(
        relink_stderr.contains("step cache object hits")
            && !relink_stderr.contains("step cache object misses")
            && relink_stderr.contains("step cache link misses"),
        "expected 100% object hits and a fresh link miss on ldflags change:\n{relink_stderr}"
    );
    assert_eq!(
        String::from_utf8_lossy(&Command::new(&exe).output().expect("run relink").stdout).trim(),
        "61"
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn storage_capability_negotiation_rejects_atomics_on_wasm32_and_wasm_before_publication_1314() {
    let root = temp_dir("1314");
    let cache = root.join("xdg");
    fs::create_dir_all(root.join("src/App")).expect("src dir");
    fs::write(
        root.join("flick.toml"),
        "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n[dependencies]\nstd = \"0.5.0\"\n[tools]\n\"flick/native\" = [\"opt\", \"llc\", \"clang\", \"wasm-ld\"]\n",
    )
    .expect("manifest");
    fs::write(
        root.join("src/App/Main.fl"),
        "module App.Main exposing (main)\nimport Atomic\nimport Record\ntype alias Counter = { atomic value : Int }\nmain : Unit ->{State} Unit\nlet main () =\n  let counter : Counter = { value = 0 }\n  ignore (Atomic.fetch_add_field (Record.label : Record.Label \"value\") 1 counter)\n",
    )
    .expect("atomic main");

    // 1. `flick/native` targeting `wasm32` declines `storage.atomic` before writing any output.
    let wasm32_build = run_flick(
        &root,
        &cache,
        &[
            "build",
            "--target",
            "native",
            "--triple",
            "wasm32-unknown-unknown",
            "--ir-only",
        ],
    );
    assert!(
        !wasm32_build.status.success(),
        "native wasm32 must decline storage.atomic"
    );
    assert!(
        !root.join("dist").exists(),
        "declined wasm32 build must not publish artifacts"
    );
    let wasm32_err = String::from_utf8_lossy(&wasm32_build.stderr);
    assert!(
        wasm32_err.contains("storage.atomic") || wasm32_err.contains("FLICK-P012"),
        "expected storage.atomic / FLICK-P012 refusal on native wasm32, got:\n{wasm32_err}"
    );

    // 2. `flick/wasm` declines `storage.atomic` before output publication as well.
    let wasm_build = run_flick(&root, &cache, &["build", "--target", "wasm"]);
    assert!(
        !wasm_build.status.success(),
        "flick/wasm must decline storage.atomic"
    );
    assert!(
        !root.join("dist").exists(),
        "declined flick/wasm build must not publish artifacts"
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn derived_schema_fln_and_json_round_trip_unboxed_option_fields_without_layout_mismatch() {
    let root = temp_dir("schema-opt-layout");
    let cache = root.join("xdg");
    fs::create_dir_all(root.join("src/App")).expect("src dir");
    fs::write(
        root.join("flick.toml"),
        "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n[build]\ntarget = \"native\"\n[dependencies]\nstd = \"0.5.0\"\n[tools]\n\"flick/native\" = [\"opt\", \"llc\", \"clang\"]\n",
    )
    .expect("manifest");
    fs::write(
        root.join("src/App/Main.fl"),
        r#"module App.Main exposing (main)
import Codec
import Console
import Fln.Codec
import Host
import Json
import List

type alias Item = { id : Int; name : String; tags : List String; price : Float; active : Bool; note : Option String } deriving Schema
type alias Small = { label : String; note : Option String } deriving Schema

main : Unit ->{Host.Console} Unit
let main () =
  let items = [
    { id = 1; name = "a"; tags = ["x"]; price = 1.5; active = true; note = Some "hi" },
    { id = 2; name = "b"; tags = []; price = 2.0; active = false; note = None }
  ]
  let smalls = [{ label = "s1"; note = Some "ok" }, { label = "s2"; note = None }]
  let fln_ok = match Fln.Codec.encode (Schema.list Item.schema) items with
    | Ok txt -> match Fln.Codec.decode (Schema.list Item.schema) txt with
      | Ok back -> List.length back
      | Err _ -> -1
    | Err _ -> -2
  let wire = Codec.json (Schema.list Small.schema)
  let json_ok = match Codec.encode_result wire smalls with
    | Ok js -> match Json.parse (Json.stringify js) with
      | Ok parsed -> match Codec.decode_result wire parsed with
        | Ok back -> List.length back
        | Err _ -> -3
      | Err _ -> -4
    | Err _ -> -5
  Console.log (show fln_ok ++ ":" ++ show json_ok)
"#,
    )
    .expect("main");

    // Always verify IR emission uses unboxed %flick_agg_ for Option String inside FLN encoder.
    let ir_build = run_flick(
        &root,
        &cache,
        &[
            "build",
            "--target",
            "native",
            "--profile",
            "dev",
            "--ir-only",
        ],
    );
    assert!(
        ir_build.status.success(),
        "ir-only build failed:\n{}",
        String::from_utf8_lossy(&ir_build.stderr)
    );
    let main_ll = fs::read_to_string(root.join("dist/cgu_00_app_main.ll")).expect("read main ll");
    assert!(
        main_ll.contains("__flick_fln_enc_"),
        "expected specialized FLN encoder in cgu_00_app_main.ll"
    );

    if has_llvm_tools() {
        let exe_build = run_flick(
            &root,
            &cache,
            &["build", "--target", "native", "--profile", "dev"],
        );
        assert!(
            exe_build.status.success(),
            "native build failed:\n{}",
            String::from_utf8_lossy(&exe_build.stderr)
        );
        let run = Command::new(root.join("dist/flick-main"))
            .output()
            .expect("run exe");
        assert!(
            run.status.success(),
            "exe crashed with {:?}:\n{}",
            run.status.code(),
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "2:2");
    }

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn custom_entry_http_router_and_pipe_stream_fold_compile_and_fuse() {
    let root = temp_dir("entry-router-stream");
    let cache = root.join("xdg");
    let http_pkg = repo_root().join("packages/http");
    fs::create_dir_all(root.join("src/App")).expect("src dir");
    fs::write(
        root.join("flick.toml"),
        format!(
            "schema-version = 1\n[project]\nkind = \"app\"\nentries = {{ server = \"App.Main\" }}\n[build]\ntarget = \"native\"\n[dependencies]\nstd = \"0.5.0\"\nhttp = {{ path = \"{}\" }}\n[tools]\n\"flick/native\" = [\"opt\", \"llc\", \"clang\"]\n",
            http_pkg.display()
        ),
    )
    .expect("manifest");
    fs::write(
        root.join("src/App/Main.fl"),
        r#"module App.Main exposing (main)
import Console
import Host
import Http.Method
import Http.Router
import Http.ServerRequest exposing (ServerRequest)
import Http.ServerResponse exposing (ServerResponse)
import Stream

ping : ServerRequest -> ServerResponse
let ping _ = Http.ServerResponse.text "ok" Http.ServerResponse.defaults

main : Unit ->{Alloc, Host.Console, Async} Unit
let main () =
  let _app = Http.Router.router Http.Router.config [Http.Router.route (Some Http.Method.GET) "/ping" ping]
  let total =
    Stream.range 1 100
    |> Stream.map (* 2)
    |> Stream.filter (fun x -> x % 3 == 0)
    |> Stream.run_fold 0 (+)
  Console.log (show total)
"#,
    )
    .expect("main");

    let ir_build = run_flick(
        &root,
        &cache,
        &[
            "build",
            "--target",
            "native",
            "--profile",
            "dev",
            "--ir-only",
        ],
    );
    assert!(
        ir_build.status.success(),
        "ir-only build failed:\n{}",
        String::from_utf8_lossy(&ir_build.stderr)
    );
    let main_ll = fs::read_to_string(root.join("dist/cgu_00_app_main.ll")).expect("read main ll");
    assert!(
        !main_ll.contains("call ptr @flick_par_stream_range("),
        "expected |> Stream.range |> Stream.map |> Stream.filter |> Stream.run_fold to fuse"
    );

    if has_llvm_tools() {
        let exe_build = run_flick(
            &root,
            &cache,
            &["build", "--target", "native", "--profile", "dev"],
        );
        assert!(
            exe_build.status.success(),
            "native build failed:\n{}",
            String::from_utf8_lossy(&exe_build.stderr)
        );
        let run = Command::new(root.join("dist/flick-server"))
            .output()
            .expect("run exe");
        assert!(
            run.status.success(),
            "exe failed:\n{}",
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "3366");
    }

    let _ = fs::remove_dir_all(&root);
}
