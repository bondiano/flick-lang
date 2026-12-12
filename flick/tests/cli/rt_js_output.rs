//! E2E checks for JS release output on Flick's own runtime (`--runtime rt`):
//! subpath imports and built-in pruning (#1079), release-optimized built-ins
//! and constrained workers (#1069, #1071), zero-adapter emission for rt streams
//! and Node services (#1081, #1082, #1084), and debug/release callback parity
//! (#1070). Ignored by default: part of `just e2e`, needs Node and `pnpm install`.

use crate::common;
use crate::rt_stages::{build, run};

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use common::{APP, flick_in, project};

fn collect_js_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_js_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("js") {
            out.push(path);
        }
    }
}

const MODULE_COUNT_HOOK: &str = r#"
import { registerHooks } from "node:module";
const loaded = [];
registerHooks({
  load(url, ctx, next) {
    loaded.push(url);
    return next(url, ctx);
  }
});
process.on("beforeExit", () => {
  const rt = loaded.filter(u => u.includes("/runtime/dist/")).length;
  const adapter = loaded.filter(u => u.includes("/packages/effect-ts/")).length;
  const effect = loaded.filter(u => u.includes("/node_modules/effect/")).length;
  const barrel = loaded.filter(u => u.endsWith("/runtime/dist/rt/index.js")).length;
  console.error(JSON.stringify({ total: loaded.length, rt, adapter, effect, barrel }));
});
"#;

fn check_rt_subpath_bench(repo: &Path, root: &Path, name: &str, max_total: Option<u64>) {
    let out = root.join(name);
    let source = repo.join(format!("tools/bench/{name}.fl"));
    let built = flick_in(
        repo,
        &[
            "build",
            source.to_str().expect("utf8 path"),
            "--target",
            "js",
            "--runtime",
            "rt",
            "--profile",
            "release",
            "--out-dir",
            out.to_str().expect("utf8 path"),
        ],
    );
    assert!(built.status.success(), "{name}: {built:?}");

    let mut js_files = Vec::new();
    collect_js_files(&out, &mut js_files);
    for file in &js_files {
        let text = fs::read_to_string(file).expect("read js");
        assert!(
            !text.contains("\"@flick-lang/runtime/rt\""),
            "{} still imports the rt barrel",
            file.display()
        );
    }

    let entry = out.join("flick-main.js");
    let script = format!(
        "{MODULE_COUNT_HOOK}\nawait import({});",
        serde_json::to_string(entry.to_str().expect("entry")).expect("json")
    );
    let output = Command::new("node")
        .args(["--input-type=module", "-e", &script])
        .output()
        .expect("run node");
    assert!(
        output.status.success(),
        "{name} failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    let counts: serde_json::Value =
        serde_json::from_str(stderr.trim().lines().last().expect("counts line"))
            .expect("counts json");
    assert_eq!(counts["barrel"], 0, "{name}: {counts}");
    assert_eq!(counts["adapter"], 0, "{name}: {counts}");
    assert_eq!(counts["effect"], 0, "{name}: {counts}");
    if let Some(limit) = max_total {
        assert!(
            counts["total"].as_u64().expect("total") <= limit,
            "{name} loaded too many modules: {counts}"
        );
    }
}

#[test]
#[ignore = "needs Node and pnpm install"]
fn rt_subpath_imports_and_builtin_pruning_skip_barrel_and_unused_adapter() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("repo root");
    let root = repo.join("target/test-rt-1079");
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).expect("temp dir");

    for (name, max_total) in [("startup", Some(35u64)), ("json", None), ("bytesize", None)] {
        check_rt_subpath_bench(repo, &root, name, max_total);
    }

    // `--declarations` keeps every built-in module whole.
    let decl_out = root.join("decl");
    let source = repo.join("tools/bench/startup.fl");
    let built = flick_in(
        repo,
        &[
            "build",
            source.to_str().expect("utf8 path"),
            "--target",
            "js",
            "--runtime",
            "rt",
            "--declarations",
            "--out-dir",
            decl_out.to_str().expect("utf8 path"),
        ],
    );
    assert!(built.status.success(), "declarations: {built:?}");
    let option_js = fs::read_to_string(decl_out.join("_flick/Option.js")).expect("whole Option.js");
    assert!(
        option_js.contains("export const is_none") && option_js.contains("export const as_void"),
        "expected whole Option.js under --declarations"
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
#[ignore = "needs Node and pnpm install"]
fn release_optimizes_reached_builtins_and_keeps_workers_and_direct_methods() {
    let app = project(
        "rt_stages/opt_builtins_1069",
        &[
            ("flick.toml", APP),
            (
                "src/App/Main.fl",
                "module App.Main exposing (main, keep_as, keep_max, check_contains, call_max)\n\nimport Host\nimport Platform\n\
                 keep_as : a -> Option b -> Option a\n\
                 let keep_as = Option.as_\n\
                 keep_max : Ord a => List a -> Option a\n\
                 let keep_max = List.maximum\n\
                 check_contains : Eq a => a -> Option a -> Bool\n\
                 let check_contains v x = Option.contains v x\n\
                 call_max : Ord a => List a -> Option a\n\
                 let call_max xs = List.maximum xs\n\
                 main : Unit ->{Host.Console; AppError} Unit\n\
                 let main () =\n\
                 \x20 Platform.stdout_line (show (keep_as 11 (Some 1)) ++ \" \" ++ show (call_max [1, 3, 2]) ++ \" \" ++ show (check_contains 17 (Some 17)))\n",
            ),
        ],
    );
    build(&app, &["--runtime", "rt", "--profile", "release"]);
    let option_js = fs::read_to_string(app.join("dist/_flick/Option.js")).expect("Option.js");
    let as_start = option_js.find("export const as_$2").expect("as_$2 export");
    let as_slice = &option_js[as_start..(as_start + 220).min(option_js.len())];
    assert!(
        !as_slice.contains("map$2"),
        "Option.as_$2 should inline map$2 without a closure: {as_slice}"
    );
    assert!(
        option_js.contains("export const contains$3"),
        "Option.js should export constrained worker contains$3: {option_js}"
    );

    let list_js = fs::read_to_string(app.join("dist/_flick/List/Core.js")).expect("List/Core.js");
    let max_start = list_js
        .find("export const maximum")
        .expect("maximum export");
    let max_slice = &list_js[max_start..(max_start + 400).min(list_js.len())];
    assert!(
        !max_slice.contains("fold_left(")
            && (max_slice.contains("fold_left$3(") || max_slice.contains("for (let ")),
        "List.Core.maximum should lower fold_left via worker or inline loop: {max_slice}"
    );

    let main_js = fs::read_to_string(app.join("dist/App/Main.js")).expect("Main.js");
    assert!(
        main_js.contains("$i_Show_Option_a_") && main_js.contains("$show"),
        "Main.js should reference direct Show (Option a) method: {main_js}"
    );
    assert!(
        main_js.contains("contains$3("),
        "Main.js should call constrained built-in worker contains$3: {main_js}"
    );
    assert!(
        main_js.contains("maximum$2("),
        "Main.js should call imported built-in worker maximum$2: {main_js}"
    );
    assert_eq!(run(&app), "Some 11 Some 3 true\n");
}

#[test]
#[ignore = "needs Node and pnpm install"]
fn rt_streams_and_node_services_emit_zero_effect_adapter_imports() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("repo root");
    let root = repo.join("target/test-rt-no-adapter");
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).expect("temp dir");

    let cases = [
        "tests/run/stdlib/effect/stream_core.fl",
        "tests/run/stdlib/effect/stream_errors.fl",
        "tests/run/stdlib/effect/stream_sink.fl",
        "tests/run/stdlib/effect/stream_transform.fl",
        "tests/run/stdlib/effect/stream_web.fl",
        "tests/run/stdlib/effect/channel_core.fl",
        "tests/run/stdlib/effect/channel_schema.fl",
        "tests/run/stdlib/effect/channel_transform.fl",
        "tests/run/stdlib/effect/channel_web.fl",
        "tests/run/stdlib/effect/sink_more.fl",
        "tests/run/stdlib/http/shutdown_stream.fl",
        "tests/run/stdlib/server/streamed.fl",
        "tests/run/ui/stream.fl",
        "tests/run/stdlib/effect/filesystem.fl",
        "tests/run/stdlib/effect/filesystem_node.fl",
        "tests/run/stdlib/effect/platform.fl",
        "tests/run/stdlib/process/child_process.fl",
        "tests/run/stdlib/process/wait_large_output.fl",
    ];

    let run_manifest = repo.join("tests/run/flick.toml");
    let check_zero_adapter = |cwd: &Path, src: &Path, label: &str, out_base: &Path| {
        for profile in ["debug", "release"] {
            let out = out_base.with_extension(profile);
            let built = flick_in(
                cwd,
                &[
                    "build",
                    "--project",
                    run_manifest.to_str().expect("utf8 path"),
                    src.to_str().expect("utf8 path"),
                    "--target",
                    "js",
                    "--runtime",
                    "rt",
                    "--profile",
                    profile,
                    "--out-dir",
                    out.to_str().expect("utf8 path"),
                ],
            );
            assert!(built.status.success(), "{label} ({profile}): {built:?}");
            let mut js_files = Vec::new();
            collect_js_files(&out, &mut js_files);
            for file in &js_files {
                let text = fs::read_to_string(file).expect("read js");
                assert!(
                    !text.contains("@flick-lang/effect-ts"),
                    "{label} ({profile}) emitted @flick-lang/effect-ts import in {}",
                    file.display()
                );
            }
        }
    };

    for (idx, rel) in cases.iter().enumerate() {
        check_zero_adapter(
            repo,
            &repo.join(rel),
            rel,
            &root.join(format!("case_{idx}")),
        );
    }

    // `client.fl` uses `Redacted.make`, which stays on `@flick-lang/runtime/rt/redacted`
    // in a project that does not declare `@flick-lang/effect-ts`.
    let client_src =
        fs::read_to_string(repo.join("tests/run/stdlib/http/client.fl")).expect("read client.fl");
    let client_app = project(
        "rt_stages/client_no_adapter",
        &[
            ("flick.toml", APP),
            ("package.json", r#"{"type":"module"}"#),
            ("src/App/Main.fl", &client_src),
        ],
    );
    for profile in ["debug", "release"] {
        build(&client_app, &["--runtime", "rt", "--profile", profile]);
        let mut js_files = Vec::new();
        collect_js_files(&client_app.join("dist"), &mut js_files);
        for file in &js_files {
            let text = fs::read_to_string(file).expect("read js");
            assert!(
                !text.contains("@flick-lang/effect-ts"),
                "client.fl project ({profile}) emitted @flick-lang/effect-ts import in {}",
                file.display()
            );
        }
    }

    let _ = fs::remove_dir_all(&root);
}

#[test]
#[ignore = "needs Node and pnpm install"]
fn rt_callbacks_match_between_debug_and_release_across_curried_and_uncurried_forms() {
    let app = project(
        "rt_stages/callbacks_1070",
        &[
            ("flick.toml", APP),
            (
                "src/App/Main.fl",
                "module App.Main exposing (main)\n\nimport Host\nimport Platform\n\
                 combine_with : Int -> Int -> Int -> Int\n\
                 let combine_with k acc x = acc + x + k\n\
                 by_var : (Int -> Int -> Int) -> List Int -> Int\n\
                 let by_var f xs = List.fold_left f 0 xs\n\
                 staged : List Int -> Int\n\
                 let staged xs =\n\
                 \x20 let step = fun acc ->\n\
                 \x20   let k = acc * 2 + 1\n\
                 \x20   fun x -> k + x\n\
                 \x20 List.fold_left step 0 xs\n\
                 main : Unit ->{Host.Console; AppError} Unit\n\
                 let main () =\n\
                 \x20 let xs = [1, 2, 3, 4]\n\
                 \x20 let a = List.fold_left (fun acc x -> acc * 2 + x) 0 xs\n\
                 \x20 let b = by_var (fun acc x -> acc * 3 + x) xs\n\
                 \x20 let c = List.fold_left (combine_with 5) 0 xs\n\
                 \x20 let d = staged xs\n\
                 \x20 let e = List.zip_with [10, 20, 30, 40] (fun x y -> x + y * 2) xs\n\
                 \x20 Platform.stdout_line (show (a, b, c, d, e))\n",
            ),
        ],
    );
    build(&app, &["--runtime", "rt", "--profile", "debug"]);
    let debug_out = run(&app);
    build(&app, &["--runtime", "rt", "--profile", "release"]);
    let release_out = run(&app);
    assert_eq!(debug_out, release_out);
    assert_eq!(release_out, "(26, 58, 30, 41, [21, 42, 63, 84])\n");
}
