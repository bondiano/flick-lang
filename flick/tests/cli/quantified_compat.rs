//! Fresh-process CLI, `.iface` artifact, incremental cache, and cross-target
//! execution compatibility tests for quantified superclasses (issue #1984).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use flick_core::iface;

use crate::common::{self, project};

const APP_MANIFEST: &str = concat!(
    "schema-version = 1

[project]
kind = \"app\"
entry = \"App.Main\"

[tools]
\"flick/go\" = [\"go\"]
",
    crate::std_without_prelude!()
);

const LIB_MANIFEST: &str = concat!(
    "schema-version = 1

[project]
kind = \"lib\"
",
    crate::std_without_prelude!()
);

const TRANS_SRC: &str = "\
module App.Trans exposing (MonadTrans(..), AddT(..), run_add, ask_add)

/// Quantified monad transformer.
class (forall m. Monad m => Monad (t m)) => MonadTrans (t : (Type -> Type) -> Type -> Type) =
  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c

type AddT m a = AddT (Int -> m a)

run_add : (AddT m a)^c -> Int -> (m a)^c
let run_add (AddT f) n = f n

ask_add : Applicative m => AddT m Int
let ask_add = AddT pure

instance Functor m => Functor (AddT m) =
  let map f (AddT g) = AddT (fun n -> map f (g n))

instance Applicative m => Applicative (AddT m) =
  let pure x = AddT (fun _ -> pure x)
  let map2 f (AddT ga) (AddT gb) = AddT (fun n -> map2 f (ga n) (gb n))

instance Monad m => Monad (AddT m) =
  let flat_map f (AddT g) = AddT (fun n -> flat_map (fun a -> run_add (f a) n) (g n))

instance MonadTrans AddT =
  let lift ma = AddT (fun _ -> ma)
";

const USE_SRC: &str = "\
module App.Use exposing (lifted_add, run_it)
import App.Trans exposing (MonadTrans(..), run_add, ask_add)

lifted_add : (MonadTrans t, Monad m) => Int -> (m Int)^c -> (t m Int)^c
let lifted_add delta ma = map (+ delta) (lift ma)

run_it : Int -> Option Int
let run_it x = run_add (run_add (lifted_add 7 ask_add) 10) x
";

const MAIN_SRC: &str = "\
module App.Main exposing (main)

import App.Trans exposing (MonadTrans(..), run_add, ask_add)
import Host
import Platform

lifted_add : (MonadTrans t, MonadTrans u, Monad m) => Int -> (m Int)^c -> (t (u m) Int)^c
let lifted_add delta ma = map (+ delta) (lift (lift ma))

lifted_once : (MonadTrans t, Monad m) => Int -> (m Int)^c -> (t m Int)^c
let lifted_once delta ma = map (+ delta) (lift ma)

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let a = run_add (run_add (lifted_add 5 (Some 10)) 1) 2
  let b = run_add (run_add (lifted_once 7 ask_add) 10) 20
  match (a, b) with
  | (Some x, Some y) -> Platform.stdout_line (show (x + y))
  | _ -> Platform.stdout_line \"none\"
";

fn run_flick(root: &Path, cache_dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(root.join("app"))
        .env("XDG_CACHE_HOME", cache_dir)
        .env("NO_COLOR", "1")
        .output()
        .expect("flick runs");
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn cache_reasons(root: &Path, cache_dir: &Path) -> (Option<i32>, Vec<String>, String) {
    let (code, stdout, stderr) = run_flick(
        root,
        cache_dir,
        &["--timings", "check", "--diagnostics", "json"],
    );
    let combined = format!("{stdout}{stderr}");
    let timings = combined
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .find(|event| event["type"] == "timings")
        .unwrap_or_else(|| panic!("missing timings JSON event:\n{combined}"));
    let reasons = timings["module-cache"]
        .as_array()
        .expect("module-cache array")
        .iter()
        .map(|entry| {
            format!(
                "{}: {}",
                entry["module"].as_str().unwrap_or(""),
                entry["reason"].as_str().unwrap_or("")
            )
        })
        .collect();
    (code, reasons, combined)
}

fn quant_app(name: &str) -> PathBuf {
    project(
        name,
        &[
            ("app/flick.toml", APP_MANIFEST),
            ("app/src/App/Trans.fl", TRANS_SRC),
            ("app/src/App/Main.fl", MAIN_SRC),
        ],
    )
}

#[test]
fn quantified_superclass_cli_check_timings_and_corrupt_store_recovery() {
    let root = quant_app("quant-compat-cli-check");
    let warm_cache = root.join("cache-warm");
    let trans = root.join("app/src/App/Trans.fl");

    // Cold run checks both modules.
    let (code, reasons, out) = cache_reasons(&root, &warm_cache);
    assert_eq!(code, Some(0), "{out}");
    assert_eq!(
        reasons,
        ["App.Main: no earlier entry", "App.Trans: no earlier entry"]
    );

    // Warm unchanged run restores both from ModuleStore.
    let (code, reasons, out) = cache_reasons(&root, &warm_cache);
    assert_eq!(code, Some(0), "{out}");
    assert_eq!(
        reasons,
        [
            "App.Main: taken from the store",
            "App.Trans: taken from the store"
        ]
    );

    // Edit 1a: comment-only edit rechecks App.Trans and restores App.Main from store.
    fs::write(
        &trans,
        TRANS_SRC.replace(
            "/// Quantified monad transformer.",
            "/// Updated comment only.",
        ),
    )
    .expect("write comment edit");
    let (code, reasons, out) = cache_reasons(&root, &warm_cache);
    assert_eq!(code, Some(0), "{out}");
    assert_eq!(
        reasons,
        ["App.Main: taken from the store", "App.Trans: source"]
    );

    // Edit 1b: quantified binder alpha-rename (`m -> n`) checks cleanly like a cold build.
    fs::write(
        &trans,
        TRANS_SRC.replace(
            "class (forall m. Monad m => Monad (t m)) => MonadTrans",
            "class (forall n. Monad n => Monad (t n)) => MonadTrans",
        ),
    )
    .expect("write alpha edit");
    let (code, _, out) = cache_reasons(&root, &warm_cache);
    assert_eq!(code, Some(0), "{out}");

    // Edit 2: changing quantified superclass head invalidates consumer with FLICK-C001 matching cold.
    fs::write(
        &trans,
        TRANS_SRC.replace(
            "class (forall m. Monad m => Monad (t m)) => MonadTrans",
            "class (forall m. Monad m => Functor (t m)) => MonadTrans",
        ),
    )
    .expect("write head edit");
    let (warm_code, _, warm_out) = cache_reasons(&root, &warm_cache);
    let (cold_code, _, cold_out) = cache_reasons(&root, &root.join("cache-cold-head"));
    assert_eq!(warm_code, Some(1), "{warm_out}");
    assert_eq!(cold_code, Some(1), "{cold_out}");
    assert!(warm_out.contains("FLICK-C001"), "{warm_out}");
    assert!(cold_out.contains("FLICK-C001"), "{cold_out}");

    // Edit 3a: competing overlapping instance fails identically to cold with FLICK-C003.
    fs::write(
        &trans,
        format!("{TRANS_SRC}\ninstance MonadTrans AddT =\n  let lift ma = AddT (fun _ -> ma)\n"),
    )
    .expect("write overlap edit");
    let (warm_code, _, warm_out) = cache_reasons(&root, &warm_cache);
    let (cold_code, _, cold_out) = cache_reasons(&root, &root.join("cache-cold-overlap"));
    assert_eq!(warm_code, Some(1), "{warm_out}");
    assert_eq!(cold_code, Some(1), "{cold_out}");
    assert!(warm_out.contains("FLICK-C003"), "{warm_out}");
    assert!(cold_out.contains("FLICK-C003"), "{cold_out}");

    // Restore baseline and verify corrupt saved store entries trigger clean rebuild without panic.
    fs::write(&trans, TRANS_SRC).expect("restore");
    let (code, _, out) = cache_reasons(&root, &warm_cache);
    assert_eq!(code, Some(0), "{out}");
    for part in [common::GRAPHS, common::OBJECTS] {
        let files = common::module_cache_files(&warm_cache, part);
        assert!(!files.is_empty(), "{part}");
        for file in files {
            fs::write(file, "{corrupt").expect("corrupt entry");
        }
    }
    let (code, reasons, out) = cache_reasons(&root, &warm_cache);
    assert_eq!(code, Some(0), "{out}");
    assert_eq!(reasons.len(), 2, "{reasons:?}");
    assert!(
        reasons.iter().all(|r| !r.contains("taken from the store")),
        "corrupt saved modules must trigger clean recheck, got: {reasons:?}"
    );
}

#[test]
fn quantified_superclass_cli_vm_clean_vs_warm_and_body_edit() {
    let root = quant_app("quant-compat-cli-vm");
    let warm_cache = root.join("cache-warm");
    let trans = root.join("app/src/App/Trans.fl");

    // Baseline: a = 15, b = 20 + 7 = 27 -> 42.
    // After Edit 3b (`g n` -> `g (n + 10)` in `Functor (AddT m).map`):
    // `lifted_once` calls `Functor (AddT (AddT Option)).map` through MonadTrans's quantified
    // superclass, forwarding `20 + 10 = 30` into inner `ask_add` -> b = 37, a + b = 52.
    for profile in ["debug", "release"] {
        let (code, stdout, stderr) = run_flick(
            &root,
            &warm_cache,
            &["run", "--target", "vm", "--profile", profile],
        );
        assert_eq!(code, Some(0), "cold {profile}: {stdout}{stderr}");
        assert_eq!(stdout, "42\n", "cold {profile}");

        fs::write(
            &trans,
            TRANS_SRC.replace(
                "/// Quantified monad transformer.",
                "/// Warm VM comment edit.",
            ),
        )
        .expect("write comment");
        let (code, stdout, stderr) = run_flick(
            &root,
            &warm_cache,
            &["run", "--target", "vm", "--profile", profile],
        );
        assert_eq!(code, Some(0), "comment {profile}: {stdout}{stderr}");
        assert_eq!(stdout, "42\n", "comment {profile}");

        fs::write(
            &trans,
            TRANS_SRC.replace(
                "class (forall m. Monad m => Monad (t m)) => MonadTrans",
                "class (forall n. Monad n => Monad (t n)) => MonadTrans",
            ),
        )
        .expect("write alpha");
        let (code, stdout, stderr) = run_flick(
            &root,
            &warm_cache,
            &["run", "--target", "vm", "--profile", profile],
        );
        assert_eq!(code, Some(0), "alpha {profile}: {stdout}{stderr}");
        assert_eq!(stdout, "42\n", "alpha {profile}");

        fs::write(
            &trans,
            TRANS_SRC.replace(
                "let map f (AddT g) = AddT (fun n -> map f (g n))",
                "let map f (AddT g) = AddT (fun n -> map f (g (n + 10)))",
            ),
        )
        .expect("write body edit");
        let (warm_code, warm_out, warm_err) = run_flick(
            &root,
            &warm_cache,
            &["run", "--target", "vm", "--profile", profile],
        );
        assert_eq!(
            warm_code,
            Some(0),
            "warm body {profile}: {warm_out}{warm_err}"
        );
        let (cold_code, cold_out, cold_err) = run_flick(
            &root,
            &root.join(format!("cache-cold-body-{profile}")),
            &["run", "--target", "vm", "--profile", profile],
        );
        assert_eq!(
            cold_code,
            Some(0),
            "cold body {profile}: {cold_out}{cold_err}"
        );
        assert_eq!(warm_out, "52\n", "warm body {profile}");
        assert_eq!(warm_out, cold_out, "warm vs cold body {profile}");

        fs::write(&trans, TRANS_SRC).expect("restore");
    }
}

#[test]
fn quantified_superclass_build_emits_readable_v52_iface_and_pins_deps() {
    let root = project(
        "quant-compat-build-iface",
        &[
            ("app/flick.toml", LIB_MANIFEST),
            ("app/src/App/Trans.fl", TRANS_SRC),
            ("app/src/App/Use.fl", USE_SRC),
        ],
    );
    let cache = root.join("cache");
    let (code, stdout, stderr) = run_flick(&root, &cache, &["build"]);
    assert_eq!(code, Some(0), "flick build failed:\n{stdout}{stderr}");

    let trans_iface_bytes =
        fs::read(root.join("app/dist/App/Trans.iface")).expect("read emitted Trans.iface");
    let use_iface_bytes =
        fs::read(root.join("app/dist/App/Use.iface")).expect("read emitted Use.iface");

    let trans_iface = iface::read(&trans_iface_bytes, "App.Trans").expect("valid v52 Trans.iface");
    let use_iface = iface::read(&use_iface_bytes, "App.Use").expect("valid v52 Use.iface");

    let trans_fp = iface::fingerprint(&trans_iface).expect("Trans fingerprint");
    assert_eq!(
        use_iface.dependencies.get("App.Trans").map(String::as_str),
        Some(trans_fp.as_str()),
        "Use.iface must pin App.Trans fingerprint"
    );
    let abi = trans_iface.abi.as_ref().expect("Trans.iface ABI");
    assert!(
        abi.dictionaries.iter().any(|d| {
            d.instance.contains("MonadTrans") && d.supers.iter().any(|s| s == "Monad")
        }),
        "emitted Trans.iface ABI must carry quantified superclass slot: {:?}",
        abi.dictionaries
    );
}

#[test]
#[ignore = "needs Node, Go and the installed runtime"]
fn quantified_superclass_cross_module_js_and_go_clean_vs_warm_execution() {
    let root = quant_app("quant-compat-js-go");
    let trans = root.join("app/src/App/Trans.fl");

    for target in ["js", "go"] {
        let warm_cache = root.join(format!("cache-warm-{target}"));
        let (code, stdout, stderr) = run_flick(&root, &warm_cache, &["run", "--target", target]);
        assert_eq!(code, Some(0), "{target} cold: {stdout}{stderr}");
        assert_eq!(stdout, "42\n", "{target} cold");

        fs::write(
            &trans,
            TRANS_SRC.replace(
                "class (forall m. Monad m => Monad (t m)) => MonadTrans",
                "class (forall n. Monad n => Monad (t n)) => MonadTrans",
            ),
        )
        .expect("write alpha");
        let (code, stdout, stderr) = run_flick(&root, &warm_cache, &["run", "--target", target]);
        assert_eq!(code, Some(0), "{target} alpha: {stdout}{stderr}");
        assert_eq!(stdout, "42\n", "{target} alpha");

        fs::write(
            &trans,
            TRANS_SRC.replace(
                "let map f (AddT g) = AddT (fun n -> map f (g n))",
                "let map f (AddT g) = AddT (fun n -> map f (g (n + 10)))",
            ),
        )
        .expect("write body edit");
        let (warm_code, warm_out, warm_err) =
            run_flick(&root, &warm_cache, &["run", "--target", target]);
        assert_eq!(
            warm_code,
            Some(0),
            "{target} warm body: {warm_out}{warm_err}"
        );
        let (cold_code, cold_out, cold_err) = run_flick(
            &root,
            &root.join(format!("cache-cold-body-{target}")),
            &["run", "--target", target],
        );
        assert_eq!(
            cold_code,
            Some(0),
            "{target} cold body: {cold_out}{cold_err}"
        );
        assert_eq!(warm_out, "52\n", "{target} warm body");
        assert_eq!(warm_out, cold_out, "{target} warm vs cold body");

        fs::write(&trans, TRANS_SRC).expect("restore");
    }
}
