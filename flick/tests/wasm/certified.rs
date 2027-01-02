//! An IR plugin that sends evidence, the result of it in a file of the project,
//! and what a build does when either does not hold.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;

use flick_core::ir::identity::ArtifactHash;
use flick_core::ir::region::run::{Outcome, Run};

use super::metadata::{META_APP, meta_app};
use super::{LIB, PAIRS, component, flick, trace};

const SUMS: &str = "module App.Main exposing (main, added)

import Host
import Platform

added : Int -> Int
let added a = 40 + 1

main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line (\"hello\" ++ Int.to_string (added 0))
";

/// The app with the plugin that sends evidence, and the one that has none after
/// it.
fn certifying(name: &str, main: &str) -> PathBuf {
    let manifest = META_APP.replace(
        "meta = { path = \"../meta\" }\n",
        "meta = { path = \"../meta\" }\npairs = { path = \"../lib\" }\n",
    );
    let pairs = LIB.replace(
        "plugin = \"pairs.wasm\"\n",
        "plugin = \"pairs.wasm\"\nhooks = [\"ir\"]\n",
    );
    let files = [
        ("app/src/App/Main.fl", main),
        ("lib/flick.toml", &pairs),
        ("lib/src/Pairs.fl", PAIRS),
    ];
    let root = meta_app(name, &manifest, &files);
    fs::copy(component(), root.join("lib/pairs.wasm")).expect("copy the component");
    let meta = fs::read_to_string(root.join("meta/flick.toml")).expect("the manifest");
    let meta = meta.replace(
        "plugin = \"meta.wasm\"\n",
        "plugin = \"meta.wasm\"\nhooks = [\"ir\"]\n",
    );
    fs::write(root.join("meta/flick.toml"), meta).expect("write");
    root
}

#[test]
#[ignore = "needs prebuilt guest plugin fixtures: run `just wasm-plugins`"]
fn a_wasm_ir_plugin_gives_evidence_for_what_it_changed() {
    let root = certifying("plugins-ir-certified", SUMS);
    let ran = flick(&root, &["run"]);
    let stderr = String::from_utf8_lossy(&ran.stderr);
    assert!(ran.status.success(), "{stderr}");
    assert!(
        stderr.contains("plugin `meta` replaced 1 part(s) of `App.Main.added`")
            && stderr.contains("since the source"),
        "{stderr}"
    );
    assert!(
        stderr.contains("plugin `pairs` rewrote the IR of this build"),
        "{stderr}"
    );
    let stdout = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(stdout.trim_end(), "HELLO41");
}

#[test]
#[ignore = "needs prebuilt guest plugin fixtures: run `just wasm-plugins`"]
fn a_result_with_forged_evidence_leaves_the_program_as_it_was() {
    // one part of the two has evidence that holds, and it is not taken alone
    let both = SUMS.replace("(added 0)", "(added 0 + forged 0)");
    let main = format!("{both}\nforged : Int -> Int\nlet forged a = 40 + 2\n");
    let root = certifying("plugins-ir-forged", &main);
    let ran = flick(&root, &["run"]);
    let stderr = String::from_utf8_lossy(&ran.stderr);
    assert!(ran.status.success(), "{stderr}");
    assert!(
        stderr.contains("FLICK-P047") && stderr.contains("`App.Main.forged` does not hold"),
        "{stderr}"
    );
    assert!(!stderr.contains("plugin `meta` replaced"), "{stderr}");
    let stdout = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(stdout.trim_end(), "HELLO83");
}

/// The project of the other tests, which takes what `meta` gives from a file.
fn freezing(name: &str, required: bool) -> PathBuf {
    let root = certifying(name, SUMS);
    let path = root.join("app/flick.toml");
    let manifest = fs::read_to_string(&path).expect("the manifest");
    let manifest = manifest.replace("pairs = { path = \"../lib\" }\n", "");
    let table =
        format!("\n[plugins.meta]\nfrozen = \"made/meta.run\"\nfrozen-required = {required}\n");
    fs::write(&path, manifest + &table).expect("write");
    root
}

/// What `flick` prints, and how often a plugin got the IR in that run.
fn ran(root: &Path, args: &[&str]) -> (Output, String, usize) {
    let asked = || {
        trace(root)
            .iter()
            .filter(|line| line.starts_with("transform"))
            .count()
    };
    let before = asked();
    let done = flick(root, args);
    let stderr = String::from_utf8_lossy(&done.stderr).into_owned();
    (done, stderr, asked() - before)
}

/// The function that `flick build` wrote for `added`.
fn emitted(root: &Path) -> String {
    let main = fs::read_to_string(root.join("app/dist/App/Main.js")).expect("the module");
    let at = main.find("added").expect("the function");
    main[at..].lines().take(3).collect()
}

#[test]
#[ignore = "needs prebuilt guest plugin fixtures: run `just wasm-plugins`"]
fn a_frozen_result_is_used_without_the_plugin() {
    let root = freezing("plugins-ir-frozen", false);
    let (built, stderr, asked) = ran(&root, &["build"]);
    assert!(built.status.success(), "{stderr}");
    assert!(
        stderr.contains("FLICK-P047") && stderr.contains("it cannot be read"),
        "{stderr}"
    );
    assert_eq!(asked, 0, "a missing file starts no search");
    assert!(emitted(&root).contains("40"), "{}", emitted(&root));

    let (built, stderr, asked) = ran(&root, &["build", "--freeze"]);
    assert!(built.status.success(), "{stderr}");
    assert!(
        stderr.contains("plugin `meta` replaced 1 part(s)"),
        "{stderr}"
    );
    assert_eq!(asked, 1);

    // a test of the project is no other program
    fs::create_dir_all(root.join("app/test/App")).expect("a directory");
    fs::write(
        root.join("app/test/App/Before.fl"),
        "module App.Before exposing (tests)\n\nimport App.Main\nimport Test\n\ntests : List Test.Test\nlet tests = [Test.test \"sum\" (fun () -> Test.equal (App.Main.added 0) 41)]\n",
    )
    .expect("write");
    for args in ["build", "run", "test"] {
        let (built, stderr, asked) = ran(&root, &[args]);
        assert!(built.status.success(), "{args}: {stderr}");
        assert!(
            stderr.contains("the frozen result of plugin `meta` in `made/meta.run` replaced 1")
                && !stderr.contains("FLICK-P047"),
            "{args}: {stderr}"
        );
        assert_eq!(asked, 0, "{args}");
    }
    let made = emitted(&root);
    assert!(made.contains("41") && !made.contains("40"), "{made}");
}

#[test]
#[ignore = "needs prebuilt guest plugin fixtures: run `just wasm-plugins`"]
fn an_old_frozen_result_reaches_no_output() {
    let root = freezing("plugins-ir-stale", false);
    let (_, stderr, _) = ran(&root, &["build", "--freeze"]);
    let file = root.join("app/made/meta.run");
    assert!(file.exists(), "{stderr}");
    let other = SUMS.replace("40 + 1", "40 + 3");
    fs::write(root.join("app/src/App/Main.fl"), other).expect("write");
    let (built, stderr, asked) = ran(&root, &["run"]);
    assert!(built.status.success(), "{stderr}");
    assert!(
        stderr.contains("FLICK-P047") && stderr.contains("the program changed since then"),
        "{stderr}"
    );
    assert_eq!(asked, 0, "an old file starts no search");
    assert_eq!(String::from_utf8_lossy(&built.stdout).trim_end(), "hello43");

    // a damaged file is no answer either, and a build from the cache sees it
    fs::write(root.join("app/src/App/Main.fl"), SUMS).expect("write");
    let (_, stderr, _) = ran(&root, &["build"]);
    assert!(stderr.contains("replaced 1 part(s)"), "{stderr}");
    let mut bytes = fs::read(&file).expect("the file");
    bytes.truncate(bytes.len() / 2);
    fs::write(&file, bytes).expect("write");
    let (built, stderr, _) = ran(&root, &["build"]);
    assert!(built.status.success(), "{stderr}");
    assert!(stderr.contains("FLICK-P047"), "{stderr}");
    assert!(emitted(&root).contains("40"), "{}", emitted(&root));

    // a project that requires the result does not go on
    require(&root);
    let (built, stderr, asked) = ran(&root, &["build"]);
    assert!(!built.status.success(), "{stderr}");
    assert!(stderr.contains("the project requires it"), "{stderr}");
    assert_eq!(asked, 0);
}

fn require(root: &Path) {
    let path = root.join("app/flick.toml");
    let manifest = fs::read_to_string(&path).expect("the manifest");
    let strict = manifest.replace("frozen-required = false", "frozen-required = true");
    assert_ne!(strict, manifest);
    fs::write(&path, strict).expect("write");
}

/// The evidence in a file says nothing of who made it.
#[test]
#[ignore = "needs prebuilt guest plugin fixtures: run `just wasm-plugins`"]
fn a_frozen_result_is_of_the_installed_plugin() {
    let root = freezing("plugins-ir-other", false);
    let (_, stderr, _) = ran(&root, &["build", "--freeze"]);
    let file = root.join("app/made/meta.run");
    let bytes = fs::read(&file).unwrap_or_else(|why| panic!("{why}: {stderr}"));
    require(&root);
    let made = Run::decode(&bytes).expect("a run");
    let says = |run: &Run| {
        fs::write(&file, run.encode().expect("bytes")).expect("write");
        let (built, stderr, asked) = ran(&root, &["build"]);
        assert_eq!(asked, 0, "{stderr}");
        (built.status.success(), stderr)
    };

    let mut other = made.clone();
    other.request.plugin = "pairs".into();
    let (built, stderr) = says(&other);
    assert!(
        !built && stderr.contains("another plugin made it"),
        "{stderr}"
    );
    let mut old = made.clone();
    old.request.component = ArtifactHash::from_payload(b"an older component");
    let (built, stderr) = says(&old);
    let version = "another version of the plugin made it";
    assert!(!built && stderr.contains(version), "{stderr}");

    // nobody can check this one, so the build says what it goes by
    let nothing = Outcome::Nothing("there is nothing to do".into());
    let (built, stderr) = says(&Run {
        outcome: nothing,
        ..made.clone()
    });
    let said = "in `made/meta.run` replaced nothing in the IR of this build";
    assert!(built && stderr.contains(said), "{stderr}");
    assert!(emitted(&root).contains("40"), "{}", emitted(&root));

    let (built, stderr) = says(&made);
    assert!(built && stderr.contains("replaced 1 part(s)"), "{stderr}");
    fs::write(root.join("meta/meta.wasm"), "no component").expect("write");
    let (built, stderr) = says(&made);
    assert!(!built && stderr.contains(version), "{stderr}");
}

#[test]
#[ignore = "needs prebuilt guest plugin fixtures: run `just wasm-plugins`"]
fn only_a_checked_result_is_frozen() {
    let root = freezing("plugins-ir-unfrozen", false);
    let file = root.join("app/made/meta.run");
    let forged = SUMS.replace("added", "forged");
    fs::write(root.join("app/src/App/Main.fl"), forged).expect("write");
    let (built, stderr, _) = ran(&root, &["build", "--freeze"]);
    assert!(built.status.success(), "{stderr}");
    assert!(
        stderr.contains("does not hold") && stderr.contains("`made/meta.run` was not written"),
        "{stderr}"
    );
    assert!(!file.exists());
}
