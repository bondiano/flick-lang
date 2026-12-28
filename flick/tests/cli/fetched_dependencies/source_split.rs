// The official packages through their real release/install path: each as
// `flick pack` releases it, at a `std-v` tag of the official repository,
// whose URL a local copy answers here. A release is a trusted source, so the
// fetched packages are built in. A consumer declares what it uses and gets
// what those packages declare with them, and nothing else.

use crate::builtins_cache::copy_packages;
use crate::std_bindings::URL_MAIN;
use flick_core::project::config::OFFICIAL_REPOSITORY;
#[cfg(unix)]
use std::os::unix::fs::symlink;
#[cfg(windows)]
use std::os::windows::fs::symlink_dir as symlink;
use std::process;
use std::sync::OnceLock;

/// `flick` in `dir` with the store `store`, as a released compiler runs: its
/// `git` clones the local copy of the release for the official URL.
fn from_release(dir: &Path, store: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .env("FLICK_STORE", store)
        .env("XDG_CACHE_HOME", store.join("cache"))
        .env_remove("FLICK_STD_PATH")
        .env("GIT_CONFIG_COUNT", "1")
        .env(
            "GIT_CONFIG_KEY_0",
            format!("url.file://{}.insteadOf", official_release().display()),
        )
        .env("GIT_CONFIG_VALUE_0", OFFICIAL_REPOSITORY)
        .output()
        .expect("flick runs")
}

/// The tag of the local release: the shorthand `"<version>"` names
/// `std-v<version>`, which the checkout these tests run in stands for.
fn release_tag() -> String {
    format!("std-v{}-e2e", env!("CARGO_PKG_VERSION"))
}

/// `name` at the local release, as a manifest declares it.
fn released_dependency(name: &str) -> String {
    let tag = release_tag();
    format!("{name} = {{ git = \"{OFFICIAL_REPOSITORY}\", tag = \"{tag}\", subdir = \"packages/{name}\" }}\n")
}

/// A consumer `name` of `[project]` `project` declaring `dependencies` at the
/// local release, its module `App.Main` `main`.
fn consumer(name: &str, project_table: &str, dependencies: &[&str], main: &str) -> PathBuf {
    let declared: String = dependencies.iter().map(|d| released_dependency(d)).collect();
    let manifest =
        format!("schema-version = 1\n\n{project_table}\n[dependencies]\n{declared}");
    project(
        name,
        &[("flick.toml", &manifest), ("src/App/Main.fl", main)],
    )
}

const APP_TABLE: &str = "[project]\nkind = \"app\"\nentry = \"App.Main\"\n";

/// The names of the packages `flick.lock` in `dir` pins, sorted.
fn locked_names(dir: &Path) -> Vec<String> {
    let lock = fs::read_to_string(dir.join("flick.lock")).expect("a lock");
    let mut names = Vec::new();
    let mut in_package = false;
    for line in lock.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with('[') {
            in_package = trimmed == "[[package]]";
            continue;
        }
        if in_package
            && let Some(name) = trimmed
                .strip_prefix("name = \"")
                .and_then(|s| s.strip_suffix('"'))
        {
            names.push(name.to_owned());
        }
    }
    names.sort();
    names
}

#[test]
#[ignore = "requires built JS packages; run by just e2e-tests"]
fn released_source_packages_are_fetched_pinned_and_run_offline_without_the_adapter() {
    let packages = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages");
    let store = project("std-release-store", &[]);
    let flick = |dir: &Path, args: &[&str]| from_release(dir, &store, args);
    // `http` alone: `std` and `stream` come with it, as its manifest declares
    let main = "module App.Main exposing (main)\n\nimport Host\nimport Platform\nimport List\nimport Http.Method\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (Http.Method.to_string Http.Method.POST ++ \":\" ++ show (List.length Http.Method.all))\n";
    let app = consumer("std-release-app", APP_TABLE, &["http"], main);
    let manifest = fs::read_to_string(app.join("flick.toml")).expect("manifest");
    let installed = flick(&app, &["install"]);
    assert!(installed.status.success(), "{installed:?}");
    assert_eq!(locked_names(&app), ["http", "std", "stream"]);
    let checked = flick(&app, &["check"]);
    assert!(checked.status.success(), "{checked:?}");
    let lock = fs::read_to_string(app.join("flick.lock")).expect("the source packages pinned");
    // A locked reinstall succeeds offline, from the content-addressed store.
    let offline = flick(&app, &["install", "--locked", "--offline"]);
    assert!(offline.status.success(), "{offline:?}");
    assert_eq!(
        fs::read_to_string(app.join("flick.lock")).expect("lock"),
        lock
    );
    let built = flick(&app, &["build"]);
    assert!(built.status.success(), "{built:?}");
    let executed = flick(&app, &["run"]);
    assert!(executed.status.success(), "{executed:?}");
    assert_eq!(String::from_utf8_lossy(&executed.stdout).trim(), "POST:9");
    let package_json = fs::read_to_string(app.join("package.json")).unwrap_or_default();
    assert!(
        !package_json.contains("@flick-lang/effect-ts"),
        "{package_json}"
    );
    let emitted = fs::read_to_string(app.join("dist/App/Main.js")).expect("emitted program");
    assert!(!emitted.contains("@flick-lang/effect-ts"), "{emitted}");

    // Go binds with the tables the fetched packages carry, `std` and `http`
    // each with an `http.txt` of its own.
    fs::write(app.join("src/App/Main.fl"), URL_MAIN).expect("a program of both packages");
    let tools = "[tools]\n\"flick/go\" = [\"go\"]\n\n[project]";
    fs::write(app.join("flick.toml"), manifest.replacen("[project]", tools, 1))
        .expect("Go allowed");
    let go = flick(&app, &["run", "--target", "go"]);
    assert!(go.status.success(), "{go:?}");
    assert_eq!(
        String::from_utf8_lossy(&go.stdout).trim(),
        "https://flick.dev/a#x"
    );

    // The same pinned source packages also work with the real installed
    // adapter. Its manifest supplies exact production pins and runtime ABI.
    let repo = packages.parent().expect("repository");
    symlink(repo.join("node_modules"), app.join("node_modules"))
        .expect("workspace runtime and adapter");
    let metadata: serde_json::Value = serde_json::from_str(
        &fs::read_to_string(packages.join("effect-ts/package.json")).expect("adapter manifest"),
    )
    .expect("adapter metadata");
    fs::write(
        app.join("package.json"),
        serde_json::json!({"type":"module", "dependencies": {
            "@flick-lang/effect-ts": metadata["version"],
            "@flick-lang/runtime": env!("CARGO_PKG_VERSION")
        }})
        .to_string(),
    )
    .expect("exact adapter version");
    fs::write(
        app.join("flick.toml"),
        format!("{manifest}\n[target.js]\nruntime = \"effect\"\n"),
    )
    .expect("mixed consumer");
    fs::write(
        app.join("src/App/Main.fl"),
        "module App.Main exposing (main)\n\nimport Host\nimport Platform\nimport Stream\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show (Stream.run_collect (Stream.from_list [2, 3, 5])))\n",
    )
    .expect("moved streaming program");
    let mixed = flick(&app, &["run"]);
    assert!(mixed.status.success(), "{mixed:?}");
    assert_eq!(String::from_utf8_lossy(&mixed.stdout).trim(), "[2, 3, 5]");
    assert_eq!(
        fs::read_to_string(app.join("flick.lock")).expect("lock"),
        lock
    );
}

#[test]
#[ignore = "requires built JS packages; run by just e2e-tests"]
fn a_consumer_of_the_release_gets_what_it_declares_with_their_dependencies() {
    let store = project("std-release-consumers-store", &[]);
    let flick = |dir: &Path, args: &[&str]| from_release(dir, &store, args);

    // `std` alone resolves, builds and packs without any optional package
    let library = "[package]\nname = \"geo\"\nversion = \"1.0.0\"\n\n[project]\nkind = \"lib\"\n";
    let lib = "module App.Main exposing (twice)\n\ntwice : List Int -> List Int\nlet twice = List.map (* 2)\n";
    let std_only = consumer("std-release-std-only", library, &["std"], lib);
    let installed = flick(&std_only, &["install"]);
    assert!(installed.status.success(), "{installed:?}");
    assert_eq!(locked_names(&std_only), ["std"]);
    for args in [&["check"][..], &["build"], &["pack", "--out-dir", "out"]] {
        let out = flick(&std_only, args);
        assert!(out.status.success(), "{args:?}: {out:?}");
    }
    assert!(std_only.join("out/geo-1.0.0.tgz").is_file());
    let installed = flick(&std_only, &["install"]);
    let said = String::from_utf8_lossy(&installed.stderr);
    assert!(said.contains("Everything is up to date"), "{said}");

    // a package declared later keeps the pins the lock had
    let pinned = fs::read_to_string(std_only.join("flick.lock")).expect("lock");
    let manifest = fs::read_to_string(std_only.join("flick.toml")).expect("manifest");
    fs::write(
        std_only.join("flick.toml"),
        manifest + &released_dependency("stream"),
    )
    .expect("stream declared");
    let installed = flick(&std_only, &["install"]);
    assert!(installed.status.success(), "{installed:?}");
    let said = String::from_utf8_lossy(&installed.stderr);
    assert!(said.contains("Installed 1 package"), "{said}");
    let repinned = fs::read_to_string(std_only.join("flick.lock")).expect("lock");
    let std_pin = pinned.split("[[package]]").nth(1).expect("the pin of std");
    assert!(repinned.contains(std_pin), "{pinned}\n{repinned}");
    assert_eq!(locked_names(&std_only), ["std", "stream"]);

    // `stream` alone brings `std`, and runs on Flick's own runtime
    let streaming = "module App.Main exposing (main)\n\nimport Host\nimport Platform\nimport Stream\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show (Stream.run_collect (Stream.from_list [2, 3, 5])))\n";
    let stream = consumer("std-release-stream", APP_TABLE, &["stream"], streaming);
    let installed = flick(&stream, &["install"]);
    assert!(installed.status.success(), "{installed:?}");
    assert_eq!(locked_names(&stream), ["std", "stream"]);
    let ran = flick(&stream, &["run"]);
    assert!(ran.status.success(), "{ran:?}");
    assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), "[2, 3, 5]");

    // The released markup plugin and portable views work on Go with only std.
    let page = "module App.Main exposing (main)\n\nimport Ui exposing (Ui, plugin ui)\n\npage : Ui\nlet page = ui {\n  heading (text \"count\")\n}\n\nmain : Unit -> Unit\nlet main () =\n  let _ = page\n  ()\n";
    let go = "[tools]\n\"flick/go\" = [\"go\"]\n\n[build]\ntarget = \"go\"\n\n";
    let ui = consumer("std-release-ui", &format!("{go}{APP_TABLE}"), &["ui"], page);
    let installed = flick(&ui, &["install"]);
    assert!(installed.status.success(), "{installed:?}");
    assert_eq!(locked_names(&ui), ["std", "ui"]);
    let checked = flick(&ui, &["check", "--offline"]);
    assert!(checked.status.success(), "{checked:?}");

    // Only the browser host requires JS, even when fetched from a release.
    let browser = "module App.Main exposing (main)

import Ui.Browser
import Ui.Core as Core
import Ui.Node as N

main : Unit ->{IO, Async} Unit
let main () = Ui.Browser.mount \"app\" {
  name = \"Page\"
  init = ()
  update = fun model () -> Core.stay model
  view = fun () -> N.text \"count\"
}
";
    fs::write(ui.join("src/App/Main.fl"), browser).expect("write browser view");
    let checked = flick(&ui, &["check"]);
    let said = String::from_utf8_lossy(&checked.stderr);
    assert!(!checked.status.success(), "{said}");
    assert!(
        said.contains("FLICK-P064") && said.contains("`Ui.Browser`") && said.contains("requires `js`"),
        "{said}"
    );
}

#[test]
fn a_path_to_an_official_package_brings_what_its_manifest_declares() {
    let packages = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages");
    let dependency = format!("http = {{ path = {:?} }}\n", packages.join("http"));
    let main = "module App.Main exposing (main)\n\nimport Host\nimport Platform\nimport Http.Method\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (Http.Method.to_string Http.Method.GET)\n";
    let app = project(
        "official-by-path",
        &[
            (
                "flick.toml",
                &format!("schema-version = 1\n\n{APP_TABLE}\n[dependencies]\n{dependency}"),
            ),
            ("src/App/Main.fl", main),
        ],
    );
    // `std` and `stream` are the checkout's: it stands for their release
    let checked = released(&app, &app.join("store"), &["check"]);
    assert!(checked.status.success(), "{checked:?}");
}

/// The local copy of the official repository: each official package as
/// `flick pack` releases it, at the tag [`release_tag`], made once for each
/// test process, as a runner may run the tests of this file side by side.
/// Each process packs a copy of the packages of its own, with
/// `FLICK_STD_PATH` naming it, as the release workflow does.
fn official_release() -> &'static Path {
    static REPO: OnceLock<PathBuf> = OnceLock::new();
    REPO.get_or_init(|| {
        let pid = process::id();
        let store = project(&format!("std-release-pack-store-{pid}"), &[]);
        let out = store.join("dist");
        let repo = project(&format!("std-release-repo-{pid}"), &[]);
        let sources = project(&format!("std-release-sources-{pid}"), &[]);
        let std = copy_packages(&sources);
        let tag = release_tag();
        let version = env!("CARGO_PKG_VERSION");
        for name in official_packages() {
            let packed = Command::new(env!("CARGO_BIN_EXE_flick"))
                .args(["pack", "--out-dir", &out.to_string_lossy()])
                .current_dir(sources.join(name))
                .env("FLICK_STD_PATH", &std)
                .env("FLICK_STORE", &store)
                .env("XDG_CACHE_HOME", store.join("cache"))
                .output()
                .expect("flick runs");
            assert!(packed.status.success(), "{name}: {packed:?}");
            let line = String::from_utf8_lossy(&packed.stdout).into_owned();
            let (_, file) = line.trim().split_once("  ").expect("sha and path");
            let dir = repo.join("packages").join(name);
            fs::create_dir_all(&dir).expect("the package's directory");
            let unpacked = Command::new("tar")
                .args(["-xzf", file, "--strip-components=1", "-C"])
                .arg(&dir)
                .status()
                .expect("tar runs");
            assert!(unpacked.success(), "{name}: {unpacked:?}");
            // the shorthand names the official tag of its version, which
            // this checkout stands for; the copy names its own tag instead
            let manifest = dir.join("flick.toml");
            let mut text = fs::read_to_string(&manifest).expect("the released manifest");
            for used in official_packages() {
                let shorthand = format!("\n{used} = \"{version}\"\n");
                let at_tag = format!("\n{}", released_dependency(used));
                text = text.replace(&shorthand, &at_tag);
            }
            fs::write(&manifest, text).expect("the manifest at the tag");
        }
        git(&repo, &["init", "--quiet"]);
        git(&repo, &["add", "."]);
        git(&repo, &["commit", "--quiet", "-m", "release"]);
        git(&repo, &["tag", &tag]);
        repo
    })
}

#[test]
fn a_partial_implicit_package_override_is_rejected_instead_of_using_embedded_sources() {
    let app = format!(
        "schema-version = 1\n[project]\nkind = \"lib\"\n\n[dependencies]\nstream = \"{}\"\n",
        env!("CARGO_PKG_VERSION")
    );
    let root = project(
        "partial-implicit-override",
        &[
            (
                "std/flick.toml",
                "schema-version = 1\n[project]\nkind = \"lib\"\n",
            ),
            (
                "std/src/modules.txt",
                "# no `stream`, which the app declares, beside it\n",
            ),
            ("app/flick.toml", &app),
            (
                "app/src/App/Main.fl",
                "module App.Main exposing (x)\nx : Int\nlet x = 1\n",
            ),
        ],
    );
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .arg("check")
        .current_dir(root.join("app"))
        .env("FLICK_STD_PATH", root.join("std"))
        .env("FLICK_STORE", root.join("store"))
        .env("XDG_CACHE_HOME", root.join("cache"))
        .output()
        .expect("flick runs");
    let diagnostic = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success(),
        "partial overrides cannot select embedded sources"
    );
    assert!(
        diagnostic.contains("stream"),
        "the missing sibling is named: {diagnostic}"
    );
}
