// The standard-library split through its real release/install path: each
// official package as `flick pack` releases it, at a `std-v` tag of the
// official repository, whose URL a local copy answers here. A release is a
// trusted source, so the fetched packages are built in.

use crate::std_bindings::URL_MAIN;
use flick_core::project::config::OFFICIAL_REPOSITORY;
use std::fmt::Write as _;
#[cfg(unix)]
use std::os::unix::fs::symlink;
#[cfg(windows)]
use std::os::windows::fs::symlink_dir as symlink;

#[test]
#[ignore = "requires built JS packages; run by just e2e-tests"]
fn released_source_packages_are_fetched_pinned_and_run_offline_without_the_adapter() {
    let packages = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages");
    let store = project("std-release-store", &[]);
    let (repo, dependencies) = official_release(&store);
    let manifest = format!(
        "schema-version = 1\n\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n\n[dependencies]\n{dependencies}"
    );
    // `flick` in `dir`, its `git` cloning the local copy for the official URL
    let flick = |dir: &Path, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(args)
            .current_dir(dir)
            .env("FLICK_STORE", &store)
            .env("XDG_CACHE_HOME", store.join("cache"))
            .env_remove("FLICK_STD_PATH")
            .env("GIT_CONFIG_COUNT", "1")
            .env(
                "GIT_CONFIG_KEY_0",
                format!("url.file://{}.insteadOf", repo.display()),
            )
            .env("GIT_CONFIG_VALUE_0", OFFICIAL_REPOSITORY)
            .output()
            .expect("flick runs")
    };
    let main = "module App.Main exposing (main)\n\nimport Host\nimport Platform\nimport Http.Method\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (Http.Method.to_string Http.Method.POST ++ \":\" ++ show (List.length Http.Method.all))\n";
    let app = project(
        "std-release-app",
        &[("flick.toml", &manifest), ("src/App/Main.fl", main)],
    );
    let installed = flick(&app, &["install"]);
    assert!(installed.status.success(), "{installed:?}");
    let checked = flick(&app, &["check"]);
    assert!(checked.status.success(), "{checked:?}");
    let lock = fs::read_to_string(app.join("flick.lock")).expect("all source packages pinned");
    for name in IMPLICIT_PACKAGES {
        assert!(lock.contains(&format!("name = \"{name}\"")), "{lock}");
    }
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

/// The official packages as `flick pack` releases them, in a local copy of
/// the official repository at a `std-v` tag; that copy, and the
/// `[dependencies]` naming each package at the official URL and that tag.
fn official_release(store: &Path) -> (PathBuf, String) {
    let packages = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages");
    let out = store.join("dist");
    let repo = project("std-release-repo", &[]);
    let tag = format!("std-v{}-e2e", env!("CARGO_PKG_VERSION"));
    let mut dependencies = String::new();
    for name in IMPLICIT_PACKAGES {
        let packed = released(
            &packages.join(name),
            store,
            &["pack", "--out-dir", &out.to_string_lossy()],
        );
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
        writeln!(
            dependencies,
            "{name} = {{ git = \"{OFFICIAL_REPOSITORY}\", tag = \"{tag}\", subdir = \"packages/{name}\" }}"
        )
        .expect("manifest string");
    }
    git(&repo, &["init", "--quiet"]);
    git(&repo, &["add", "."]);
    git(&repo, &["commit", "--quiet", "-m", "release"]);
    git(&repo, &["tag", &tag]);
    (repo, dependencies)
}

#[test]
fn a_partial_implicit_package_override_is_rejected_instead_of_using_embedded_sources() {
    let root = project(
        "partial-implicit-override",
        &[
            (
                "std/flick.toml",
                "schema-version = 1\n[project]\nkind = \"lib\"\n",
            ),
            (
                "std/src/modules.txt",
                "# the other implicit packages are missing\n",
            ),
            (
                "app/flick.toml",
                "schema-version = 1\n[project]\nkind = \"lib\"\n",
            ),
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
