//! The binding metadata of the official packages through the build graph:
//! each Go binding table is a resource of the package that carries it, two
//! packages may name theirs alike, an edited table rebinds a cached build,
//! and the Go REPL session binds with the tables of its packages rather than
//! ones built into the backend. A built-in official package's
//! `[package] abi` meets the backend's value ABI like any dependency's.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use flick_core::implicit_packages::IMPLICIT_PACKAGES;

use crate::common::{flick_in, project};

/// A program that binds through `http`'s `http.txt` and `std`'s tables,
/// `std` having an `http.txt` of its own.
pub const URL_MAIN: &str = "module App.Main exposing (main)\n\nimport Host\nimport Platform\nimport Http.Url\n\nmain : Unit ->{Host.Console} Unit\nlet main () =\n  match Http.Url.from_string \"https://flick.dev/a\" with\n  | Ok url -> Platform.stdout_line (Http.Url.href (Http.Url.set_hash \"x\" url))\n  | Err _ -> Platform.stdout_line \"no url\"\n";

/// A program whose `String.to_upper` binds through `std`'s `values.txt`.
const UPPER_MAIN: &str = "module App.Main exposing (main)\n\nimport Host\nimport Platform\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (String.to_upper \"Ab\")\n";

fn manifest(dependencies: &str) -> String {
    format!(
        "schema-version = 1\n\n[tools]\n\"flick/go\" = [\"go\"]\n\n[dependencies]\n{dependencies}\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n"
    )
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
#[ignore = "needs Go"]
fn same_named_tables_of_two_packages_bind_one_go_program() {
    let packages = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages");
    for name in ["std", "http"] {
        assert!(
            packages.join(name).join("src/go/http.txt").is_file(),
            "{name}"
        );
    }
    let path = |name: &str| {
        let dir = packages.join(name).to_string_lossy().replace('\\', "/");
        format!("{name} = {{ path = \"{dir}\" }}\n")
    };
    let app = project(
        "std-bindings-same-named",
        &[
            ("flick.toml", &manifest(&(path("std") + &path("http")))),
            ("src/App/Main.fl", URL_MAIN),
        ],
    );
    let out = flick_in(&app, &["run", "--offline", "--target", "go"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    assert_eq!(text(&out.stdout).trim(), "https://flick.dev/a#x");
}

/// A copy of the official packages' manifests and sources at `name`, for
/// `FLICK_STD_PATH` to name its `std`.
fn packages_copy(name: &str) -> PathBuf {
    fn copy(from: &Path, to: &Path) {
        fs::create_dir_all(to).expect("dir");
        for entry in fs::read_dir(from).expect("read dir") {
            let path = entry.expect("entry").path();
            let target = to.join(path.file_name().expect("a name"));
            if path.is_dir() {
                copy(&path, &target);
            } else {
                fs::copy(&path, &target).expect("copy");
            }
        }
    }
    let packages = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages");
    let root = project(name, &[]);
    for package in IMPLICIT_PACKAGES {
        let to = root.join(package);
        copy(&packages.join(package).join("src"), &to.join("src"));
        fs::copy(
            packages.join(package).join("flick.toml"),
            to.join("flick.toml"),
        )
        .expect("manifest");
    }
    root
}

fn flick_with_std(dir: &Path, std: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .env("FLICK_STD_PATH", std)
        .env("XDG_CACHE_HOME", dir.join("cache"))
        .output()
        .expect("flick runs")
}

/// `std`'s `values.txt` in `packages` with `String.to_upper` bound to the Go
/// function of `to_lower`: a program sees which table bound it.
fn bind_to_upper_to_lower(packages: &Path) {
    let table = packages.join("std/src/go/values.txt");
    let text = fs::read_to_string(&table).expect("std's values table");
    let rebound = text.replace(
        "toUpperCase ToUpperCase(string) string",
        "toUpperCase ToLowerCase(string) string",
    );
    assert_ne!(rebound, text, "the table binds `toUpperCase`");
    fs::write(&table, rebound).expect("edit the table");
}

#[test]
#[ignore = "needs Go"]
fn an_edited_table_rebinds_a_cached_go_build() {
    let packages = packages_copy("std-bindings-edited-packages");
    let std = packages.join("std");
    let app = project(
        "std-bindings-edited-app",
        &[
            (
                "flick.toml",
                &manifest(concat!("std = \"", env!("CARGO_PKG_VERSION"), "\"\n")),
            ),
            ("src/App/Main.fl", UPPER_MAIN),
        ],
    );
    let run = |expected: &str| {
        let out = flick_with_std(&app, &std, &["run", "--offline", "--target", "go"]);
        assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
        assert_eq!(text(&out.stdout).trim(), expected);
    };
    run("AB");
    bind_to_upper_to_lower(&packages);
    run("ab");

    // a table is one input of every module: a row that the program has no use
    // of emits them all again, and the program is what it was
    let emitted = || {
        let args = ["build", "--profile", "debug", "--target", "go", "--timings"];
        let out = flick_with_std(&app, &std, &args);
        let said = String::from_utf8_lossy(&out.stderr).into_owned();
        let count = |label: &str| {
            let line = said.lines().find(|line| line.ends_with(label));
            line.and_then(|line| line.split_whitespace().next()?.parse::<u32>().ok())
        };
        (
            count(" emission units"),
            count(" emission units emitted"),
            said,
        )
    };
    emitted();
    let main = app.join("src/App/Main.fl");
    fs::write(&main, UPPER_MAIN.replace("Ab", "aB")).expect("edit the module");
    let (_, one, said) = emitted();
    assert_eq!(one, Some(1), "{said}");
    let table = std.join("src/go/values.txt");
    let text = fs::read_to_string(&table).expect("std's values table");
    let unused = text.replace("stripMargin StripMargin(", "stripMargin Trim(");
    assert_ne!(unused, text, "the table binds `stripMargin`");
    fs::write(&table, unused).expect("edit the table");
    let (units, all, said) = emitted();
    assert!(units.is_some_and(|units| units > 1), "{said}");
    assert_eq!(all, units, "{said}");
    run("ab");
}

#[test]
#[ignore = "needs Go"]
fn the_go_repl_session_binds_with_the_tables_of_its_packages() {
    let packages = packages_copy("std-bindings-repl-packages");
    bind_to_upper_to_lower(&packages);
    let dir = project("std-bindings-repl", &[]);
    fs::create_dir_all(&dir).expect("a directory to run in");
    let out = flick_with_std(
        &dir,
        &packages.join("std"),
        &["repl", "--target", "go", "--eval", "String.to_upper \"Ab\""],
    );
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    let printed = text(&out.stdout);
    assert!(printed.contains("\"ab\""), "{printed}");
}

/// A built-in official package's `[package] abi` is checked like any
/// dependency's, at the dependency of the project that brings it in.
#[test]
fn an_official_package_meets_the_backend_value_abi() {
    let packages = packages_copy("std-bindings-abi-packages");
    let stream = packages.join("stream/flick.toml");
    let written = fs::read_to_string(&stream).expect("stream's manifest");
    let requires = "abi = { \"flick.javascript-ffi\" = \">=9\" }\nflick = ";
    fs::write(&stream, written.replacen("flick = ", requires, 1)).expect("edit the manifest");
    let version = env!("CARGO_PKG_VERSION");
    let dependencies = format!("std = \"{version}\"\nstream = \"{version}\"\n");
    let main = "module App.Main exposing (main)\n\nmain : Unit ->{} Unit\nlet main () = ()\n";
    let app = project(
        "std-bindings-abi-app",
        &[
            ("flick.toml", &manifest(&dependencies)),
            ("src/App/Main.fl", main),
        ],
    );
    let out = flick_with_std(&app, &packages.join("std"), &["check", "--offline"]);
    let err = text(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert!(
        err.contains(
            "error[FLICK-F014]: package `stream` requires value ABI `flick.javascript-ffi` `>=9`"
        ),
        "{err}"
    );
    assert!(err.contains("stream = \""), "at the dependency: {err}");
}
