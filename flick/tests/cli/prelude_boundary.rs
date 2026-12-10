//! The fixtures of `tests/boundary/` that pin the language boundary of
//! `docs/architecture/prelude-boundary.md`: a project that declares no
//! package, one that declares `std`, and variants that name what their graph
//! lacks. A module of `std`, `List` among them, or a name that left the
//! language's `Prelude` for `std`, without `std` declared, is an error, as is
//! a module outside `Std.Prelude` without its `import`. The language-only
//! fixtures also run with every implicit package empty, which is what a
//! project without dependencies gets after the cutover; one of them names
//! its own modules like modules of `std`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Output};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

use flick_core::implicit_packages::IMPLICIT_PACKAGES;

use crate::common::{flick_in, project};

const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../tests/boundary");

/// Tests run in parallel, in one process or in several, and may copy the same
/// fixture: each copy gets its own directory.
static COPIES: AtomicUsize = AtomicUsize::new(0);

/// A copy of `tests/boundary/<name>` in the target's temporary directory, its
/// path dependency on `std` made absolute so it resolves from there.
fn fixture(name: &str) -> PathBuf {
    fn files(dir: &Path, root: &Path, out: &mut Vec<(String, String)>) {
        for entry in fs::read_dir(dir).expect("read the fixture") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                files(&path, root, out);
            } else {
                let relative = path.strip_prefix(root).expect("inside the fixture");
                let text = fs::read_to_string(&path).expect("a text file");
                out.push((relative.to_string_lossy().into_owned(), text));
            }
        }
    }
    let root = Path::new(FIXTURES).join(name);
    let std_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    let mut contents = Vec::new();
    files(&root, &root, &mut contents);
    for (file, text) in &mut contents {
        if file == "flick.toml" {
            *text = text.replace("../../../packages/std", &std_dir.to_string_lossy());
        }
    }
    let borrowed: Vec<(&str, &str)> = (contents.iter())
        .map(|(file, text)| (file.as_str(), text.as_str()))
        .collect();
    // nextest runs each test in a process of its own, which counts from zero
    let copy = COPIES.fetch_add(1, Ordering::Relaxed);
    project(
        &format!("boundary-{name}-{}-{copy}", process::id()),
        &borrowed,
    )
}

fn expected(name: &str, file: &str) -> String {
    fs::read_to_string(Path::new(FIXTURES).join(name).join(file)).expect("the expected output")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// The lines `echo` wrote: each starts with the module and line it stands on.
fn echoed(out: &Output) -> String {
    let mut lines = String::new();
    for line in text(&out.stderr).lines() {
        if line.starts_with("App.Main:") {
            lines.push_str(line);
            lines.push('\n');
        }
    }
    lines
}

#[test]
fn boundary_fixtures_check_offline() {
    for name in ["prelude-only", "std-explicit"] {
        let out = flick_in(fixture(name), &["check", "--offline"]);
        assert_eq!(out.status.code(), Some(0), "{name}: {}", text(&out.stderr));
    }
}

#[test]
fn a_module_of_std_needs_std_declared() {
    let out = flick_in(fixture("prelude-only-std-module"), &["check", "--offline"]);
    let err = text(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert!(
        err.contains(
            "error[FLICK-R021]: module `Duration` belongs to the package `std`, which is not declared"
        ),
        "{err}"
    );
    let fix = format!(
        "add `std = \"{}\"` to `[dependencies]`",
        flick_core::VERSION
    );
    assert!(err.contains(&fix), "{err}");
}

#[test]
fn a_library_module_needs_std_declared() {
    let out = flick_in(
        fixture("prelude-only-library-name"),
        &["check", "--offline"],
    );
    let err = text(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert!(
        err.contains(
            "error[FLICK-R021]: module `List` belongs to the package `std`, which is not declared"
        ),
        "{err}"
    );
    assert!(err.contains("add `std = \""), "{err}");
}

#[test]
fn a_name_that_left_the_prelude_needs_std_declared() {
    let out = flick_in(fixture("prelude-only-moved-name"), &["check", "--offline"]);
    let err = text(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert!(
        err.contains(
            "error[FLICK-R021]: `identity` belongs to the package `std`, which is not declared"
        ),
        "{err}"
    );
    let fix = format!(
        "add `std = \"{}\"` to `[dependencies]`",
        flick_core::VERSION
    );
    assert!(err.contains(&fix), "{err}");
}

#[test]
fn a_module_of_std_needs_its_import() {
    let out = flick_in(
        fixture("std-explicit-missing-import"),
        &["check", "--offline"],
    );
    let err = text(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert!(
        err.contains("error[FLICK-R022]: module `Duration` of the package `std` is not imported"),
        "{err}"
    );
    assert!(err.contains("help: add `import Duration`"), "{err}");
}

#[test]
fn std_fixture_runs_on_the_vm() {
    let out = flick_in(
        fixture("std-explicit"),
        &["run", "--offline", "--target", "vm"],
    );
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    assert_eq!(
        text(&out.stdout),
        expected("std-explicit", "expected.stdout")
    );
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn boundary_fixtures_run_on_js() {
    let language = flick_in(
        fixture("prelude-only"),
        &["run", "--offline", "--target", "js"],
    );
    assert_eq!(
        language.status.code(),
        Some(0),
        "{}",
        text(&language.stderr)
    );
    assert_eq!(text(&language.stdout), "");
    assert_eq!(
        echoed(&language),
        expected("prelude-only", "expected.stderr")
    );

    let library = flick_in(
        fixture("std-explicit"),
        &["run", "--offline", "--target", "js"],
    );
    assert_eq!(library.status.code(), Some(0), "{}", text(&library.stderr));
    assert_eq!(
        text(&library.stdout),
        expected("std-explicit", "expected.stdout")
    );
}

/// A tree whose implicit packages are all empty, made once per process;
/// `FLICK_STD_PATH` names its `std` and finds the others beside it.
fn empty_implicit_packages() -> &'static Path {
    static STD: OnceLock<PathBuf> = OnceLock::new();
    STD.get_or_init(|| {
        let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("boundary-empty-packages");
        let packages = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages");
        for name in IMPLICIT_PACKAGES {
            let dir = root.join(name);
            fs::create_dir_all(dir.join("src")).expect("a package directory");
            fs::copy(
                packages.join(name).join("flick.toml"),
                dir.join("flick.toml"),
            )
            .expect("the package manifest");
            fs::write(dir.join("src/modules.txt"), "").expect("an empty module list");
        }
        root.join(IMPLICIT_PACKAGES[0])
    })
}

/// `flick args` in `dir` with the language package alone.
fn language_only(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .env("FLICK_STD_PATH", empty_implicit_packages())
        .output()
        .expect("flick runs")
}

#[test]
fn language_only_fixtures_check_and_run_without_std() {
    let language = fixture("prelude-only");
    let out = language_only(&language, &["check", "--offline"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    let run = language_only(&language, &["run", "--offline", "--target", "vm"]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run.stderr));
    assert_eq!(text(&run.stdout), "");
    assert_eq!(echoed(&run), expected("prelude-only", "expected.stderr"));

    let escape = language_only(&fixture("prelude-only-escape"), &["check", "--offline"]);
    let err = text(&escape.stderr);
    assert_eq!(escape.status.code(), Some(1), "{err}");
    assert!(err.contains("error[FLICK-G002]"), "{err}");
}

#[test]
#[ignore = "needs Node and Go"]
fn language_only_fixture_runs_on_js_and_go_without_std() {
    let language = fixture("prelude-only");
    for target in ["js", "go"] {
        let out = language_only(&language, &["run", "--offline", "--target", target]);
        assert_eq!(
            out.status.code(),
            Some(0),
            "{target}: {}",
            text(&out.stderr)
        );
        assert_eq!(text(&out.stdout), "", "{target}");
        assert_eq!(
            echoed(&out),
            expected("prelude-only", "expected.stderr"),
            "{target}"
        );
    }
}

/// `flick run` of the fixture `prelude-only-homonyms` on `target` in
/// `profile`, with the language package alone, and what it echoed.
fn homonyms(target: &str, profile: &str) -> String {
    let dir = fixture("prelude-only-homonyms");
    let args = ["run", "--offline", "--target", target, "--profile", profile];
    let out = language_only(&dir, &args);
    let at = format!("{target} {profile}");
    assert_eq!(out.status.code(), Some(0), "{at}: {}", text(&out.stderr));
    echoed(&out)
}

/// A project's own modules named like modules of `std`, `List`, `String`,
/// `Int`, `Json` and `HashMap`, are ordinary code: no fast path, fusion or
/// folding takes their functions for std's.
#[test]
fn own_modules_named_like_std_ones_are_ordinary_on_the_vm() {
    let expected = expected("prelude-only-homonyms", "expected.stderr");
    for profile in ["debug", "release"] {
        assert_eq!(homonyms("vm", profile), expected, "vm {profile}");
    }
}

#[test]
#[ignore = "needs Node and Go"]
fn own_modules_named_like_std_ones_are_ordinary_on_js_and_go() {
    let expected = expected("prelude-only-homonyms", "expected.stderr");
    for target in ["js", "go"] {
        for profile in ["debug", "release"] {
            assert_eq!(homonyms(target, profile), expected, "{target} {profile}");
        }
    }
}
