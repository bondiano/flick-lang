//! The fixtures of `tests/boundary/` that pin the language boundary of
//! `docs/architecture/prelude-boundary.md`: a project that declares no
//! package, one that declares `std`, and a variant of each that names what
//! its graph lacks. The variants still check while the compiler makes every
//! built-in module ambient; the cutover turns them into errors.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;

use crate::common::{flick_in, project};

const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../tests/boundary");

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
    project(&format!("boundary-{name}"), &borrowed)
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
    for name in [
        "prelude-only",
        "std-explicit",
        // Pinned old behavior: today `List` and `Duration` are ambient. After
        // the cutover the first needs `std` in `flick.toml` and the second
        // `import Duration`.
        "prelude-only-library-name",
        "std-explicit-missing-import",
    ] {
        let out = flick_in(fixture(name), &["check", "--offline"]);
        assert_eq!(out.status.code(), Some(0), "{name}: {}", text(&out.stderr));
    }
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
