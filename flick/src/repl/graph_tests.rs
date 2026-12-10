//! A backend or `:compare` session sees the packages the project it opens in
//! declares, and outside a project the language with `std`.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::{env, fs, process};

use flick_core::diagnostics::codes;
use flick_core::repl::Session;

use super::backend_prepare::attach_graph;

fn package(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../packages")
        .join(name)
}

fn fresh(label: &str) -> PathBuf {
    let dir = env::temp_dir().join(format!("flick-repl-graph-{}-{label}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).expect("a project directory");
    dir
}

/// A library project in `dir` that declares the official packages `names`.
fn project(dir: &Path, names: &[&str]) {
    let mut dependencies = String::new();
    for name in names {
        let dir = package(name).display().to_string();
        let _ = writeln!(dependencies, "{name} = {{ path = {dir:?} }}");
    }
    let manifest = format!(
        "schema-version = 1\n\n[package]\nname = \"demo\"\nversion = \"0.1.0\"\n\n[project]\nkind = \"lib\"\n\n[dependencies]\n{dependencies}"
    );
    fs::write(dir.join("flick.toml"), manifest).expect("a manifest");
}

fn opened(dir: &Path, target: &str) -> Session {
    let mut session = Session::with_target(target);
    attach_graph(&mut session, dir);
    session
}

fn undeclared(session: &mut Session, phrase: &str) -> bool {
    session
        .enter(phrase)
        .err()
        .is_some_and(|errors| errors.iter().any(|d| d.code == codes::R021))
}

#[test]
fn a_session_in_a_project_sees_what_its_manifest_declares() {
    let dir = fresh("declared");
    project(&dir, &["std"]);
    let mut session = opened(&dir, "js");
    assert!(session.enter("List.map (+ 1) [1, 2]").is_ok());
    assert!(undeclared(&mut session, "import Http.Method"));

    project(&dir, &["std", "stream", "http"]);
    let mut session = opened(&dir, "js");
    let imported = session.enter("import Http.Method").map(|_| ());
    assert_eq!(imported.map_err(|e| e.len()), Ok(()));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_session_outside_a_project_sees_std_with_its_prelude() {
    let dir = fresh("loose");
    let mut session = opened(&dir, "vm");
    // `identity` comes with `Std.Prelude`
    assert!(session.enter("identity (List.length [1, 2])").is_ok());
    assert!(undeclared(&mut session, "import Http.Method"));
    let _ = fs::remove_dir_all(&dir);
}
