use std::cell::Cell;
use std::path::{Path, PathBuf};
use std::{env, fs, process};

use flick_core::diagnostics::codes;
use flick_core::project::Host;

use super::working_tree;
use crate::command::Outcome;
use crate::sources::FsHost;

/// A project with one module, `Value`.
fn project(name: &str) -> (PathBuf, PathBuf) {
    let root = env::temp_dir().join(format!("flick-coherent-{name}-{}", process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(root.join("src")).expect("a project");
    let config = "schema-version = 1\n[project]\nkind = \"lib\"\n";
    fs::write(root.join("flick.toml"), config).expect("a manifest");
    let module = root.join("src/Value.fl");
    fs::write(&module, "first").expect("a module");
    (root, module)
}

fn read(host: &FsHost, path: &Path) -> String {
    String::from_utf8(host.read(path).expect("a file")).expect("a text")
}

#[test]
fn an_edit_while_the_working_tree_is_read_starts_it_again() {
    let (root, module) = project("edit");
    let runs = Cell::new(0);
    let seen = working_tree(&root, |host, _| {
        runs.set(runs.get() + 1);
        let before = read(host, &module);
        if runs.get() == 1 {
            fs::write(&module, "second").expect("an edit");
        }
        Ok::<_, Outcome>([before, read(host, &module)])
    });
    assert_eq!(seen.ok(), Some(["second", "second"].map(str::to_owned)));
    assert_eq!(runs.get(), 2);
    fs::remove_dir_all(root).expect("cleanup");
}

#[test]
fn a_result_of_files_that_keep_changing_is_an_error() {
    let (root, _) = project("moving");
    let runs = Cell::new(0);
    // no file that was read changes: the project gets others
    let seen = working_tree(&root, |_, root| {
        runs.set(runs.get() + 1);
        let added = root.join(format!("src/Added{}.fl", runs.get()));
        fs::write(added, "").expect("a new module");
        Ok::<_, Outcome>(())
    });
    let outcome = seen.expect_err("no state to report");
    assert_eq!(outcome.diagnostics.len(), 1);
    assert_eq!(outcome.diagnostics[0].code, codes::P025);
    assert!(outcome.diagnostics[0].message.contains("kept changing"));
    fs::remove_dir_all(root).expect("cleanup");
}
