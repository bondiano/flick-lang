use std::cell::Cell;
use std::path::{Path, PathBuf};
use std::{env, fs, process};

use flick_core::diagnostics::codes;
use flick_core::project::Host;

#[cfg(feature = "wasm-backends")]
use super::same_packages;
use super::{changed, git_in, run, working_tree};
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

/// The files of two trees, each a name and its text.
#[cfg(feature = "wasm-backends")]
fn asks_for_the_same(name: &str, old: &[(&str, &str)], new: &[(&str, &str)]) -> bool {
    let top = env::temp_dir().join(format!("flick-packages-{name}-{}", process::id()));
    let _ = fs::remove_dir_all(&top);
    for (tree, files) in [("old", old), ("new", new)] {
        fs::create_dir_all(top.join(tree).join("apps/web")).expect("a project");
        for (path, text) in files {
            fs::write(top.join(tree).join(path), text).expect("a file");
        }
    }
    let (path, root) = (Path::new("apps/web/"), top.join("new/apps/web"));
    let same = same_packages(&top.join("old"), path, &root, &["package.json".to_owned()]);
    fs::remove_dir_all(top).expect("cleanup");
    same
}

#[cfg(feature = "wasm-backends")]
#[test]
fn packages_are_the_same_with_the_same_manifest_and_every_lock_file() {
    let manifest = ("apps/web/package.json", "{}");
    let own = ("apps/web/package-lock.json", "1");
    let workspace = ("pnpm-lock.yaml", "1");
    let all = [manifest, own, workspace];
    let same = |name, new: &[(&str, &str)]| asks_for_the_same(name, &all, new);

    // the lock file of Flick is of other packages, a manifest above of others too
    let others = [("apps/web/flick.lock", "2"), ("package.json", "2")];
    assert!(same("equal", &[&all[..], &others].concat()));
    assert!(!same(
        "manifest",
        &[("apps/web/package.json", "{ }"), own, workspace]
    ));
    assert!(!same(
        "own",
        &[manifest, ("apps/web/package-lock.json", "2"), workspace]
    ));
    assert!(!same(
        "workspace",
        &[manifest, own, ("pnpm-lock.yaml", "2")]
    ));
    assert!(!same("removed", &[manifest, own]));
    assert!(!same(
        "added",
        &[manifest, own, workspace, ("yarn.lock", "1")]
    ));
}

#[test]
fn a_file_git_does_not_track_is_a_change_too() {
    let (root, module) = project("dirty");
    let git = |args: &[&str]| run(git_in(&root).args(args)).expect("git runs");
    git(&["init", "--quiet"]);
    git(&["add", "."]);
    let author = ["-c", "user.name=test", "-c", "user.email=test@example.com"];
    git(&[&author[..], &["commit", "--quiet", "--message", "first"]].concat());
    assert_eq!(changed(&root).ok(), Some(false));

    fs::write(root.join("src/Other.fl"), "").expect("a new module");
    assert_eq!(changed(&root).ok(), Some(true));
    git(&["add", "."]);
    assert_eq!(changed(&root).ok(), Some(true));
    git(&[&author[..], &["commit", "--quiet", "--message", "second"]].concat());
    fs::write(&module, "second").expect("an edit");
    assert_eq!(changed(&root).ok(), Some(true));
    fs::remove_dir_all(root).expect("cleanup");
}
