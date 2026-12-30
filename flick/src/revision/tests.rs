use std::cell::Cell;
use std::path::{Path, PathBuf};
use std::{env, fs, process};

use flick_core::diagnostics::codes;
use flick_core::project::comparison::{Revision, Standing, functions};
use flick_core::project::{Host, definitions};
use flick_core::source::SourceMap;

#[cfg(feature = "wasm-backends")]
use super::same_packages;
use super::{Baseline, changed, git_in, run, working_tree};
use crate::command::Outcome;
use crate::commands::select;
use crate::sources::FsHost;

/// Runs `git` in `root`.
fn git(root: &Path, args: &[&str]) {
    let author = ["-c", "user.name=test", "-c", "user.email=test@example.com"];
    run(git_in(root).args(author).args(args)).expect("git runs");
}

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
    let trees = [&*top.join("old"), &root];
    let same = same_packages(trees, path, &FsHost::new(), &["package.json".to_owned()]);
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
    git(&root, &["init", "--quiet"]);
    git(&root, &["add", "."]);
    git(&root, &["commit", "--quiet", "--message", "first"]);
    assert_eq!(changed(&root).ok(), Some(false));

    fs::write(root.join("src/Other.fl"), "").expect("a new module");
    assert_eq!(changed(&root).ok(), Some(true));
    git(&root, &["add", "."]);
    assert_eq!(changed(&root).ok(), Some(true));
    git(&root, &["commit", "--quiet", "--message", "second"]);
    fs::write(&module, "second").expect("an edit");
    assert_eq!(changed(&root).ok(), Some(true));
    fs::remove_dir_all(root).expect("cleanup");
}

/// Where the functions of `Value` stand between the last commit and the
/// working tree.
fn standings(root: &Path) -> Vec<(String, Standing)> {
    let load = |host: &FsHost, root: &Path| {
        let mut sources = SourceMap::default();
        let explicit = root.to_string_lossy();
        let (project, files) = select(host, &mut sources, Some(&explicit), &[])?;
        let (diagnostics, found) = definitions(host, &mut sources, project.as_ref(), &files, None);
        Ok((found.unwrap_or_else(|| panic!("{diagnostics:?}")), files))
    };
    let host = FsHost::new();
    let explicit = root.to_string_lossy();
    let selected = select(&host, &mut SourceMap::default(), Some(&explicit), &[]);
    let project = selected.ok().and_then(|(project, _)| project);
    let baseline = Baseline::open(&project.expect("a project"), "HEAD").expect("a commit");
    let old = baseline.load(load).ok().expect("the commit checks");
    let new = working_tree(root, load)
        .ok()
        .expect("the working tree checks");
    let [old, new] = [&old, &new].map(|(definitions, selected)| Revision {
        definitions: Some(definitions),
        selected,
    });
    (functions(old, new, true).into_iter())
        .map(|function| (function.name, function.standing))
        .collect()
}

#[test]
fn a_host_file_is_read_as_each_revision_has_it() {
    let (root, module) = project("host");
    let source = "\
module Value exposing (calls, plain)

outer : Int -> Int
foreign pure outer from \"./host.mjs\" \"outer\"

helper : Int -> Int
let helper n = outer n + 1

calls : Int -> Int
let calls n = helper n + 2

plain : Int -> Int
let plain n = n + 1
";
    fs::write(&module, source).expect("a module");
    let file = root.join("src/host.mjs");
    let first = "export const outer = (n) => n;\n";
    fs::write(&file, first).expect("a host file");
    git(&root, &["init", "--quiet"]);
    git(&root, &["add", "."]);
    git(&root, &["commit", "--quiet", "--message", "first"]);
    let expected = |calls| {
        let plain = ("plain".to_owned(), Standing::Unchanged);
        vec![("calls".to_owned(), calls), plain]
    };
    assert_eq!(standings(&root), expected(Standing::Unchanged));
    fs::write(&file, first.replace("=> n", "=> n + 1")).expect("an edit");
    assert_eq!(standings(&root), expected(Standing::Affected));
    fs::remove_file(&file).expect("removed");
    assert_eq!(standings(&root), expected(Standing::Affected));
    fs::remove_dir_all(root).expect("cleanup");
}
