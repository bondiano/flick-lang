//! A command that reads the IR of the built-in modules lowers them in the
//! pass that checks them.

use std::collections::BTreeMap;

use super::*;

const MANIFEST: &str = concat!(
    "schema-version = 1\n\n[project]\nkind = \"lib\"\n",
    crate::official_packages!()
);
const MAIN: &str = "module App.Main exposing (x)\n\nx : Int\nlet x = 1\n";

fn run(app: &Path, std: &Path, cache: &Path, arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(arguments)
        .current_dir(app)
        .env("FLICK_STD_PATH", std)
        .env("XDG_CACHE_HOME", cache)
        .output()
        .expect("flick runs")
}

#[test]
fn a_std_that_does_not_check_is_the_same_diagnostic_when_it_is_lowered() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("builtins_one_pass_unfit");
    let _ = fs::remove_dir_all(&root);
    let std = copy_packages(&root);
    let markdown = std.join("src/Markdown.fl");
    let text = fs::read_to_string(&markdown).expect("Markdown.fl");
    fs::write(&markdown, text + "\nbroken : Int\nlet broken = \"text\"\n").expect("write");
    let app = project(
        "builtins_one_pass_unfit/app",
        &[("flick.toml", MANIFEST), ("src/App/Main.fl", MAIN)],
    );
    let error = |arguments: &[&str]| {
        let out = run(&app, &std, &root.join("cache"), arguments);
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        let stderr = String::from_utf8(out.stderr).expect("UTF-8");
        (stderr.lines())
            .find(|line| line.starts_with("error"))
            .map(str::to_owned)
    };
    let checked = error(&["check"]);
    assert!(checked.as_ref().is_some_and(|e| e.contains("FLICK-P043")));
    assert_eq!(error(&["build"]), checked);
    assert_eq!(error(&["repl", "--eval", "1"]), checked);
}

#[test]
fn one_pass_saves_the_files_a_check_and_a_later_build_save() {
    let app = project(
        "builtins_one_pass",
        &[("flick.toml", MANIFEST), ("src/App/Main.fl", MAIN)],
    );
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    let saved = |cache: &str, commands: &[&[&str]]| -> BTreeMap<_, _> {
        let cache = app.join(cache);
        for command in commands {
            let out = run(&app, &std, &cache, command);
            assert!(out.status.success(), "{out:?}");
        }
        fs::read_dir(cache.join("flick"))
            .expect("the cache")
            .map(|entry| entry.expect("an entry").path())
            .filter(|path| path.is_file())
            .map(|path| {
                let bytes = fs::read(&path).expect("a saved file");
                (path.file_name().expect("a name").to_owned(), bytes)
            })
            .collect()
    };
    let repl: &[&str] = &["repl", "--eval", "1"];
    let apart = saved("apart", &[&["check"], repl]);
    let at_once = saved("at-once", &[repl]);
    assert!(at_once.len() >= 2, "{:?}", at_once.keys());
    for (name, bytes) in &at_once {
        assert!(apart.get(name) == Some(bytes), "{} differs", name.display());
    }
}
