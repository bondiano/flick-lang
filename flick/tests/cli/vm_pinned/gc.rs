//! `flick store gc`: what no pinned program needs goes, and every pinned
//! program still runs, also when builds pin into the store meanwhile.

use std::collections::BTreeMap;
use std::process::{Command, Output};

use super::*;

const LIB: &str = "module Main exposing (main, answer)

import Host
import Platform
import Greet

answer : Int -> Int
let answer n = n + 1

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line Greet.greeting
";

fn gc(dir: &Path, store: &Path, flags: &[&str]) -> Output {
    let store = store.to_str().expect("a UTF-8 path");
    let mut args = vec!["store", "gc", "--store", store];
    args.extend(flags);
    flick_no_path(dir, &args)
}

/// The roots and code references `flick build --store` prints, by name.
fn names(printed: &str) -> BTreeMap<String, String> {
    (printed.lines())
        .filter_map(|line| line.split_once(' '))
        .map(|(name, address)| (name.to_owned(), address.to_owned()))
        .collect()
}

fn build(dir: &Path, store: &Path) -> BTreeMap<String, String> {
    let store = store.to_str().expect("a UTF-8 path");
    let out = flick_no_path(dir, &["build", "--target", "vm", "--store", store]);
    assert!(out.status.success(), "{}", stderr(&out));
    names(&stdout(&out))
}

/// The file names of every object and record, sorted.
fn everything(store: &Path) -> Vec<PathBuf> {
    let mut files: Vec<_> = ["cas/v1/objects", "actions/v1"]
        .into_iter()
        .flat_map(|dir| fs::read_dir(store.join(dir)).expect("a store"))
        .flat_map(|shard| fs::read_dir(shard.expect("a shard").path()).expect("files"))
        .map(|file| file.expect("a file").path())
        .collect();
    files.sort();
    files
}

/// Two builds share `Main.answer`, whose image is recorded for the later
/// one. When that one is given up, the earlier one still runs, whole and by
/// the shared code, and what only the later one needed is gone.
#[test]
fn giving_up_a_program_keeps_what_another_needs() {
    let dir = project(
        "vm_pinned_gc",
        &[
            ("flick.toml", MANIFEST),
            ("src/Main.fl", LIB),
            ("src/Greet.fl", &greet("first")),
        ],
    );
    let store = dir.with_file_name("vm_pinned_gc_store");
    let _ = fs::remove_dir_all(&store);
    let nowhere = gc(&dir, &store, &[]);
    assert_eq!(nowhere.status.code(), Some(1));
    assert!(stderr(&nowhere).contains("no program was pinned there"));
    assert!(!store.exists(), "a mistyped store is not made");

    let first = build(&dir, &store);
    let alone = everything(&store);
    fs::write(dir.join("src/Greet.fl"), greet("second")).expect("a new greeting");
    let second = build(&dir, &store);
    let answer = &first["Main.answer"];
    assert_eq!(*answer, second["Main.answer"], "the same code");
    let both = everything(&store);

    let kept = gc(&dir, &store, &[]);
    assert!(kept.status.success(), "{}", stderr(&kept));
    assert_eq!(everything(&store), both, "a build leaves no garbage");
    let listed = names(&stdout(&kept));
    for root in [&first["main"], &second["main"]] {
        assert_eq!(listed[root], "Main");
    }

    let one = gc(&dir, &store, &["--unpin", &second["main"]]);
    assert!(one.status.success(), "{}", stderr(&one));
    assert_eq!(everything(&store), alone, "as before the second build");
    let (code, out, _) = run(&dir, &store, &first["main"], &[]);
    assert_eq!((code, out.as_str()), (Some(0), "first\n"));
    let (code, _, err) = run(&dir, &store, &second["main"], &[]);
    assert_eq!(code, Some(1));
    assert!(err.contains("which the store lacks"), "{err}");
    let store_text = store.to_str().expect("a UTF-8 path");
    let called = flick_no_path(
        &dir,
        &[
            "run", "--target", "vm", "--store", store_text, "--code", answer, "--", "41",
        ],
    );
    assert_eq!(stdout(&called), "42\n", "{}", stderr(&called));

    let again = gc(&dir, &store, &["--unpin", &second["main"]]);
    assert_eq!(again.status.code(), Some(1));
    assert!(
        stderr(&again).contains("pins no program"),
        "{}",
        stderr(&again)
    );
    let over = gc(&dir, &store, &["--max-size", "1000"]);
    assert_eq!(over.status.code(), Some(1));
    assert!(
        stderr(&over).contains("more than 1000"),
        "{}",
        stderr(&over)
    );
    assert_eq!(everything(&store), alone, "a pinned program stays");
}

/// Two builds pin into one store while collections run one after another.
/// Each collection waits for nobody and either runs alone or says the store
/// is in use, and both programs are whole at the end.
#[test]
fn collections_beside_builds_break_neither() {
    let store = Path::new(env!("CARGO_TARGET_TMPDIR")).join("vm_pinned_gc_race_store");
    let _ = fs::remove_dir_all(&store);
    let dirs = ["one", "two"].map(|name| {
        let dir = project(
            &format!("vm_pinned_gc_race_{name}"),
            &[
                ("flick.toml", MANIFEST),
                ("src/Main.fl", MAIN),
                ("src/Greet.fl", &greet(name)),
            ],
        );
        (name, dir)
    });
    let mut builds = dirs.each_ref().map(|(_, dir)| {
        Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(["build", "--target", "vm", "--store"])
            .arg(&store)
            .current_dir(dir)
            .spawn()
            .expect("flick runs")
    });
    let (mut alone, mut in_use) = (0, 0);
    while (builds.iter_mut()).any(|build| build.try_wait().expect("a build").is_none()) {
        let out = gc(&dirs[0].1, &store, &[]);
        let why = stderr(&out);
        if out.status.success() {
            alone += 1;
        } else if why.contains("is using it") {
            in_use += 1;
        } else {
            assert!(why.contains("no program was pinned there"), "{why}");
        }
    }
    eprintln!("{alone} collections alone, {in_use} beside a lease");
    for build in &mut builds {
        assert!(build.wait().expect("a build").success());
    }
    let roots = dirs.each_ref().map(|(name, dir)| (name, pin(dir, &store)));
    let last = gc(&dirs[0].1, &store, &[]);
    assert!(last.status.success(), "{}", stderr(&last));
    for (name, root) in roots {
        let (code, out, err) = run(&dirs[0].1, &store, &root, &[]);
        assert_eq!((code, out), (Some(0), format!("{name}\n")), "{err}");
    }
}
