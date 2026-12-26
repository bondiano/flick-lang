//! The files of the built-in modules a release brings beside its packages.

use super::*;

/// What the first `flick repl` on an empty cache says it did.
fn first_run(app: &Path, std: &Path, seed: &Path) -> String {
    let cache = app.join("cache");
    let _ = fs::remove_dir_all(&cache);
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["--timings", "repl", "--eval", "1 + 1"])
        .current_dir(app)
        .env("FLICK_STD_PATH", std)
        .env("FLICK_SEED_DIR", seed)
        .env("XDG_CACHE_HOME", &cache)
        .output()
        .expect("flick runs");
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stderr).expect("UTF-8")
}

#[test]
fn the_first_run_reads_what_the_release_brings() {
    let app = project("builtins_seed", &[("notes.txt", "no project")]);
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    let seed = app.join("seed");
    let made = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["prepare-builtins", "--seed"])
        .arg(seed.join("builtins"))
        .current_dir(&app)
        .env("FLICK_STD_PATH", &std)
        .env("XDG_CACHE_HOME", app.join("release"))
        .output()
        .expect("flick runs");
    assert!(made.status.success(), "{made:?}");
    let files: Vec<_> = fs::read_dir(seed.join("builtins"))
        .expect("the files of the release")
        .map(|entry| entry.expect("an entry").path())
        .collect();
    assert_eq!(files.len(), 3, "{files:?}");

    let checks = |log: &str| {
        (
            log.contains("built-in modules checked"),
            log.contains("built-in modules lowered"),
        )
    };
    assert_eq!(checks(&first_run(&app, &std, &seed)), (false, false));

    // a file cut short is no file of the release
    for path in &files {
        let bytes = fs::read(path).expect("a file of the release");
        fs::write(path, &bytes[..bytes.len() / 2]).expect("write");
    }
    assert_eq!(checks(&first_run(&app, &std, &seed)), (true, true));
}
