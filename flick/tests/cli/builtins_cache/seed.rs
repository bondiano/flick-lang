//! The files of the built-in modules a release brings beside its packages.

use super::*;

/// Whether `flick` with `arguments` in `dir` checks and lowers the built-in
/// modules, on an empty cache beside the release `seed`.
fn checks(dir: &Path, seed: &Path, arguments: &[&str]) -> (bool, bool) {
    let cache = seed.join("cache");
    for made in [cache.clone(), dir.join(".flick")] {
        let _ = fs::remove_dir_all(made);
    }
    let out = flick(dir, &cache)
        .arg("--timings")
        .args(arguments)
        .env("FLICK_SEED_DIR", seed)
        .output()
        .expect("flick runs");
    assert!(out.status.success(), "{out:?}");
    let log = String::from_utf8(out.stderr).expect("UTF-8");
    (
        log.contains("built-in modules checked"),
        log.contains("built-in modules lowered"),
    )
}

fn flick(dir: &Path, cache: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_flick"));
    command
        .current_dir(dir)
        .env(
            "FLICK_STD_PATH",
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std"),
        )
        .env("XDG_CACHE_HOME", cache);
    command
}

#[test]
fn a_first_run_reads_what_the_release_brings() {
    let app = project(
        "builtins_seed/app",
        &[
            (
                "flick.toml",
                // the package `flick new` declares
                concat!(
                    "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n",
                    "[dependencies]\nstd = \"",
                    env!("CARGO_PKG_VERSION"),
                    "\"\n"
                ),
            ),
            (
                "src/App/Main.fl",
                "module App.Main exposing (x)\nx : Int\nlet x = 1\n",
            ),
        ],
    );
    let outside = app.parent().expect("a directory").to_path_buf();
    let seed = outside.join("seed");
    let made = flick(&outside, &outside.join("release"))
        .args(["prepare-builtins", "--seed"])
        .arg(seed.join("builtins"))
        .output()
        .expect("flick runs");
    assert!(made.status.success(), "{made:?}");

    let repl: &[&str] = &["repl", "--eval", "1 + 1"];
    assert_eq!(checks(&outside, &seed, repl), (false, false));
    assert_eq!(checks(&app, &seed, &["build"]), (false, false));

    // a file cut short is no file of the release
    for entry in fs::read_dir(seed.join("builtins")).expect("the files") {
        let path = entry.expect("an entry").path();
        let bytes = fs::read(&path).expect("a file of the release");
        fs::write(&path, &bytes[..bytes.len() / 2]).expect("write");
    }
    assert_eq!(checks(&outside, &seed, repl), (true, true));
}
