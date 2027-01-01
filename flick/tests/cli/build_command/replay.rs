use std::path::Path;

use super::{APP, MAIN, flick_in, project};

const FIRST: &str = " ms  backend generate #1: guest call\n";
const UNITS: &str = " ms  backend units: generate\n";
const REPLAY: &str = " ms  backend determinism replay generate #2: guest call\n";

/// What `flick <args> --timings` reports on stderr in `dir`.
fn timed(dir: &Path, args: &[&str]) -> String {
    let out = flick_in(dir, &[args, &["--timings"]].concat());
    let log = String::from_utf8(out.stderr).expect("utf-8 stderr");
    assert!(out.status.success(), "{args:?}: {log}");
    log
}

/// Only a build whose result the cache may store generates twice to
/// compare the results; the others generate once.
#[test]
fn only_a_build_that_may_be_cached_replays_its_generation() {
    let dir = project(
        "build_replay",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN)],
    );
    // TypeScript takes the whole program
    let stored = timed(&dir, &["build", "--typescript"]);
    assert!(
        stored.contains(FIRST) && stored.contains(REPLAY),
        "{stored}"
    );
    // the others do so for each of their units
    for profile in ["debug", "release"] {
        let units = timed(&dir, &["build", "--profile", profile]);
        assert!(units.contains(UNITS) && !units.contains(FIRST), "{units}");
    }
    for args in [
        &["build", "--emit-ir"][..],
        &["inspect", "App.Main", "--emit", "output"],
    ] {
        let once = timed(&dir, args);
        assert!(
            once.contains(FIRST) && !once.contains(REPLAY) && !once.contains(UNITS),
            "{args:?}: {once}"
        );
    }
    let alone = project("build_replay_alone", &[("App/Main.fl", MAIN)]);
    let once = timed(&alone, &["build", "App/Main.fl"]);
    assert!(once.contains(FIRST) && !once.contains(REPLAY), "{once}");
}
