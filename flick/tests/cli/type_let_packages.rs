//! An exported `type let` whose answer comes from a private helper, used by
//! a consumer through a path dependency: `flick check`, `flick build` and
//! `flick prove` take its answer from the provider, the helper's name stays
//! private, and changing only the helper changes what the consumer proves.

use std::fs;
use std::path::Path;

use crate::common::{flick_in, project};

const PROVIDER: &str = "schema-version = 1\n\n[project]\nkind = \"lib\"\n";

const CONSUMER: &str = "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n[dependencies]\nflags = { path = \"../lib\" }\n";

const FLAGS: &str = "module Lib.Flags exposing (Truth(..), Verdict(..), Flag)

kind Truth = Yes | No

type Verdict (v : Truth) = Verdict

type Helper : Truth -> Truth
type let Helper t = if t then No else Yes

type Flag : Truth
type let Flag = Helper Yes
";

const ROOT: &str = "module App.Root exposing (agree)

import Lib.Flags exposing (Truth(..), Verdict(..), Flag)

agree : Verdict Flag -> Verdict No
let agree v = v
";

/// The proof #1373 replays from the provider's artifact.
const PROOF: &str = "module App.FlagProof exposing (..)

import Lib.Flags exposing (Truth(..), Verdict(..), Flag)

proof flag_is_no where same_type (Verdict Flag) (Verdict No) = refl
";

fn run(dir: &Path, args: &[&str]) -> (bool, String) {
    let out = flick_in(dir, args);
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn a_consumer_takes_the_answer_of_a_private_helper_from_its_provider() {
    let dir = project(
        "type_let_packages",
        &[
            ("lib/flick.toml", PROVIDER),
            ("lib/src/Lib/Flags.fl", FLAGS),
            ("app/flick.toml", CONSUMER),
            ("app/src/App/Root.fl", ROOT),
            ("app/proofs/App/FlagProof.fl", PROOF),
        ],
    );
    let app = dir.join("app");
    for args in [&["check"][..], &["build"], &["prove"]] {
        let (ok, stderr) = run(&app, args);
        assert!(ok, "`flick {}`: {stderr}", args[0]);
    }
    let root = app.join("src/App/Root.fl");
    fs::write(&root, ROOT.replace("Flag)", "Flag, Helper)")).expect("write");
    let (ok, stderr) = run(&app, &["check"]);
    assert!(
        !ok && stderr.contains("Helper"),
        "the helper is private: {stderr}"
    );
    fs::write(&root, ROOT).expect("write");
    // only the helper changes, so `Flag` is `Yes`
    let flags = dir.join("lib/src/Lib/Flags.fl");
    fs::write(&flags, FLAGS.replace("if t then No else Yes", "t")).expect("write");
    let (ok, stderr) = run(&app, &["check"]);
    assert!(
        !ok && stderr.contains("FLICK-T003"),
        "the old answer is refused: {stderr}"
    );
    let (ok, stderr) = run(&app, &["prove"]);
    assert!(!ok, "the old proof fails: {stderr}");
}
