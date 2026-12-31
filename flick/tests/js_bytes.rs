//! `Bytes` that cross a JavaScript binding are a `Uint8Array` of the host's
//! own, and what a host gives is copied: neither side sees a later write of
//! the other or the rest of a larger buffer.
//!
//! Ignored by default because it runs Node; runs in `just e2e-tests`.

mod common;

use std::process::Command;

use common::{APP, flick_in, project};

const HOST: &str = include_str!("js_bytes/host.mjs");
const MAIN: &str = include_str!("js_bytes/Main.fl");

const EXPECTED: &str = "\
whole=Uint8Array [1,2,3,4] at 0 of 4
slice=Uint8Array [2,3] at 0 of 2
empty=Uint8Array [] at 0 of 0
list=Uint8Array [2,3] at 0 of 2; Uint8Array [1,2,3,4] at 0 of 4
field=part Uint8Array [2,3] at 0 of 2
optional=Uint8Array [2,3] at 0 of 2, nothing
kept=Uint8Array [9,9,9,9] at 0 of 4, here [1, 2, 3, 4]
callback=3
given=[1, 2, 3] [[90], [91]] Some [92, 93]
none=true
pooled=[97, 98, 99] Uint8Array [97,98,99] at 0 of 3
view=[8, 9]
same=[2, 3]
tracking=[4, 4, 4] | [4, 4, 4]
empty=[] | []
shared=[6, 6] | [6, 6]
detached=DETACHED | DETACHED
cut off=DETACHED | DETACHED
cut off view=DETACHED | DETACHED
words=OTHER | OTHER
list=OTHER | OTHER
";

const DETACHED: &str =
    "TypeError: the bytes of the host are gone: their buffer was detached or cut off";
const OTHER: &str = "TypeError: `Bytes` come from a `Uint8Array` or a `DataView`";

#[test]
#[ignore = "runs JS builds and Node; run `just e2e-tests`"]
fn bytes_are_copied_both_ways() {
    let expected = EXPECTED
        .replace("DETACHED", DETACHED)
        .replace("OTHER", OTHER);
    for runtime in ["rt", "effect"] {
        let config = format!("{APP}\n[target.js]\nruntime = \"{runtime}\"\n");
        let root = project(
            &format!("js_bytes_{runtime}"),
            &[
                ("flick.toml", &config),
                ("src/App/Main.fl", MAIN),
                ("src/App/host.mjs", HOST),
            ],
        );
        for profile in ["debug", "release"] {
            let build = flick_in(&root, &["build", "--target", "js", "--profile", profile]);
            let err = String::from_utf8_lossy(&build.stderr);
            assert!(build.status.success(), "{runtime} {profile}:\n{err}");
            let run = Command::new("node")
                .arg(root.join("dist/flick-main.js"))
                .current_dir(&root)
                .output()
                .expect("node executes");
            let err = String::from_utf8_lossy(&run.stderr);
            assert!(run.status.success(), "{runtime} {profile}:\n{err}");
            assert_eq!(
                String::from_utf8_lossy(&run.stdout),
                expected,
                "{runtime} {profile}"
            );
        }
    }
}
