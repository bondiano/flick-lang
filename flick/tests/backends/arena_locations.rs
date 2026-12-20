use std::path::PathBuf;

use super::common::{flick_in, project};

const MAIN: &str = "module App.Main exposing (main)

import Arena
import Host
import Platform

describe : Result Arena.Failure (Arena.Allocator m) -> String
let describe r =
  match r with
  | Ok _ -> \"ok\"
  | Err (Arena.Unsupported reason) -> \"unsupported: \" ++ reason
  | Err _ -> \"other\"

main : () ->{Host.Console} Unit
let main () =
  Platform.stdout_line (describe (Arena.allocator Arena.managed_memory))
  Platform.stdout_line (describe (Arena.allocator Arena.internal_ram))
";

fn app(name: &str, tools: &str) -> PathBuf {
    project(
        name,
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n\
                     [dependencies]\nstd = \"{}\"\n{tools}",
                    env!("CARGO_PKG_VERSION")
                ),
            ),
            ("src/App/Main.fl", MAIN),
        ],
    )
}

fn assert_refused_at_the_witness(root: &PathBuf, target: &str) {
    let build = flick_in(root, &["build", "--offline", "--target", target]);
    let stderr = String::from_utf8_lossy(&build.stderr);
    assert!(!build.status.success(), "{stderr}");
    assert!(stderr.contains("error[FLICK-T133]"), "{stderr}");
    assert!(stderr.contains("`memory.internal-ram`"), "{stderr}");
    assert!(stderr.contains("src/App/Main.fl:17:51"), "{stderr}");
    assert!(!stderr.contains("memory.managed"), "{stderr}");
}

/// A location a target cannot allocate in is refused by the build driver at
/// its witness; the checker accepts the program and the VM decides at run time.
#[test]
fn the_build_driver_refuses_an_arena_location_the_target_lacks() {
    let root = app("arena_location_refusal", "");
    let check = flick_in(&root, &["check", "--offline"]);
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert_refused_at_the_witness(&root, "js");
    let run = flick_in(&root, &["run", "--offline", "--target", "vm"]);
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        "ok\nunsupported: the Flick VM has no allocator for internal RAM\n"
    );
}

#[test]
#[ignore = "requires Go"]
fn the_go_build_refuses_an_arena_location_it_lacks() {
    let root = app(
        "arena_location_refusal_go",
        "[tools]\n\"flick/go\" = [\"go\"]\n",
    );
    assert_refused_at_the_witness(&root, "go");
}
