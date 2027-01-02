//! Selecting the VM tier from the manifest and the command line, and the
//! errors that name the replacement of a tier from before the rename.

use std::fs;
use std::path::Path;

use crate::common::project;
use crate::vm::{VM_TIERS, flick_no_path, stderr, stdout};

#[test]
fn run_project_with_vm_manifest_and_tier_selection() {
    let manifest = concat!(
        "\
schema-version = 1

[project]
kind = \"app\"
entry = \"App.Main\"

[build]
target = \"vm\"
environment = \"vm/native\"

[target.vm]
tier = \"reference\"
",
        crate::official_packages!()
    );
    let main = "\
module App.Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line \"hello from vm project\"
";
    let dir = project(
        "vm_project_run",
        &[("flick.toml", manifest), ("src/App/Main.fl", main)],
    );

    let default_run = flick_no_path(&dir, &["run"]);
    assert!(
        default_run.status.success(),
        "default vm project run failed:\n{}",
        stderr(&default_run)
    );
    assert_eq!(stdout(&default_run), "hello from vm project\n");

    for tier in VM_TIERS {
        let out = flick_no_path(&dir, &[&["run", "--target", "vm"], tier].concat());
        assert!(out.status.success(), "{tier:?} failed:\n{}", stderr(&out));
        assert_eq!(stdout(&out), "hello from vm project\n");
    }

    let bad_cli = flick_no_path(&dir, &["run", "--target", "vm", "--vm-tier", "99"]);
    assert_eq!(bad_cli.status.code(), Some(2), "{bad_cli:?}");
    let err = stderr(&bad_cli);
    assert!(
        err.contains("FLICK-P058") && err.contains("99"),
        "expected FLICK-P058 for invalid --vm-tier, got:\n{err}"
    );

    // Each tier from before the rename names its replacement.
    for (digit, replacement) in [
        ("0", "--vm-tier reference"),
        ("1", "--vm-tier engine --native off"),
        ("2", "--vm-tier engine"),
    ] {
        for old in [digit.to_owned(), format!("tier{digit}")] {
            let out = flick_no_path(&dir, &["run", "--target", "vm", "--vm-tier", &old]);
            assert_eq!(out.status.code(), Some(2), "{out:?}");
            let err = stderr(&out);
            assert!(
                err.contains("FLICK-P058") && err.contains(&format!("use `{replacement}`")),
                "expected the replacement of `--vm-tier {old}`, got:\n{err}"
            );
        }
    }

    let bad_manifest = "\
schema-version = 1

[project]
kind = \"app\"
entry = \"App.Main\"

[build]
target = \"vm\"

[target.vm]
tier = \"nope\"
";
    let bad_dir = project(
        "vm_bad_tier_manifest",
        &[("flick.toml", bad_manifest), ("src/App/Main.fl", main)],
    );
    let bad_toml = flick_no_path(&bad_dir, &["run"]);
    assert_eq!(bad_toml.status.code(), Some(2), "{bad_toml:?}");
    let err = stderr(&bad_toml);
    assert!(
        err.contains("FLICK-P058") && err.contains("flick.toml"),
        "expected FLICK-P058 with manifest span, got:\n{err}"
    );
}

/// The model runs none of these, so the list of its cases does not cover them.
#[test]
fn operations_of_children_end_as_on_the_other_targets_in_every_tier() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    for case in [
        "codegen/provide_failure_fibers",
        "codegen/child_operations",
        "codegen/tail_arm_defects",
        "runtime/child_arm_failures",
    ] {
        let program = format!("tests/run/{case}.fl");
        let expected = fs::read_to_string(repo.join(&program).with_extension("stdout"))
            .expect("every case has a `.stdout`");
        let base = ["run", "--project", "tests/run/flick.toml", "--target", "vm"];
        for tier in VM_TIERS {
            let out = flick_no_path(&repo, &[&base[..], tier, &[&program]].concat());
            assert!(
                out.status.success(),
                "{case} {tier:?} failed:\n{}",
                stderr(&out)
            );
            assert_eq!(stdout(&out), expected, "{case} {tier:?}");
        }
    }
}
