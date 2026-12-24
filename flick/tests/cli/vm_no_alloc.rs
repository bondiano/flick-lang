//! `@no_alloc` in the commands that prepare a program for the VM, and the tier
//! that cannot keep the promise.

use crate::common::project;
use crate::vm::{flick_no_path, stderr, stdout};

const MANIFEST: &str = concat!(
    "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"Entry\"\n[build]\ntarget = \"vm\"\nenvironment = \"vm/native\"\n",
    crate::official_packages!()
);

/// Runs `commands` on a program that prints `probe 7`.
fn answers(name: &str, declarations: &str, commands: &[&[&str]]) -> Vec<(bool, String, String)> {
    let source = format!(
        "module Entry exposing (main)\nimport Host\nimport Platform\nimport List\nimport Option\n\n{declarations}\nmain : Unit ->{{Host.Console}} Unit\nlet main () = Platform.stdout_line (show (probe 7))\n",
    );
    let root = project(
        &format!("vm_no_alloc_{name}"),
        &[("flick.toml", MANIFEST), ("src/Entry.fl", &source)],
    );
    (commands.iter())
        .map(|command| {
            let out = flick_no_path(&root, command);
            (out.status.success(), stdout(&out), stderr(&out))
        })
        .collect()
}

#[test]
fn every_command_that_prepares_a_program_refuses_an_allocation_at_its_place() {
    let declarations = "half : Int -> Option Int\nlet half x = if x % 2 == 0 then Some (x / 2) else None\n\n@no_alloc\nprobe : Int -> Int\nlet probe x = Option.with_default 0 (half x)\n";
    let commands: &[&[&str]] = &[&["check"], &["build"], &["run"]];
    for (passed, stdout, stderr) in answers("commands", declarations, commands) {
        assert!(!passed && stdout.is_empty(), "{stdout}");
        for expected in [
            "error[FLICK-T145]: `probe` is marked `@no_alloc`, but `probe` calls `half`, which allocates memory",
            "Entry.fl:12:38",
        ] {
            assert!(stderr.contains(expected), "{expected}: {stderr}");
        }
    }
}

#[test]
fn the_engine_runs_a_confirmed_function_and_the_reference_tier_refuses_the_call() {
    let declarations = "@no_alloc\nprobe : Int -> Int\nlet probe x = if x > 3 then x * x else x\n";
    let commands: &[&[&str]] = &[
        &["check"],
        &["run", "--vm-tier", "engine"],
        &["run"],
        &["run", "--vm-tier", "reference"],
        &["build", "--out-dir", "dist"],
        &["run", "--vm-tier", "engine", "dist/main.fvm"],
        &["run", "--vm-tier", "reference", "dist/main.fvm"],
    ];
    let answers = answers("tiers", declarations, commands);
    let [
        check,
        engine,
        default,
        reference,
        build,
        image,
        reference_image,
    ] = &answers[..]
    else {
        panic!("one answer for each command");
    };
    for passed in [check, build] {
        assert!(passed.0, "{}", passed.2);
    }
    for run in [engine, default, image] {
        assert!(run.0 && run.1 == "49\n", "{}{}", run.1, run.2);
    }
    // an image keeps the demand
    for refused in [reference, reference_image] {
        assert!(!refused.0 && refused.1.is_empty(), "{}", refused.1);
        assert!(refused.2.contains("`@no_alloc`"), "{}", refused.2);
    }
}
