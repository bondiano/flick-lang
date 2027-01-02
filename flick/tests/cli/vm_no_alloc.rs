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
    answers_with(name, declarations, "module Lib exposing ()\n", commands)
}

/// The same with the module `Lib` beside it.
fn answers_with(
    name: &str,
    declarations: &str,
    lib: &str,
    commands: &[&[&str]],
) -> Vec<(bool, String, String)> {
    let source = format!(
        "module Entry exposing (main)\nimport Host\nimport Platform\nimport List\nimport Option\n\n{declarations}\nmain : Unit ->{{Host.Console}} Unit\nlet main () = Platform.stdout_line (show (probe 7))\n",
    );
    let root = project(
        &format!("vm_no_alloc_{name}"),
        &[
            ("flick.toml", MANIFEST),
            ("src/Entry.fl", &source),
            ("src/Lib.fl", lib),
        ],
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

/// A release build calls a copy of a generic function for each instance, and
/// then nothing calls the function itself. A copy is in the calling module.
#[test]
fn each_copy_of_a_generic_function_keeps_the_promise() {
    let first = "@no_alloc when vm\nfirst : forall a. Ord a => a -> a -> List a\nlet first a b = if compare a b == LT then [a] else [b]\n";
    let scaled = "import Numeric exposing (Numeric)\n\n@no_alloc when vm\nscaled : forall a. Numeric a => a -> a -> a\nlet scaled a b = a * b + b\n";
    let commands: &[&[&str]] = &[
        &["run", "--profile", "debug"],
        &["run", "--profile", "release"],
    ];
    let lib = |function: &str| format!("module Lib exposing (..)\n\n{function}");
    let probe = |body: &str| format!("probe : Int -> Int\nlet probe x = {body}\n");

    let own = format!("{first}\n{}", probe("List.length (first x 2)"));
    let other = format!("import Lib\n\n{}", probe("List.length (Lib.first x 2)"));
    for answers in [
        answers("copy_own", &own, commands),
        answers_with("copy_other", &other, &lib(first), commands),
    ] {
        // a debug build makes no copy, and the function calls `compare` of any type
        let why = [
            "applies a function value, whose code may allocate",
            "allocates memory",
        ];
        for ((passed, stdout, stderr), why) in answers.iter().zip(why) {
            assert!(!passed && stdout.is_empty(), "{stdout}");
            let expected =
                format!("error[FLICK-T145]: `first` is marked `@no_alloc`, but `first` {why}");
            assert!(stderr.contains(&expected), "{expected}: {stderr}");
        }
    }

    let own = format!("{scaled}\n{}", probe("scaled x (x - 1)"));
    let other = format!("import Lib\n\n{}", probe("Lib.scaled x (x - 1)"));
    for answers in [
        answers("copy_kept_own", &own, &commands[1..]),
        answers_with("copy_kept_other", &other, &lib(scaled), &commands[1..]),
    ] {
        let (passed, stdout, stderr) = &answers[0];
        assert!(*passed && stdout == "48\n", "{stdout}{stderr}");
    }
}
