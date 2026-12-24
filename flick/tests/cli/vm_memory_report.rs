//! `flick build --memory-report`: the figures against the built files, and the
//! check against the memory profile of a project.

use std::fs;
use std::path::Path;
use std::process::Output;

use serde_json::Value;

use crate::common::{APP, project};
use crate::vm::{flick_no_path, stderr, stdout};

const AREAS: &str = r"module App.Main exposing (main)

import Arena
import Buffer
import BufferPool
import Static exposing (Area, Claimed(..))

bytes : Area Buffer.Managed 8 UInt8
let bytes = Static.area Arena.managed_memory { element = Arena.u8; align = 1; capacity = Buffer.double (Buffer.double (Buffer.double Buffer.one)) } 0

wide : Area Buffer.Managed 2 Int64
let wide = Static.area Arena.managed_memory { element = Arena.i64; align = 8; capacity = Buffer.double Buffer.one } 0

main : Unit ->{State} Unit
let main () = scope {
  match Static.claim bytes with
  | Ok lease -> BufferPool.release lease
  | Err Claimed -> ()
  match Static.claim wide with
  | Ok lease -> BufferPool.release lease
  | Err Claimed -> ()
}
";

const SECOND: &str = "module App.Tool exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n";

/// A project whose target has one region of `size` bytes with everything in it.
fn manifest(size: u64, tables: &str) -> String {
    format!(
        "{APP}\n[target.vm.memory]\nversion = 1\n\n[target.vm.memory.regions.ram]\nsize = {size}\n\n[target.vm.memory.uses]\nimage = \"ram\"\nstatic = \"ram\"\nheap = \"ram\"\n{tables}"
    )
}

fn build(dir: &Path, args: &[&str]) -> Output {
    let mut all = vec!["build", "--target", "vm"];
    all.extend_from_slice(args);
    flick_no_path(dir, &all)
}

fn report(dir: &Path) -> Value {
    let out = build(dir, &["--memory-report", "json"]);
    assert!(out.status.success(), "{}", stderr(&out));
    serde_json::from_str(&stdout(&out)).expect("a report is JSON")
}

fn figure<'a>(program: &'a Value, name: &str) -> &'a Value {
    let figures = program["figures"].as_array().expect("figures");
    figures.iter().find(|it| it["name"] == name).expect(name)
}

#[test]
fn the_figures_are_those_of_the_built_file() {
    let dir = project(
        "vm_memory_report_figures",
        &[("flick.toml", APP), ("src/App/Main.fl", AREAS)],
    );
    let cold = report(&dir);
    let program = &cold["programs"][0];
    let size = fs::metadata(dir.join("dist/main.fvm"))
        .expect("the image")
        .len();
    assert_eq!(program["artifact"]["bytes"], size);
    let parts = program["figures"].as_array().expect("figures").iter();
    let parts = parts.filter(|it| it["of"] == "file");
    assert_eq!(
        parts
            .map(|it| it["bytes"].as_u64().expect("known"))
            .sum::<u64>(),
        size
    );
    // two records of 16 bytes and the elements, for each area
    assert_eq!(figure(program, "static")["bytes"], (32 + 8) + (32 + 16));
    assert_eq!(figure(program, "heap")["bytes"], Value::Null);
    assert_eq!(figure(program, "heap")["basis"], "unknown");
    assert_eq!(cold["profile"], Value::Null);
    assert_eq!(report(&dir), cold, "a cached build has the same report");

    let quiet = build(&dir, &[]);
    assert_eq!(stdout(&quiet), "", "nothing is printed without the option");
}

#[test]
fn a_program_fits_its_region_to_the_last_byte() {
    let dir = project(
        "vm_memory_report_fit",
        &[
            ("flick.toml", APP),
            ("src/App/Main.fl", AREAS),
            ("src/App/Tool.fl", SECOND),
        ],
    );
    let needed = report(&dir)["programs"][0]["artifact"]["bytes"]
        .as_u64()
        .expect("a size");
    let needed = needed + 88 + 4096;
    let limits = "\n[target.vm.limits]\nheap = \"4KiB\"\n";
    let set = |size| fs::write(dir.join("flick.toml"), manifest(size, limits)).expect("written");

    set(needed);
    let exact = report(&dir);
    let region = &exact["programs"][0]["regions"][0];
    assert_eq!(region["unassigned"], 0);
    assert_eq!(region["at_start"], needed);

    set(needed + 1);
    let larger = report(&dir);
    assert_eq!(larger["programs"][0]["regions"][0]["unassigned"], 1);
    assert_ne!(larger["profile"], exact["profile"]);

    // the files are those of the last build: only the profile changed
    set(needed - 1);
    for args in [&["--memory-report"][..], &[]] {
        let out = build(&dir, args);
        assert!(!out.status.success());
        let said = stderr(&out);
        assert!(said.contains("FLICK-P073"), "{said}");
        assert!(said.contains("1 too few"), "{said}");
        assert_eq!(stdout(&out).contains("does not fit"), !args.is_empty());
    }
}

#[test]
fn every_entry_has_its_own_report() {
    let two = APP.replace(
        "entry = \"App.Main\"",
        "entries = { main = \"App.Main\", tool = \"App.Tool\" }",
    );
    let dir = project(
        "vm_memory_report_entries",
        &[
            ("flick.toml", &two),
            ("src/App/Main.fl", AREAS),
            ("src/App/Tool.fl", SECOND),
        ],
    );
    let programs = report(&dir)["programs"].clone();
    let programs = programs.as_array().expect("programs");
    let told: Vec<_> = (programs.iter())
        .map(|it| (it["entry"].as_str(), figure(it, "static")["bytes"].as_u64()))
        .collect();
    assert_eq!(told, [(Some("main"), Some(88)), (Some("tool"), Some(0))]);
}
