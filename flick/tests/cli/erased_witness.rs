//! Cross-module erased user-defined witness verification (`#1665`):
//! imports a generic consumer and forwarding wrapper through `.iface`, runs on
//! VM, JS, and Go with dynamically selected `Ord` dictionaries (ascending 800,
//! descending 1200, empty None), and inspects emitted VM, JS, and Go artifacts
//! to verify no witness argument, allocation, capture, or dispatch remains.

use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use flick_ir::memory::{Instruction, Operation};
use flick_vm::image::VmImage;

use crate::common::{APP, flick_in, project};

const LIB: &str = r"module App.Lib exposing (BatchShape(..), Batch(..), NonEmptyEvidence(..), smaller, minimum, forward)

kind BatchShape = Empty | Present

type Batch (s : BatchShape) a =
  | EmptyBatch : Batch Empty a
  | FilledBatch a (List a) : Batch Present a

type NonEmptyEvidence (s : BatchShape) =
  | PresentEvidence : NonEmptyEvidence Present

smaller : Ord a => a -> a -> a
let smaller best value =
  match compare value best with
  | LT -> value
  | _ -> best

minimum : Ord a => erased (NonEmptyEvidence s) -> Batch s a -> a
let minimum evidence batch =
  match evidence with
  | PresentEvidence ->
    match batch with
    | FilledBatch first rest ->
      List.fold_left smaller first rest

forward : Ord a => erased (NonEmptyEvidence s) -> Batch s a -> a
let forward ev batch =
  match ev with
  | PresentEvidence -> minimum ev batch
";

const MAIN: &str = r"module App.Main exposing (main)

import App.Lib exposing (Batch(..), NonEmptyEvidence(..), minimum, forward)
import Host
import Platform

app_forward : Ord a => erased (NonEmptyEvidence s) -> Batch s a -> a
let app_forward ev batch =
  match ev with
  | PresentEvidence -> forward ev batch

minimum_checked : Ord a => List a -> Option a
let minimum_checked prices =
  match prices with
  | [] -> None
  | [first, ...rest] -> Some (minimum PresentEvidence (FilledBatch first rest))

minimum_forwarded : Ord a => List a -> Option a
let minimum_forwarded prices =
  match prices with
  | [] -> None
  | [first, ...rest] -> Some (app_forward PresentEvidence (FilledBatch first rest))

type module PriceOrd =
  type Item = Int
  class Eq = Prelude.Eq
  class Ord = Prelude.Ord
  eq_dict : Eq.Dict Item
  ord_dict : Ord.Dict Item
  instance Eq Item from eq_dict
  instance Ord Item from ord_dict

module AscOrd exposing (Item, Eq(..), Ord(..), eq_dict, ord_dict) =
  import Prelude exposing (Eq(..), Ord(..))

  type alias Item = Int

  eq_dict : Eq.Dict Item
  let eq_dict = Eq.dictionary { eq = (==) }

  ord_dict : Ord.Dict Item
  let ord_dict = Ord.dictionary { Eq = eq_dict; compare = compare }

module DescOrd exposing (Item, Eq(..), Ord(..), eq_dict, ord_dict) =
  import Prelude exposing (Eq(..), Ord(..))

  type alias Item = Int

  eq_dict : Eq.Dict Item
  let eq_dict = Eq.dictionary { eq = (==) }

  ord_dict : Ord.Dict Item
  let ord_dict = Ord.dictionary { Eq = eq_dict; compare = (compare _2 _1) }

packed_asc : Module PriceOrd
let packed_asc = pack AscOrd as PriceOrd

packed_desc : Module PriceOrd
let packed_desc = pack DescOrd as PriceOrd

pick_min : Bool -> List Int -> Option Int
let pick_min descending prices =
  let chosen = if descending then packed_desc else packed_asc
  unpack chosen as P in minimum_checked prices

main : Unit ->{Host.Console} Unit
let main () =
  let prices = [1200, 800, 950]
  let empty : List Int = []
  Platform.stdout_line (show (minimum_checked prices))
  Platform.stdout_line (show (minimum_forwarded prices))
  Platform.stdout_line (show (minimum_checked empty))
  Platform.stdout_line (show (pick_min false prices))
  Platform.stdout_line (show (pick_min true prices))
";

const EXPECTED_STDOUT: &str = "Some 800\nSome 800\nNone\nSome 800\nSome 1200\n";

fn read_all_with_ext(root: &Path, ext: &str) -> String {
    let mut out = String::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some(ext)
                && let Ok(text) = fs::read_to_string(&path)
            {
                let _ = writeln!(out, "// === {} ===", path.display());
                out.push_str(&text);
                out.push('\n');
            }
        }
    }
    out
}

#[test]
fn erased_witness_cross_module_vm_and_js_artifacts() {
    let dir = project(
        "erased_witness_vm_js",
        &[("src/App/Lib.fl", LIB), ("src/App/Main.fl", MAIN)],
    );
    fs::write(dir.join("flick.toml"), APP).expect("write flick.toml");

    // 1. VM: build image and run in debug & release; inspect VM memory-IR program.
    for profile in ["debug", "release"] {
        let run = flick_in(&dir, &["run", "--target", "vm", "--profile", profile]);
        assert!(
            run.status.success(),
            "vm run ({profile}) failed:\n{}",
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&run.stdout),
            EXPECTED_STDOUT,
            "vm stdout mismatch ({profile})"
        );
    }

    let build_vm = flick_in(&dir, &["build", "--target", "vm"]);
    assert!(
        build_vm.status.success(),
        "vm build failed:\n{}",
        String::from_utf8_lossy(&build_vm.stderr)
    );
    let fvm_bytes = fs::read(dir.join("dist/main.fvm")).expect("dist/main.fvm exists");
    let image = VmImage::decode(&fvm_bytes).expect("decode main.fvm");
    let program = image.program();
    for global in &program.globals {
        if global.name.module != "App.Lib" && global.name.module != "App.Main" {
            continue;
        }
        if global.name.name == "PresentEvidence" {
            continue;
        }
        let init = &program.functions[&global.initializer];
        let mut reachable = vec![global.initializer];
        let mut idx = 0;
        while idx < reachable.len() {
            let func = &program.functions[&reachable[idx]];
            let repr = format!("{func:?}");
            assert!(
                !repr.contains("PresentEvidence") && !repr.contains("NonEmptyEvidence"),
                "VM artifact for {} must not mention erased witness:\n{repr}",
                global.name.name
            );
            for instr in &func.body.instructions {
                if let Instruction::Let {
                    value: Operation::Closure { code, .. },
                    ..
                } = instr
                    && !reachable.contains(code)
                {
                    reachable.push(*code);
                }
            }
            idx += 1;
        }
        if global.name.module == "App.Lib"
            && (global.name.name == "minimum" || global.name.name == "forward")
        {
            // Initializer produces a closure taking `Ord` dict -> closure taking `batch` (2 nested 1-param closures, no 3rd witness closure).
            assert_eq!(
                reachable.len(),
                3,
                "VM global {} should have only initializer + dict closure + batch closure (no witness closure), got init={init:?}, closures={reachable:?}",
                global.name.name
            );
        }
    }

    // 2. JS: build and inspect emitted JS (debug — before release specialization too).
    fs::write(
        dir.join("flick.toml"),
        format!("{APP}\n[build]\ntarget = \"js\"\n"),
    )
    .expect("write flick.toml");
    let build_js = flick_in(&dir, &["build"]);
    assert!(
        build_js.status.success(),
        "js build failed:\n{}",
        String::from_utf8_lossy(&build_js.stderr)
    );
    let lib_js = fs::read_to_string(dir.join("dist/App/Lib.js")).expect("dist/App/Lib.js exists");
    let main_js =
        fs::read_to_string(dir.join("dist/App/Main.js")).expect("dist/App/Main.js exists");
    assert!(
        !lib_js.contains("evidence")
            && !main_js.contains("PresentEvidence")
            && !main_js.contains("NonEmptyEvidence"),
        "emitted JS must not pass or mention erased witness:\n--- Lib.js ---\n{lib_js}\n--- Main.js ---\n{main_js}"
    );
    assert!(
        lib_js.contains("export const minimum =") && main_js.contains("minimum("),
        "expected exported generic minimum in Lib.js and call in Main.js:\n--- Lib.js ---\n{lib_js}\n--- Main.js ---\n{main_js}"
    );
}

#[test]
#[ignore = "needs Go"]
fn erased_witness_cross_module_go_and_js_execution() {
    let dir = project(
        "erased_witness_go",
        &[("src/App/Lib.fl", LIB), ("src/App/Main.fl", MAIN)],
    );

    // JS execution
    fs::write(
        dir.join("flick.toml"),
        format!("{APP}\n[build]\ntarget = \"js\"\n"),
    )
    .expect("write flick.toml");
    let run_js = flick_in(&dir, &["run"]);
    assert!(
        run_js.status.success(),
        "js run failed:\n{}",
        String::from_utf8_lossy(&run_js.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_js.stdout), EXPECTED_STDOUT);

    // Go execution & emitted artifact inspection (debug & release)
    fs::write(
        dir.join("flick.toml"),
        format!("{APP}\n[build]\ntarget = \"go\"\n"),
    )
    .expect("write flick.toml");
    for profile in ["debug", "release"] {
        let run_go = flick_in(&dir, &["run", "--profile", profile]);
        assert!(
            run_go.status.success(),
            "go run ({profile}) failed:\n{}",
            String::from_utf8_lossy(&run_go.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&run_go.stdout),
            EXPECTED_STDOUT,
            "go stdout mismatch ({profile})"
        );
    }
    let build_go = flick_in(&dir, &["build"]);
    assert!(
        build_go.status.success(),
        "go build failed:\n{}",
        String::from_utf8_lossy(&build_go.stderr)
    );
    let go_sources = read_all_with_ext(&dir.join("dist"), "go");
    assert!(
        !go_sources.is_empty(),
        "expected emitted Go source files under dist/"
    );
    // Filter out any unused type declaration if emitted; verify no witness value,
    // constructor allocation, parameter, or dispatch appears in functions.
    let fn_lines: String = go_sources
        .lines()
        .filter(|l| {
            let t = l.trim_start();
            !t.starts_with("type ") && !t.starts_with("//")
        })
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        !fn_lines.contains("PresentEvidence")
            && !fn_lines.contains("NonEmptyEvidence")
            && !fn_lines.contains("p_evidence"),
        "emitted Go functions must not reference erased witness:\n{fn_lines}"
    );
}
