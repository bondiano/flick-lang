use std::{fs, path::Path, process::Command};

use flick_core::build::runner_path;
use flick_ir::{Expr, ExprKind, ItemKind, Program, StorageOp, StorageOwner};
use serde_json::Value;

use super::{fetched, flick_output};

const COUNTER_LIB: &str =
    "module Geo exposing (Counter, Hidden, hide, counter, increment, keep, slot, put)
type alias Counter = { mut value : Int }
type Hidden =
  | Hide a : Hidden
type alias HiddenSlot = { mut value : Hidden }
slot : Hidden ->{mut s} Local s HiddenSlot
let slot value = { value = value }
put : Local s HiddenSlot -> a ->{mut s} Unit
let put target x =
  target.value = Hide x
hide : a -> Hidden
let hide a = Hide a
counter : Int ->{mut s} Local s Counter
let counter value = { value = value }
keep : Local s a -> Local s a
let keep c = c
increment : Local s Counter ->{mut s} Unit
let increment c =
  c.value = c.value + 1
";

const CONSUMER: &str = "module App.Main exposing (main)
import Geo exposing (counter, increment, keep)
import Host
import Platform
answer : Int -> Int
let answer seed = mut {
  let c = counter seed
  increment (keep c)
  c.value
}
main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line (show (answer SEED))
";

#[test]
#[ignore = "needs Node; run `just e2e-tests`"]
fn local_helpers_run_from_a_compiled_package_and_keep_their_region() {
    let (root, geo) = fetched("package-cache-local-storage");
    fs::write(&geo, COUNTER_LIB).expect("package source");
    let app = root.join("app/src/App/Main.fl");

    for (stage, seed, expected) in [("warm", "40", b"41\n"), ("offline", "41", b"42\n")] {
        if stage == "offline" {
            fs::remove_dir_all(geo.parent().expect("package source directory"))
                .expect("remove original package sources");
        }
        fs::write(&app, CONSUMER.replace("SEED", seed)).expect("application");
        let (status, stderr) = flick_output(
            &root,
            "cache",
            &[
                "build",
                "--offline",
                "--target",
                "js",
                "--emit-ir=json",
                "--profile",
                "release",
                "--out-dir",
                stage,
            ],
        );
        assert_eq!(status, Some(0), "{stage}: {stderr}");
        let dist = root.join("app").join(stage);
        inspect_counter_operations(&dist);
        let output = Command::new("node")
            .arg(dist.join(runner_path(false)))
            .output()
            .expect("run compiled application");
        assert!(output.status.success(), "{stage}: {output:?}");
        assert_eq!(output.stdout, expected, "{stage}");
    }

    for (body, escaped) in [
        ("mut { counter 0 }", "counter 0"),
        ("mut { Geo.hide (counter 0) }", "Geo.hide (counter 0)"),
        (
            "mut outer {\n    let target = Geo.slot (Geo.hide 0)\n    mut inner {\n      let c = counter 0\n      Geo.put target c\n    }\n  }",
            "Geo.put target c",
        ),
    ] {
        let program = format!(
            "{}\nleak : Unit -> Unit\nlet leak () =\n  let leaked = {body}\n  ignore leaked\n",
            CONSUMER.replace("SEED", "41"),
        );
        fs::write(&app, &program).expect("write escaping caller");
        let (status, stderr) = flick_output(
            &root,
            "cache",
            &["check", "--offline", "--diagnostics=json"],
        );
        assert_eq!(status, Some(1), "{escaped}: {stderr}");
        let errors: Vec<Value> = stderr
            .lines()
            .filter_map(|line| serde_json::from_str(line).ok())
            .filter(|event: &Value| event["severity"] == "error")
            .collect();
        assert_eq!(errors.len(), 1, "{escaped}: {stderr}");
        let error = &errors[0];
        let start = program.rfind(escaped).expect("offending expression");
        assert_eq!(error["code"], "FLICK-G002", "{escaped}: {stderr}");
        assert_eq!(error["range"]["start"], start, "{escaped}: {stderr}");
        assert_eq!(
            error["range"]["end"],
            start + escaped.len(),
            "{escaped}: {stderr}"
        );
        assert!(
            !error["related"]
                .as_array()
                .expect("region origin")
                .is_empty(),
            "{escaped}: {stderr}"
        );
    }
}

fn inspect_counter_operations(dist: &Path) {
    fn storage_ops<'a>(expr: &'a Expr, out: &mut Vec<&'a StorageOp>) {
        if let ExprKind::Storage(storage) = &expr.kind {
            out.push(&storage.op);
        }
        expr.each_child(&mut |child| storage_ops(child, out));
    }

    let ir = fs::read_to_string(dist.join("program.ir.json")).expect("IR delivered to JS");
    let program = Program::from_json(&ir).expect("current portable IR");
    let mut ops = Vec::new();
    for module in &program.modules {
        if matches!(module.name.as_str(), "Geo" | "App.Main") {
            for item in &module.items {
                if let ItemKind::Value { body, .. } = &item.kind {
                    storage_ops(body, &mut ops);
                }
            }
        }
    }
    assert!(
        ops.iter().any(|op| matches!(op, StorageOp::Region { .. })),
        "{ops:?}"
    );
    assert!(ops.iter().any(|op| matches!(op, StorageOp::Alloc { owner: StorageOwner::Local(_), labels } if labels == &["value"])), "{ops:?}");
    assert!(ops.iter().any(|op| matches!(op, StorageOp::Load { owner: StorageOwner::Local(_), field } if field == "value")), "{ops:?}");
    assert!(ops.iter().any(|op| matches!(op, StorageOp::Store { owner: StorageOwner::Local(_), field } if field == "value")), "{ops:?}");
    for name in ["Geo.js", "App/Main.js"] {
        let js = fs::read_to_string(dist.join(name)).expect("emitted counter module");
        assert!(
            !js.contains("Atomics.") && !js.contains("SharedArrayBuffer"),
            "{name}: {js}"
        );
    }
}
