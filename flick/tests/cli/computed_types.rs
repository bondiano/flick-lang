//! A record type a `type let` computes compiles as the record written by
//! hand: two projects that differ only in how they write the type build
//! the same artifacts on every target, and the release VM reads the field
//! from its known slot.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

use crate::common::{APP, project};

/// The values, the same in both projects, written before the declarations
/// that differ, so that every value keeps its position in the source.
const VALUES: &str = r"module App.Main exposing (main, read_id, open_id, pick)

import Host
import Platform

read_id : Data -> Option Int
let read_id d = d.id

open_id : forall r. Int -> { id : Option Int | r } -> Option Int
let rec open_id depth d = if depth <= 0 then d.id else open_id (depth - 1) d

pick : Int -> Data -> Data -> Data
let pick n a b = if n % 2 == 0 then a else b

main : Unit ->{Host.Console, Host.Arguments} Unit
let main () =
  let n = List.length (Platform.args ())
  // built in another label order than the type's
  let a = { name = Some n; id = Some (n + 42) }
  let b = { id = Some 7; name = None }
  Platform.stdout_line (show (read_id (pick n a b)))
  Platform.stdout_line (show (open_id n { id = Some 42; extra = n }))
";

const COMPUTED: &str = "\ntype Patch : Type -> Type\ntype let Patch = Row.MapTypes Option\n\ntype alias Data = Patch { id : Int; name : Int }\n";

const WRITTEN: &str = "\ntype alias Data = { id : Option Int; name : Option Int }\n";

/// Every file `flick build --target <target>` writes, by path.
fn built(name: &str, declarations: &str, args: &[&str]) -> BTreeMap<String, Vec<u8>> {
    let source = format!("{VALUES}{declarations}");
    let dir = project(name, &[("flick.toml", APP), ("src/App/Main.fl", &source)]);
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["build", "--out-dir", "dist"])
        .args(args)
        .current_dir(&dir)
        .output()
        .expect("flick runs");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let mut files = BTreeMap::new();
    collect(&dir.join("dist"), &dir.join("dist"), &mut files);
    files
}

fn collect(root: &Path, dir: &Path, files: &mut BTreeMap<String, Vec<u8>>) {
    for entry in fs::read_dir(dir).expect("a build directory") {
        let path = entry.expect("an entry").path();
        if path.is_dir() {
            collect(root, &path, files);
        } else {
            let at = path
                .strip_prefix(root)
                .expect("inside")
                .display()
                .to_string();
            files.insert(at, fs::read(&path).expect("readable"));
        }
    }
}

fn same_build(target: &str, args: &[&str]) {
    let computed = built(&format!("computed_{target}"), COMPUTED, args);
    let written = built(&format!("written_{target}"), WRITTEN, args);
    assert!(!computed.is_empty(), "{target} writes files");
    assert_eq!(
        computed.keys().collect::<Vec<_>>(),
        written.keys().collect::<Vec<_>>(),
        "{target} writes the same files"
    );
    for (path, bytes) in &computed {
        assert!(written[path] == *bytes, "{target}: `{path}` differs");
    }
}

#[test]
fn a_computed_record_builds_as_the_written_one_on_js() {
    same_build("js", &["--target", "js"]);
}

#[test]
#[ignore = "needs Go"]
fn a_computed_record_builds_as_the_written_one_on_go() {
    same_build("go", &["--target", "go"]);
}

#[cfg(feature = "vm")]
#[test]
fn a_computed_record_builds_as_the_written_one_on_the_release_vm() {
    use flick_vm::engine::{self, DisasmScope};
    use flick_vm::image::VmImage;

    let args = ["--target", "vm", "--profile", "release"];
    same_build("vm", &args);
    let files = built("computed_vm_slots", COMPUTED, &args);
    let image = VmImage::decode(&files["main.fvm"]).expect("a release image");
    let entry = image.entry().expect("an entry");
    let prepared = match image.root_layer() {
        Some(root) => engine::prepare_rooted(image.program(), entry, root),
        None => engine::prepare(image.program(), entry),
    }
    .expect("release bytecode");
    let code = prepared.disassemble("App.Main", DisasmScope::All);
    assert!(
        code.lines()
            .any(|line| line.contains("field_slot ") && line.contains(".id [0]")),
        "the computed closed record reads `id` from its slot: {code}"
    );
}
