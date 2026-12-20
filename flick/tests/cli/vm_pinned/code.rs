//! `flick build --target vm --store` pins each value with closed code an
//! entry's module exports, and `flick run --target vm --store --code`
//! calls one by its code reference from the store alone: an old reference
//! keeps its old code after the source moves on, and nothing runs until
//! the whole closure resolves and the image keeps the contract its program
//! pins.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use flick_core::ir::identity::{
    ActionKey, ArtifactHash, ContentId, ContentStore, DirectoryHost, VerifiedObject,
};
use flick_core::ir::memory::Name;
use flick_core::project::cache::Key;
use flick_vm::embed::{CallOutcome, EmbedValue, EmbeddedVm};
use flick_vm::image::{VmImage, compiler_hash, format_hash, memory_ir_hash};
use flick_vm::sandbox::SandboxConfig;

use super::objects;
use crate::common::project;
use crate::vm::{flick_no_path, stderr, stdout};

const MANIFEST: &str = concat!(
    "schema-version = 1\n\n[project]\nkind = \"app\"\nentry = \"Main\"\n\n",
    "[package]\nname = \"calc\"\nversion = \"0.1.0\"\n\n",
    "[dependencies]\nstd = \"",
    env!("CARGO_PKG_VERSION"),
    "\"\n",
);

/// `Main`, whose `answer x` is `body` of type `result`.
fn main(body: &str, result: &str) -> String {
    format!(
        "module Main exposing (main, answer, is_even, is_odd, table)

import Clock
import Host
import Platform

answer : Int -> {result}
let answer x = {body}

rec {{
  is_even : Int -> Bool
  let is_even n = if n == 0 then true else is_odd (n - 1)

  is_odd : Int -> Bool
  let is_odd n = if n == 0 then false else is_even (n - 1)
}}

base : List Int
let base = [1, 2, 3]

table : Unit -> List Int
let table () = base

main : Unit ->{{Host.Console, Host.Clock}} Unit
let main () = if Clock.current_time_millis () > 0 then Platform.stdout_line \"main\" else ()
"
    )
}

/// Builds the project in `dir` into `store` with `extra` arguments and
/// returns each pinned name with its root or code reference.
fn pin(dir: &Path, store: &Path, extra: &[&str]) -> BTreeMap<String, String> {
    let store = store.to_str().expect("a UTF-8 path");
    let mut args = vec!["build", "--target", "vm", "--store", store];
    args.extend(extra);
    let out = flick_no_path(dir, &args);
    assert!(out.status.success(), "{}", stderr(&out));
    let printed = stdout(&out);
    let pinned: BTreeMap<_, _> = (printed.lines())
        .filter_map(|line| line.split_once(' '))
        .map(|(name, address)| (name.to_owned(), address.to_owned()))
        .collect();
    let names: Vec<_> = pinned.keys().map(String::as_str).collect();
    assert_eq!(
        names,
        [
            "Main.answer",
            "Main.is_even",
            "Main.is_odd",
            "Main.table",
            "main"
        ],
        "{printed}"
    );
    pinned
}

fn call(dir: &Path, store: &Path, code: &str, args: &[&str]) -> (Option<i32>, String, String) {
    call_with(dir, store, code, &[], args)
}

fn call_with(
    dir: &Path,
    store: &Path,
    code: &str,
    flags: &[&str],
    args: &[&str],
) -> (Option<i32>, String, String) {
    let store = store.to_str().expect("a UTF-8 path");
    let mut all = vec!["run", "--target", "vm", "--store", store, "--code", code];
    all.extend(flags);
    all.push("--");
    all.extend(args);
    let out = flick_no_path(dir, &all);
    (out.status.code(), stdout(&out), stderr(&out))
}

/// A failed call: nothing printed on stdout, and `reason` on stderr.
fn refused(ran: (Option<i32>, String, String), reason: &str) {
    let (code, out, err) = ran;
    assert!(
        code != Some(0) && out.is_empty() && err.contains(reason),
        "{code:?} {out:?} {err:?}"
    );
}

fn fresh(dir: &Path, name: &str) -> PathBuf {
    let path = dir.with_file_name(name);
    let _ = fs::remove_dir_all(&path);
    path
}

#[test]
fn an_old_reference_runs_its_code_after_the_source_names_new_code() {
    let dir = project(
        "vm_code_old",
        &[
            ("flick.toml", MANIFEST),
            ("src/Main.fl", &main("x + 1", "Int")),
        ],
    );
    let store = fresh(&dir, "vm_code_old_store");
    let first = pin(&dir, &store, &[]);
    assert_eq!(
        pin(&dir, &store, &[]),
        first,
        "a rebuild pins the same code"
    );
    fs::write(dir.join("README.md"), "notes\n").expect("an irrelevant edit");
    assert_eq!(
        pin(&dir, &store, &[]),
        first,
        "an irrelevant edit keeps the code"
    );
    let (is_even, _) = first["Main.is_even"].split_once(':').expect("a member");
    let (is_odd, _) = first["Main.is_odd"].split_once(':').expect("a member");
    assert_eq!(is_even, is_odd, "one recursive group");

    fs::write(dir.join("src/Main.fl"), main("x + 2", "Int")).expect("an edit");
    let second = pin(&dir, &store, &[]);
    assert_ne!(
        second["Main.answer"], first["Main.answer"],
        "the edited code moves"
    );
    assert_eq!(
        second["Main.is_even"], first["Main.is_even"],
        "the rest stays"
    );

    let elsewhere = fresh(&dir, "vm_code_old_cwd");
    fs::remove_dir_all(&dir).expect("the sources removed");
    fs::create_dir_all(&elsewhere).expect("a working directory");
    let ok = |out: &str| (Some(0), format!("{out}\n"), String::new());
    assert_eq!(
        call(&elsewhere, &store, &first["Main.answer"], &["41"]),
        ok("42")
    );
    assert_eq!(
        call(&elsewhere, &store, &second["Main.answer"], &["41"]),
        ok("43")
    );
    assert_eq!(
        call(&elsewhere, &store, &first["Main.is_even"], &["4"]),
        ok("true")
    );
    assert_eq!(
        call(&elsewhere, &store, &first["Main.is_odd"], &["4"]),
        ok("false")
    );
    assert_eq!(
        call(&elsewhere, &store, &first["Main.table"], &["()"]),
        ok("[1, 2, 3]")
    );
}

#[test]
fn a_reference_or_call_the_pinned_code_does_not_take_runs_nothing() {
    let dir = project(
        "vm_code_refs",
        &[
            ("flick.toml", MANIFEST),
            ("src/Main.fl", &main("x + 1", "Int")),
        ],
    );
    let store = fresh(&dir, "vm_code_refs_store");
    let pinned = pin(&dir, &store, &[]);
    let answer = &pinned["Main.answer"];
    let (group, _) = pinned["Main.is_even"].split_once(':').expect("a member");
    refused(
        call(&dir, &store, &format!("{group}:2"), &["4"]),
        &format!("code group {group} has no member 2: it has 2"),
    );
    for text in [&answer[1..], group, &format!("{}:0", pinned["main"])] {
        refused(call(&dir, &store, text, &[]), "is no code reference");
    }
    refused(
        call(&dir, &store, answer, &[]),
        "takes 1 argument(s), not 0",
    );
    refused(
        call(&dir, &store, answer, &["1", "2"]),
        "takes 1 argument(s), not 2",
    );
    refused(call(&dir, &store, answer, &["x"]), "`x` is no `Int`");
    refused(
        call_with(&dir, &store, answer, &["--vm-tier", "engine"], &["1"]),
        "`--code` runs on the Reference tier",
    );
    // the member needs no capability, though the image's `main` reads the clock
    let pure = call_with(&dir, &store, answer, &["--capabilities", "pure"], &["1"]);
    assert_eq!(pure, (Some(0), "2\n".to_owned(), String::new()));
}

#[test]
fn nothing_runs_until_the_whole_closure_and_image_resolve() {
    let dir = project(
        "vm_code_closure",
        &[
            ("flick.toml", MANIFEST),
            ("src/Main.fl", &main("x + 1", "Int")),
        ],
    );
    let store = fresh(&dir, "vm_code_closure_store");
    let answer = pin(&dir, &store, &[])["Main.answer"].clone();
    let bodies = objects(&store, "01010401");
    assert!(!bodies.is_empty());
    for body in &bodies {
        fs::remove_file(body).expect("a body removed");
    }
    refused(call(&dir, &store, &answer, &["1"]), "cannot load code");
    assert_eq!(pin(&dir, &store, &[])["Main.answer"], answer);
    assert_eq!(
        call(&dir, &store, &answer, &["1"]).0,
        Some(0),
        "the next build repairs it"
    );

    let release = ["--profile", "release"];
    refused(
        call_with(&dir, &store, &answer, &release, &["1"]),
        "has no release VM image for this VM",
    );
    let built = pin(&dir, &store, &["--profile", "release"]);
    assert_eq!(
        built["Main.answer"], answer,
        "the profile is no part of the code"
    );
    assert_eq!(call_with(&dir, &store, &answer, &release, &["1"]).1, "2\n");
}

/// The key the debug image of the `code` group or `program` root at
/// `address` is recorded under.
pub(super) fn image_key(subject: &str, address: &str) -> ActionKey {
    let mut key = Key::default();
    key.add(subject, address);
    key.add("compiler", format_hash(&compiler_hash()));
    key.add("memory-ir", format_hash(&memory_ir_hash()));
    key.add("profile", "debug");
    key.action_key("flick:vm-image:v1")
}

pub(super) fn image_object(image: &VmImage) -> VerifiedObject {
    let bytes = image.encode().expect("an image");
    VerifiedObject::from_payload(ContentId::from(ArtifactHash::from_payload(&bytes)), &bytes)
        .expect("an object")
}

#[test]
fn an_image_that_breaks_the_pinned_contract_or_vm_is_refused_and_instances_stay_apart() {
    let dir = project(
        "vm_code_contract",
        &[
            ("flick.toml", MANIFEST),
            ("src/Main.fl", &main("x + 1", "Int")),
        ],
    );
    let store_dir = fresh(&dir, "vm_code_contract_store");
    let pinned = pin(&dir, &store_dir, &[]);
    let answer = &pinned["Main.answer"];
    let (group, _) = answer.split_once(':').expect("a member");
    let store = ContentStore::new(DirectoryHost::new(&store_dir));
    let hit = store
        .resolve_action(image_key("code", group))
        .expect("a recorded image");
    let image =
        VmImage::decode(&hit.outputs["image.fvm"].payload().expect("a payload")).expect("an image");
    let program = hit.outputs["program"].clone();
    let record = |image: &VmImage| {
        let outputs = [
            ("image.fvm".to_owned(), image_object(image)),
            ("program".to_owned(), program.clone()),
        ];
        (store.publish_action(image_key("code", group), &BTreeMap::from(outputs)))
            .expect("a record");
    };

    // two instances of one image: a call initializes `base` in its own heap only
    let load = || {
        let mut vm = EmbeddedVm::new(SandboxConfig::unrestricted());
        vm.load_image_for_entry(&image, &Name::new("Main", "table"))
            .expect("a load");
        vm
    };
    let (mut first, second) = (load(), load());
    let before = second.heap_inventory();
    let table = first.lookup_export("Main", "table").expect("an export");
    let list = EmbedValue::List((1..=3).map(EmbedValue::Int).collect());
    assert_eq!(
        first.call(&table, &[EmbedValue::Unit]),
        Ok(CallOutcome::Returned(list))
    );
    assert!(
        first.heap_inventory().total > before.total,
        "{:?}",
        first.heap_inventory()
    );
    assert_eq!(
        second.heap_inventory(),
        before,
        "the other instance is untouched"
    );

    record(&image.clone().with_hashes([7; 32], [7; 32]));
    refused(
        call(&dir, &store_dir, answer, &["1"]),
        "compiler hash mismatch",
    );

    let other = project(
        "vm_code_contract_other",
        &[
            ("flick.toml", MANIFEST),
            (
                "src/Main.fl",
                &main("if x == 0 then \"zero\" else \"other\"", "String"),
            ),
        ],
    );
    let other_store = fresh(&dir, "vm_code_contract_other_store");
    let out = flick_no_path(
        &other,
        &[
            "build",
            "--target",
            "vm",
            "--store",
            other_store.to_str().expect("UTF-8"),
        ],
    );
    assert!(out.status.success(), "{}", stderr(&out));
    let printed = stdout(&out);
    let root = (printed.lines())
        .find_map(|line| line.strip_prefix("main "))
        .expect("a root");
    let other_hit = (ContentStore::new(DirectoryHost::new(&other_store)))
        .resolve_action(image_key("program", root))
        .expect("an image");
    let payload = other_hit.outputs["image.fvm"].payload().expect("a payload");
    record(&VmImage::decode(&payload).expect("an image"));
    refused(
        call(&dir, &store_dir, answer, &["1"]),
        "the VM image's contract of `Main.answer` differs from the one its program pins",
    );
    record(&image);
    assert_eq!(
        call(&dir, &store_dir, answer, &["1"]).1,
        "2\n",
        "the true image runs again"
    );
}
