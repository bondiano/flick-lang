//! `flick repl` on code pinned by hash (`#1538`): a transcript's `-- store:`
//! and `-- code:` lines load the code one build pinned before the first
//! step, so it replays the old results after the sources move on, and a pin
//! that cannot load stops the replay before any step runs.

use std::collections::BTreeMap;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

use flick_core::ir::identity::{ContentStore, DirectoryHost};
use flick_core::ir::memory::Name;
use flick_vm::image::VmImage;
use flick_vm::repl_host::ReplHost;
use flick_vm::session::{EvalOutcome, ExecutionTier};

use super::code::{image_key, image_object};
use crate::common::project;
use crate::vm::{flick_no_path, stderr, stdout};

const MANIFEST: &str = concat!(
    "schema-version = 1\n\n[project]\nkind = \"app\"\nentry = \"App.Cart\"\n",
    "source-dir = \"src\"\n\n[package]\nname = \"cart\"\nversion = \"0.1.0\"\n\n",
    "[dependencies]\nstd = \"",
    env!("CARGO_PKG_VERSION"),
    "\"\n",
);

/// The two modules of the `#1524` edit, as an app whose entry exports them.
const CART: &str = "module App.Cart exposing (total, quote, basket, main)

import App.Calc
import Host
import Platform

total : Int
let total = App.Calc.price 21

quote : Int -> Int
let quote x = App.Calc.price x

basket : List Int
let basket = [total, quote 1]

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line \"cart\"
";

const PHRASE: &str = "-- phrase 1\n(App.Cart.total, App.Cart.quote 21)\n";

fn calc(factor: u32) -> String {
    format!("module App.Calc exposing (price)\n\nprice : Int -> Int\nlet price x = x * {factor}\n")
}

fn cart(name: &str, factor: u32) -> PathBuf {
    let calc = calc(factor);
    let files = [
        ("flick.toml", MANIFEST),
        ("src/App/Calc.fl", calc.as_str()),
        ("src/App/Cart.fl", CART),
    ];
    project(name, &files)
}

/// A store beside `dir`, named after it.
fn store(dir: &Path) -> PathBuf {
    let path = dir.with_extension("store");
    let _ = fs::remove_dir_all(&path);
    path
}

/// Builds `dir` into `store` and returns each pinned `App.Cart` value with
/// its code reference.
fn pin(dir: &Path, store: &Path) -> BTreeMap<String, String> {
    let store = store.to_str().expect("a UTF-8 path");
    let out = flick_no_path(dir, &["build", "--target", "vm", "--store", store]);
    assert!(out.status.success(), "{}", stderr(&out));
    let printed = stdout(&out);
    let pinned: BTreeMap<_, _> = (printed.lines())
        .filter_map(|line| line.split_once(' '))
        .filter(|(name, _)| name.starts_with("App.Cart."))
        .map(|(name, code)| (name.to_owned(), code.to_owned()))
        .collect();
    assert_eq!(pinned.len(), 3, "{printed}");
    pinned
}

/// A v2 transcript in `dir` that pins `codes` from `store` and then runs `body`.
fn transcript(dir: &Path, store: Option<&str>, codes: &[&str], body: &str) -> PathBuf {
    let mut text = String::from("-- flick-repl-stash v2\n");
    text.extend(store.map(|store| format!("-- store: {store}\n")));
    text.extend(codes.iter().map(|code| format!("-- code: {code}\n")));
    text.push_str(body);
    let path = dir.join("pinned.flrepl");
    fs::write(&path, text).expect("a transcript");
    path
}

fn repl(dir: &Path, args: &[&str], input: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .arg("repl")
        .args(args)
        .current_dir(dir)
        .env("PATH", "")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("flick repl starts");
    (child.stdin.take().expect("stdin"))
        .write_all(input.as_bytes())
        .expect("input written");
    child.wait_with_output().expect("flick repl exits")
}

fn replay(dir: &Path, path: &Path, flags: &[&str]) -> Output {
    let path = path.to_str().expect("a UTF-8 path");
    repl(dir, &[&["--replay", path], flags].concat(), "")
}

fn replayed(out: &Output) -> String {
    assert!(out.status.success(), "{}\n{}", stdout(out), stderr(out));
    stdout(out)
}

#[test]
fn an_old_transcript_replays_its_pinned_code_after_the_source_moves_on() {
    let dir = cart("repl_pin_edit", 2);
    let store = store(&dir);
    let old = pin(&dir, &store);
    fs::write(dir.join("src/App/Calc.fl"), calc(3)).expect("an edit");
    let new = pin(&dir, &store);
    assert_ne!(old["App.Cart.total"], new["App.Cart.total"]);
    for (pins, value) in [(&old, "(42, 42)"), (&new, "(63, 63)")] {
        let codes = [&*pins["App.Cart.total"], &pins["App.Cart.quote"]];
        let body = format!("{PHRASE}-- expect value: {value}\n-- expect type: (Int, Int)\n");
        let path = transcript(&dir, Some("../repl_pin_edit.store"), &codes, &body);
        let out = replayed(&replay(&dir, &path, &[]));
        assert!(out.starts_with(&format!("{value} : (Int, Int)\n")), "{out}");
    }

    // `:reload` builds the edited files into the store and re-pins them.
    let files: String = [("flick.toml", MANIFEST), ("src/App/Cart.fl", CART)]
        .map(|(path, text)| format!("-- file: {path}\n{text}\n"))
        .concat();
    let body = format!(
        "{files}-- file: src/App/Calc.fl\n{}\n{PHRASE}-- expect value: (42, 42)\n\n\
         -- edit: src/App/Calc.fl\n{}\n-- command:\n:reload\n\n\
         -- phrase 2\n(App.Cart.total, App.Cart.quote 21)\n-- expect value: (63, 63)\n",
        calc(2),
        calc(3),
    );
    let codes = [&*old["App.Cart.total"], &old["App.Cart.quote"]];
    let path = transcript(&dir, Some("../repl_pin_edit.store"), &codes, &body);
    let out = replayed(&replay(dir.parent().expect("a parent"), &path, &[]));
    assert!(
        out.contains("re-pinned App.Cart.basket, App.Cart.quote, App.Cart.total"),
        "{out}"
    );
}

#[test]
fn a_pin_that_cannot_load_stops_the_replay_before_any_step() {
    let dir = cart("repl_pin_refused", 2);
    let store_dir = store(&dir);
    let total = pin(&dir, &store_dir)["App.Cart.total"].clone();
    let (group, _) = total.split_once(':').expect("a member");
    fs::write(dir.join("src/App/Calc.fl"), calc(3)).expect("an edit");
    let quote = pin(&dir, &store_dir)["App.Cart.quote"].clone();
    let empty = dir.join("empty");
    fs::create_dir_all(&empty).expect("an empty store");
    let (full, none) = (store_dir.to_str().expect("UTF-8"), "empty");
    let body = format!("{PHRASE}-- expect value: (42, 42)\n");
    let refused = |store, codes: &[&str], flags: &[&str], reason: &str| {
        let out = replay(&dir, &transcript(&dir, store, codes, &body), flags);
        let err = stderr(&out);
        assert!(
            !out.status.success() && stdout(&out).is_empty(),
            "{reason}: {:?} {}\n{err}",
            out.status,
            stdout(&out)
        );
        assert!(
            err.contains("error[FLICK-P071]") && err.contains(reason),
            "{err}"
        );
    };
    let member = format!("{group}:9");
    refused(Some(full), &[&member], &[], "has no member 9: it has 1");
    let mixed = [&*total, &quote];
    refused(Some(full), &mixed, &[], "come from different builds");
    refused(Some(none), &[&total], &[], "is not in the store");
    refused(
        None,
        &[&total],
        &[],
        "needs a `-- store:` line or `--store`",
    );
    // `--store` overrides the transcript's store
    refused(
        Some(full),
        &[&total],
        &["--store", "empty"],
        "is not in the store",
    );
    let path = transcript(&dir, Some(none), &[&total], &body);
    replayed(&replay(&dir, &path, &["--store", full]));

    // an image whose compiler differs from this one's never loads
    let store = ContentStore::new(DirectoryHost::new(&store_dir));
    let hit = (store.resolve_action(image_key("code", group))).expect("a recorded image");
    let image = hit.outputs["image.fvm"].payload().expect("a payload");
    let image = VmImage::decode(&image).expect("an image");
    let outputs = [
        (
            "image.fvm".to_owned(),
            image_object(&image.with_hashes([7; 32], [7; 32])),
        ),
        ("program".to_owned(), hit.outputs["program"].clone()),
    ];
    (store.publish_action(image_key("code", group), &BTreeMap::from(outputs))).expect("a record");
    refused(Some(full), &[&total], &[], "compiler hash mismatch");
}

#[test]
fn a_live_pin_stashes_a_transcript_that_replays_it() {
    let dir = cart("repl_pin_live", 3);
    let store = store(&dir);
    let input = format!(
        ":pin {}\n(App.Cart.total, App.Cart.quote 21)\n:pin\n:stash pinned.flrepl\n:load pinned.flrepl\n",
        store.display()
    );
    let out = repl(&dir, &["--capabilities", "pure"], &input);
    let (printed, err) = (stdout(&out), stderr(&out));
    let pinned = "pinned App.Cart.basket, App.Cart.quote, App.Cart.total";
    assert!(printed.contains(pinned), "{printed}\n{err}");
    assert!(printed.contains("(63, 63) : (Int, Int)"), "{printed}");
    let store = fs::canonicalize(&store).expect("a store");
    assert!(
        printed.contains(&format!("store {}", store.display())),
        "{printed}"
    );
    assert!(err.contains("`:load` does not change"), "{err}");
    let stashed = fs::read_to_string(dir.join("pinned.flrepl")).expect("a stash");
    assert!(
        stashed.contains(&format!("-- store: {}\n", store.display())),
        "{stashed}"
    );
    assert_eq!(stashed.matches("\n-- code: ").count(), 3, "{stashed}");
    assert!(stashed.contains("\n-- capabilities: pure\n"), "{stashed}");

    fs::write(dir.join("src/App/Calc.fl"), calc(4)).expect("an edit");
    let out = replayed(&replay(&dir, &dir.join("pinned.flrepl"), &[]));
    assert!(out.starts_with("(63, 63) : (Int, Int)\n"), "{out}");
}

#[test]
fn two_hosts_on_one_pin_keep_their_own_heap_and_lazy_values() {
    let dir = cart("repl_pin_instances", 2);
    let store_dir = store(&dir);
    let pins = pin(&dir, &store_dir);
    let (group, _) = pins["App.Cart.basket"].split_once(':').expect("a member");
    let store = ContentStore::new(DirectoryHost::new(&store_dir));
    let hit = (store.resolve_action(image_key("code", group))).expect("a recorded image");
    let image = hit.outputs["image.fvm"].payload().expect("a payload");
    let image = VmImage::decode(&image).expect("an image");
    let names = ["basket", "total", "quote"].map(|name| Name::new("App.Cart", name));
    let load = || {
        let mut host = ReplHost::new();
        (host.session_mut().load_image_for_entries(&image, &names)).expect("a load");
        host
    };
    let lazy = |host: &ReplHost| {
        let snapshot = host.session().save_image(None).expect("a snapshot");
        snapshot.initialized_global_count()
    };
    let (mut first, second) = (load(), load());
    let (heap, forced) = (second.session().heap_inventory(), lazy(&second));
    let basket = first
        .session_mut()
        .eval_existing_on_tier(ExecutionTier::Reference, &names[0]);
    assert!(
        matches!(&basket, EvalOutcome::Value { rendered, .. } if rendered == "[42, 2]"),
        "{basket:?}"
    );
    assert!(
        lazy(&first) > forced,
        "the call forces `basket` in its own host"
    );
    assert!(first.session().heap_inventory().total > heap.total);
    assert_eq!(
        second.session().heap_inventory(),
        heap,
        "the other host is untouched"
    );
    assert_eq!(lazy(&second), forced);
}
