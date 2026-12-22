//! CLI producer/consumer interface publication, whole-source parity, and
//! cold/warm cache invalidation tests for storage effects, field modes, and
//! ownership contracts (`#1282`).

mod common;

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use common::{APP, flick_in, project};
use flick_core::iface;

const LIB_MANIFEST: &str = concat!(
    "schema-version = 1\n\n[package]\nname = \"storage-lib\"\nversion = \"0.1.0\"\nflick = \">=0.4, <0.5\"\n\n",
    official_packages!(),
    "\n[project]\nkind = \"lib\"\n"
);

const APP_WITH_LIB: &str = concat!(
    "schema-version = 1\n\n[tools]\n\"flick/js\" = [\"pnpm\"]\n\n",
    official_packages!(),
    "storage-lib = { path = \"../storage_lib\" }\n\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n"
);

const APP_NO_PRELUDE: &str = concat!(
    "schema-version = 1\n\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n\n",
    std_without_prelude!()
);

const PRODUCER_LIB: &str = r"module Storage.Lib exposing (
  Counter,
  Metrics,
  Ticket(..),
  Vault,
  make_counter,
  bump,
  make_vault,
  consume_ticket,
)

type alias Counter = { id : Int; mut count : Int }
type alias Metrics = { atomic hits : Int; label : String }
linear type Ticket = Ticket Int
opaque type Vault = Vault Int

private_delta : Unit -> Int
let private_delta () = 1

make_counter : Int ->{Alloc} Owned Counter
let make_counter id = { id; count = 10 }

bump : Local s Counter ->{mut s} Int
let bump c =
  c.count = c.count + private_delta ()
  c.count

make_vault : Int -> Vault
let make_vault n = Vault n

consume_ticket : Ticket -> Int
let consume_ticket t =
  match t with
  | Ticket n -> n
";

const CONSUMER_OK: &str = r"module App.Main exposing (main)

import Fiber
import Host
import Platform
import Storage.Lib as Lib

quiet : Failure e -> Unit
let quiet _ = ()

main : Unit ->{State, Host.Console, Async} Unit
let main () =
  let c = Lib.make_counter 4
  let first = borrow_owned c Lib.bump
  let second = borrow_owned c (fun loc -> loc.count + loc.id)
  ignore c
  let v = Lib.make_vault 9
  let crossed = scope s {
    let f = Fiber.spawn s quiet (task { let _ = v; 100 })
    Fiber.join f
  }
  let ticket = Lib.Ticket 5
  let total = first + second + crossed + Lib.consume_ticket ticket
  Platform.stdout_line (show total)
";

const CONSUMER_BAD_CAPTURE: &str = r"module App.Main exposing (bad)

import Storage.Lib as Lib

bad : Unit ->{State} (Unit ->{State} Int)
let bad () =
  let c = Lib.make_counter 1
  let leaked = borrow_owned c (fun loc -> fun () -> loc.count)
  ignore c
  leaked
";

const CONSUMER_BAD_MOVE: &str = r"module App.Main exposing (bad)

import Storage.Lib as Lib

bad : Lib.Ticket -> Int
let bad t = Lib.consume_ticket t + Lib.consume_ticket t
";

fn run_with_cache(dir: &Path, cache_dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .env("XDG_CACHE_HOME", cache_dir)
        .env("NO_COLOR", "1")
        .output()
        .expect("flick executes")
}

fn checked_module_count(output: &Output) -> usize {
    let stderr = String::from_utf8_lossy(&output.stderr);
    stderr
        .lines()
        .filter_map(|line| {
            line.strip_prefix("Slowest of ")?
                .strip_suffix(" modules checked")
        })
        .map(|n| n.parse::<usize>().expect("module count"))
        .sum()
}

fn error_codes(output: &Output) -> Vec<String> {
    let stderr = String::from_utf8_lossy(&output.stderr);
    stderr
        .lines()
        .filter_map(|line| {
            let rest = line.strip_prefix("error[")?;
            let code = rest.split(']').next()?;
            Some(code.to_owned())
        })
        .collect()
}

fn inspect_iface(dir: &Path, cache_dir: &Path, module: &str) -> iface::Interface {
    let out = run_with_cache(dir, cache_dir, &["inspect", "--emit", "iface", module]);
    assert!(
        out.status.success(),
        "inspect --emit iface {module} failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    iface::read(&out.stdout, module).expect("inspected interface parses cleanly")
}

#[test]
fn producer_consumer_matches_whole_source_on_borrow_capture_and_move_1282() {
    let root = project(
        "iface_storage_1282_parity",
        &[
            ("storage_lib/flick.toml", LIB_MANIFEST),
            ("storage_lib/src/Storage/Lib.fl", PRODUCER_LIB),
            ("consumer/flick.toml", APP_WITH_LIB),
            ("consumer/src/App/Main.fl", CONSUMER_OK),
            ("whole/flick.toml", APP),
            ("whole/src/Storage/Lib.fl", PRODUCER_LIB),
            ("whole/src/App/Main.fl", CONSUMER_OK),
        ],
    );
    let lib_dir = root.join("storage_lib");
    let consumer_dir = root.join("consumer");
    let whole_dir = root.join("whole");
    let cache_dir = root.join("cache");

    // 1. Inspect published interface from producer package directly.
    let published = inspect_iface(&lib_dir, &cache_dir, "Storage.Lib");
    let published_json = iface::write(&published).expect("interface writes");
    assert!(published_json.contains("\"module\": \"$storage\""));
    assert!(published_json.contains("\"name\": \"Mutable\""));
    assert!(published_json.contains("\"name\": \"Atomic\""));
    assert!(published_json.contains("\"name\": \"State\""));
    assert!(published_json.contains("\"ownership\": \"linear\""));
    assert!(published_json.contains("\"capabilities\""));

    // 2. Accepted borrow + transfer passes in both separate-package consumer and whole-source build.
    let c_ok = run_with_cache(&consumer_dir, &cache_dir, &["check"]);
    let w_ok = run_with_cache(&whole_dir, &cache_dir, &["check"]);
    assert!(
        c_ok.status.success(),
        "consumer check failed:\n{}",
        String::from_utf8_lossy(&c_ok.stderr)
    );
    assert!(
        w_ok.status.success(),
        "whole-source check failed:\n{}",
        String::from_utf8_lossy(&w_ok.stderr)
    );

    // 3. Rejected capture escape agrees between separate-package consumer and whole-source build.
    fs::write(consumer_dir.join("src/App/Main.fl"), CONSUMER_BAD_CAPTURE).expect("write bad cap");
    fs::write(whole_dir.join("src/App/Main.fl"), CONSUMER_BAD_CAPTURE).expect("write whole cap");
    let c_cap = run_with_cache(&consumer_dir, &cache_dir, &["check"]);
    let w_cap = run_with_cache(&whole_dir, &cache_dir, &["check"]);
    assert!(
        !c_cap.status.success(),
        "consumer must reject capture escape"
    );
    assert!(!w_cap.status.success(), "whole must reject capture escape");
    let c_cap_codes = error_codes(&c_cap);
    let w_cap_codes = error_codes(&w_cap);
    assert_eq!(c_cap_codes, w_cap_codes, "capture diagnostics must match");
    assert!(
        c_cap_codes.iter().any(|c| c == "FLICK-T118"),
        "expected FLICK-T118, got {c_cap_codes:?}"
    );

    // 4. Rejected double move agrees between separate-package consumer and whole-source build.
    fs::write(consumer_dir.join("src/App/Main.fl"), CONSUMER_BAD_MOVE).expect("write bad move");
    fs::write(whole_dir.join("src/App/Main.fl"), CONSUMER_BAD_MOVE).expect("write whole move");
    let c_move = run_with_cache(&consumer_dir, &cache_dir, &["check"]);
    let w_move = run_with_cache(&whole_dir, &cache_dir, &["check"]);
    assert!(!c_move.status.success(), "consumer must reject double move");
    assert!(!w_move.status.success(), "whole must reject double move");
    let c_move_codes = error_codes(&c_move);
    let w_move_codes = error_codes(&w_move);
    assert_eq!(c_move_codes, w_move_codes, "move diagnostics must match");
    assert!(
        c_move_codes.iter().any(|c| c == "FLICK-T106"),
        "expected FLICK-T106, got {c_move_codes:?}"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn cache_invalidates_on_public_storage_changes_and_preserves_private_edits_1282() {
    let root = project(
        "iface_storage_1282_cache",
        &[
            ("flick.toml", APP_NO_PRELUDE),
            ("src/Storage/Lib.fl", PRODUCER_LIB),
            ("src/App/Main.fl", CONSUMER_OK),
        ],
    );
    let cache_dir = root.join("cache");

    // Cold check populates ModuleStore; warm check restores both modules.
    let cold = run_with_cache(&root, &cache_dir, &["check", "--timings"]);
    assert!(
        cold.status.success(),
        "cold check failed:\n{}",
        String::from_utf8_lossy(&cold.stderr)
    );
    assert_eq!(
        checked_module_count(&cold),
        2,
        "cold check checks both modules"
    );
    let warm = run_with_cache(&root, &cache_dir, &["check", "--timings"]);
    assert!(warm.status.success());
    assert_eq!(
        checked_module_count(&warm),
        0,
        "warm check restores both modules"
    );
    let base_iface = inspect_iface(&root, &cache_dir, "Storage.Lib");
    let base_fp = iface::fingerprint(&base_iface).expect("base fp");

    // Private implementation edit: interface fingerprint is preserved and only Storage.Lib re-checks.
    let private_lib = PRODUCER_LIB.replace("let private_delta () = 1", "let private_delta () = 2");
    fs::write(root.join("src/Storage/Lib.fl"), &private_lib).expect("write private edit");
    let warm_private = run_with_cache(&root, &cache_dir, &["check", "--timings"]);
    assert!(
        warm_private.status.success(),
        "check after private edit failed:\n{}",
        String::from_utf8_lossy(&warm_private.stderr)
    );
    assert_eq!(
        checked_module_count(&warm_private),
        1,
        "private body edit must re-check only Storage.Lib, not App.Main"
    );
    let after_private = inspect_iface(&root, &cache_dir, "Storage.Lib");
    assert_eq!(
        iface::fingerprint(&after_private).expect("private fp"),
        base_fp,
        "private edit must preserve interface fingerprint"
    );

    // Public field mode edit (`mut count` -> immutable `count`): fingerprint changes & breaks bump write.
    let immutable_lib = PRODUCER_LIB
        .replace(
            "type alias Counter = { id : Int; mut count : Int }",
            "type alias Counter = { id : Int; count : Int }",
        )
        .replace("c.count = c.count + private_delta ()\n  c.count", "c.count");
    fs::write(root.join("src/Storage/Lib.fl"), &immutable_lib).expect("write immutable edit");
    let after_imm = inspect_iface(&root, &cache_dir, "Storage.Lib");
    assert_ne!(
        iface::fingerprint(&after_imm).expect("imm fp"),
        base_fp,
        "public field mode change must change interface fingerprint"
    );

    // Public opaque capability edit (`Vault Int` -> `Vault (Ref Int)`): invalidates consumer's Fiber.spawn!
    let non_send_vault_lib = PRODUCER_LIB
        .replace(
            "opaque type Vault = Vault Int",
            "import Ref\nopaque type Vault = Vault (Ref Int)",
        )
        .replace(
            "make_vault : Int -> Vault\nlet make_vault n = Vault n",
            "make_vault : Int ->{Alloc} Vault\nlet make_vault n = Vault (Ref.make n)",
        );
    fs::write(root.join("src/Storage/Lib.fl"), &non_send_vault_lib).expect("write vault edit");
    let bad_vault = run_with_cache(&root, &cache_dir, &["check"]);
    assert!(
        !bad_vault.status.success(),
        "removing Vault's Share/Send capability must invalidate consumer cache and fail"
    );
    let codes = error_codes(&bad_vault);
    assert!(
        codes.iter().any(|c| c == "FLICK-T120"),
        "expected FLICK-T120 after Vault loses Send, got {codes:?}\n{}",
        String::from_utf8_lossy(&bad_vault.stderr)
    );

    // Corrupting cached module store files safely triggers a clean rebuild once source is restored.
    fs::write(root.join("src/Storage/Lib.fl"), PRODUCER_LIB).expect("restore lib");
    let mut corrupted = 0usize;
    if let Ok(entries) = fs::read_dir(cache_dir.join("flick/modules")) {
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_file() {
                let _ = fs::write(&path, b"{corrupt cache entry");
                corrupted += 1;
            }
        }
    }
    assert!(corrupted > 0, "expected cached module files to exist");
    let rebuilt = run_with_cache(&root, &cache_dir, &["check", "--timings"]);
    assert!(
        rebuilt.status.success(),
        "corrupt cache must rebuild cleanly:\n{}",
        String::from_utf8_lossy(&rebuilt.stderr)
    );
    assert_eq!(
        checked_module_count(&rebuilt),
        2,
        "corrupted module store entries must force a clean re-check"
    );
}

#[test]
#[ignore = "runs JS build via official component; run `just e2e-tests`"]
fn producer_consumer_js_build_and_run_matches_whole_source_1282() {
    let root = project(
        "iface_storage_1282_build",
        &[
            ("storage_lib/flick.toml", LIB_MANIFEST),
            ("storage_lib/src/Storage/Lib.fl", PRODUCER_LIB),
            ("consumer/flick.toml", APP_WITH_LIB),
            ("consumer/src/App/Main.fl", CONSUMER_OK),
            ("whole/flick.toml", APP),
            ("whole/src/Storage/Lib.fl", PRODUCER_LIB),
            ("whole/src/App/Main.fl", CONSUMER_OK),
        ],
    );
    let consumer_dir = root.join("consumer");
    let whole_dir = root.join("whole");

    for dir in [&consumer_dir, &whole_dir] {
        let build = flick_in(dir, &["build", "--target", "js"]);
        assert!(
            build.status.success(),
            "build failed in {}:\n{}",
            dir.display(),
            String::from_utf8_lossy(&build.stderr)
        );
    }
    // Second build of consumer hits build cache.
    let warm = flick_in(&consumer_dir, &["build", "--target", "js"]);
    assert!(warm.status.success());
    assert!(
        String::from_utf8_lossy(&warm.stderr).contains("Restoring cached artifacts"),
        "expected warm build cache hit:\n{}",
        String::from_utf8_lossy(&warm.stderr)
    );

    let run = |dir: &Path| {
        let out = Command::new("node")
            .arg(dir.join("dist/flick-main.js"))
            .current_dir(dir)
            .output()
            .expect("node executes");
        assert!(
            out.status.success(),
            "node failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    // first = 11, second = 11 + 4 = 15, crossed = 100, ticket = 5 -> 131
    assert_eq!(run(&consumer_dir), "131\n");
    assert_eq!(run(&whole_dir), "131\n");
}
