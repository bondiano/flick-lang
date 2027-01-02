//! Go functions that read and write bytes in place: a loan of a range, a
//! borrowed lease and one whose slot Go keeps.
//!
//! Ignored by default because building and executing Go binaries needs `go` on `PATH`;
//! runs in `just e2e-go` and `just e2e-tests`.

mod common;
#[path = "go_direct_ffi/proxy.rs"]
mod proxy;

use std::fs;
use std::process::Command;

use common::{APP, flick_in, project};
use serde_json::Value;

const LOANS_GO: &str = include_str!("go_byte_loans/loans.go");
const KEPT_GO: &str = include_str!("go_byte_loans/kept.go");
const MAIN: &str = include_str!("go_byte_loans/Main.fl");

/// What the program prints, before the lines that measure.
const EXPECTED: &str = "\
local=Ok \"[9 7]+0\"
copy=[1, 2, 3]
ranges=Ok \"[2 3 4]+0\"; Ok \"[]+0\"; Ok 5; Ok (); Ok (Ok 2); [2, 3, 2, 3, 4, 5, 9, 7]
overlap=refused after 0 calls
load=4, the disk is gone, 1 [4, 4, 4, 4, 4, 5, 9, 7]
linger=timed out, 1 [77, 4, 4, 4, 4, 5, 9, 7]
keep=kept, 0 none, 1 [88, 88, 88, 88, 88, 88, 88, 88]
serve=timed out, 1 [66, 88, 88, 88, 88, 88, 88, 88]
callback=Ok 69, 103
same=Ok false, Ok true
";

/// The bytes one call allocates, from a line such as `copied=4096 1`.
fn allocated(line: Option<&str>, name: &str) -> u32 {
    line.and_then(|line| line.strip_prefix(name)?.split(' ').next()?.parse().ok())
        .unwrap_or_else(|| panic!("no line of `{name}`: {line:?}"))
}

#[test]
#[ignore = "needs Go"]
fn go_reads_and_writes_bytes_in_place() {
    let base = project(
        "go_byte_loans",
        &[
            (
                "flick.toml",
                &format!(
                    "{APP}\n[build]\ntarget = \"go\"\n\
                     [target.go.dependencies]\n\
                     \"example.com/flicktest/loans\" = \"v1.0.0\"\n"
                ),
            ),
            ("src/App/Main.fl", MAIN),
            ("src/App/kept.go", KEPT_GO),
        ],
    );
    let (proxy_dir, cache) = (base.join("proxy"), base.join("gomodcache"));
    proxy::remove_readonly_tree(&cache);
    fs::create_dir_all(&cache).expect("gomodcache");
    proxy::write_module(
        &proxy_dir,
        "example.com/flicktest/loans",
        "v1.0.0",
        &[("loans.go", LOANS_GO)],
    );
    for profile in ["debug", "release"] {
        let run = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(["run", "--profile", profile])
            .current_dir(&base)
            .env_remove("NO_COLOR")
            .env("GOPROXY", proxy::file_url(&proxy_dir))
            .env("GONOSUMDB", "*")
            .env("GOSUMDB", "off")
            .env("GOMODCACHE", &cache)
            .output()
            .expect("flick runs");
        let out = String::from_utf8_lossy(&run.stdout);
        assert!(
            run.status.success(),
            "{profile}: {out}\n{}",
            String::from_utf8_lossy(&run.stderr)
        );
        let measured = out
            .strip_prefix(EXPECTED)
            .unwrap_or_else(|| panic!("{profile}: {out}"));
        let mut lines = measured.lines();
        // a loan of 4 KiB allocates what holds the range and no payload
        assert!(allocated(lines.next(), "in place=") < 1024, "{measured}");
        assert!(allocated(lines.next(), "copied=") >= 4096, "{measured}");
    }
    proxy::remove_readonly_tree(&cache);
}

const REFUSED: &str = "\
module App.Main exposing (..)

import Buffer.Range exposing (Range, Writer)
import BufferPool exposing (Lease)
import UInt8

taken : Lease t m n UInt8 -> Lease t m n Int32 ->{IO} Int
foreign taken from \"example.com/p\" \"F\"
  retention call
  reviewed \"p@1.0.0\"

wide : Range u Int32 ->{mut u} Int
foreign wide from \"example.com/p\" \"F\"
  retention call
  reviewed \"p@1.0.0\"

any : Writer u a ->{mut u} Int
foreign any from \"example.com/p\" \"F\"
  retention call
  reviewed \"p@1.0.0\"

inside : List (Range u UInt8) ->{IO, mut u} Int
foreign inside from \"example.com/p\" \"F\"
  retention call
  reviewed \"p@1.0.0\"

given_back : Int ->{IO} Option (Lease t m n UInt8)
foreign given_back from \"example.com/p\" \"F\"
  retention call
  reviewed \"p@1.0.0\"
";

/// The messages of `code` when the project of `target` is checked.
fn refusals(target: &str, source: &str) -> Vec<String> {
    let root = project(
        &format!("byte_loans_refused_{target}"),
        &[
            (
                "flick.toml",
                &format!("{APP}\n[build]\ntarget = \"{target}\"\n"),
            ),
            ("src/App/Main.fl", source),
        ],
    );
    let checked = flick_in(&root, &["check", "--diagnostics", "json"]);
    String::from_utf8(checked.stderr)
        .expect("UTF-8")
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter(|d| d["code"] == "FLICK-F013")
        .map(|d| d["message"].as_str().expect("message").to_owned())
        .collect()
}

#[test]
fn only_bytes_that_are_a_parameter_of_their_own_reach_a_host_in_place() {
    let mut reasons = vec![
        ("Range u Int32", "only elements of type `UInt8`"),
        ("Writer u a", "only elements of type `UInt8`"),
        ("Range u UInt8", "a parameter of their own"),
        ("Lease t m n UInt8", "a parameter of their own"),
    ];
    refused("go", &reasons);
    // JavaScript gets no slot of a pool at all, as `taken` asks for too
    let slot = ("Lease t m n UInt8", "the memory of all slots");
    reasons.pop();
    reasons.insert(0, slot);
    reasons.push(slot);
    refused("js", &reasons);
}

fn refused(target: &str, reasons: &[(&str, &str)]) {
    let messages = refusals(target, REFUSED);
    assert_eq!(messages.len(), reasons.len(), "{messages:#?}");
    for (message, (ty, reason)) in messages.iter().zip(reasons) {
        assert!(message.contains(&format!("`{ty}`")), "{message}");
        assert!(message.contains(reason), "{message}");
    }
}
