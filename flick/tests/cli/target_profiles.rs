use crate::common;

use common::flick_in;

fn diagnostic_codes(stderr: &[u8]) -> Vec<String> {
    String::from_utf8(stderr.to_vec())
        .expect("utf-8 stderr")
        .lines()
        .filter(|line| !line.trim().is_empty())
        .map(|line| {
            let v: serde_json::Value = serde_json::from_str(line).expect("NDJSON diagnostic");
            v["code"].as_str().expect("diagnostic code").to_owned()
        })
        .collect()
}

#[test]
fn check_target_and_environment_flags_switch_when_and_effect_profiles() {
    let dir = common::project(
        "target_profiles_switch",
        &[
            (
                "flick.toml",
                "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\nenvironment = \"js/node\"\n",
            ),
            (
                "src/WebOnly.fl",
                "@when \"js\"\nmodule WebOnly exposing (tag)\ntag : String\nlet tag = \"div\"\n",
            ),
            (
                "src/App/Lib.fl",
                r"module App.Lib exposing (view, query)
import WebOnly

service Database =
  run_sql : String ->{} String

view : Unit -> String
let view () = WebOnly.tag

query : String ->{Database} String
let query sql = Database.run_sql sql
",
            ),
        ],
    );

    // Default environment (js/node) accepts both `@when "js"` and `Database`.
    let ok = flick_in(&dir, &["check"]);
    assert_eq!(
        ok.status.code(),
        Some(0),
        "default js/node should pass: {}",
        String::from_utf8_lossy(&ok.stderr)
    );

    // `--environment js/browser` accepts `@when "js"` but rejects unhandled `Database` (FLICK-E020).
    let browser = flick_in(
        &dir,
        &[
            "check",
            "--diagnostics",
            "json",
            "--environment",
            "js/browser",
        ],
    );
    assert_eq!(browser.status.code(), Some(1), "{browser:?}");
    assert_eq!(diagnostic_codes(&browser.stderr), ["FLICK-E020"]);

    // `--target vm` (resolving `vm/native`) rejects BOTH `@when "js"` (FLICK-P064) and `Database` (FLICK-E020).
    let vm = flick_in(&dir, &["check", "--diagnostics", "json", "--target", "vm"]);
    assert_eq!(vm.status.code(), Some(1), "{vm:?}");
    let mut vm_codes = diagnostic_codes(&vm.stderr);
    vm_codes.sort();
    assert_eq!(vm_codes, ["FLICK-E020", "FLICK-P064"]);

    // `--environment vm/native` produces the same early diagnostics without editing `flick.toml`.
    let vm_env = flick_in(
        &dir,
        &[
            "check",
            "--diagnostics",
            "json",
            "--environment",
            "vm/native",
        ],
    );
    assert_eq!(vm_env.status.code(), Some(1), "{vm_env:?}");
    let mut vm_env_codes = diagnostic_codes(&vm_env.stderr);
    vm_env_codes.sort();
    assert_eq!(vm_env_codes, ["FLICK-E020", "FLICK-P064"]);
}

#[test]
fn check_rejects_malformed_mismatched_and_unknown_target_profile_flags() {
    let dir = common::project(
        "target_profiles_invalid",
        &[
            (
                "flick.toml",
                "schema-version = 1\n[project]\nkind = \"lib\"\n",
            ),
            (
                "src/Lib.fl",
                "module Lib exposing (x)\nx : Int\nlet x = 1\n",
            ),
        ],
    );

    // Malformed `--environment` (missing `<backend>/<platform>`) -> FLICK-P065, exit 2.
    let malformed = flick_in(
        &dir,
        &["check", "--diagnostics", "json", "--environment", "browser"],
    );
    assert_eq!(malformed.status.code(), Some(2), "{malformed:?}");
    assert_eq!(diagnostic_codes(&malformed.stderr), ["FLICK-P065"]);

    // Mismatched `--target` and `--environment` -> FLICK-P065, exit 2.
    let mismatch = flick_in(
        &dir,
        &[
            "check",
            "--diagnostics",
            "json",
            "--target",
            "go",
            "--environment",
            "js/browser",
        ],
    );
    assert_eq!(mismatch.status.code(), Some(2), "{mismatch:?}");
    assert_eq!(diagnostic_codes(&mismatch.stderr), ["FLICK-P065"]);

    // Unknown `--target` -> FLICK-P059, exit 2.
    let unknown = flick_in(
        &dir,
        &[
            "check",
            "--diagnostics",
            "json",
            "--target",
            "swiftui-missing",
        ],
    );
    assert_eq!(unknown.status.code(), Some(2), "{unknown:?}");
    assert_eq!(diagnostic_codes(&unknown.stderr), ["FLICK-P059"]);
}
