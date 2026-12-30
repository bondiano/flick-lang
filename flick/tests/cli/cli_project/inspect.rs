use super::*;
use flick_core::iface;
use std::fs;

#[test]
fn inspect_prints_each_representation() {
    let dir = project(
        "cli_inspect",
        &[("flick.toml", STD_LIB), ("src/Lib/Api.fl", API)],
    );
    for (args, expected) in [
        (&["inspect", "Lib.Api", "--emit", "ast"][..], "SourceFile"),
        (
            &["inspect", "Lib.Api", "--emit", "typed-ir"],
            "module Lib.Api",
        ),
        (
            &["inspect", "Lib.Api", "--emit", "output"],
            "export const measure",
        ),
        (
            &["inspect", "Lib.Api", "--emit", "output", "--typescript"],
            "export const measure",
        ),
        (
            &["inspect", "Lib.Api", "--emit", "iface"],
            "\"module\": \"Lib.Api\"",
        ),
        (&["inspect", "Lib.Api", "--emit", "mapping"], "\"mappings\""),
    ] {
        let out = flick_in(&dir, args);
        assert_eq!(code(&out), Some(0), "{args:?}: {out:?}");
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(text.contains(expected), "{args:?}: `{expected}` in\n{text}");
    }
    assert_eq!(
        code(&flick_in(
            &dir,
            &["inspect", "Lib.Nope", "--emit", "output"]
        )),
        Some(2)
    );
}

#[test]
fn inspect_and_build_do_not_publish_a_broken_interface() {
    let broken = "module Lib.Api exposing (value)\nvalue : Int\nlet value = missingValue\n";
    let dir = project(
        "cli_inspect_broken_interface",
        &[("flick.toml", LIB), ("src/Lib/Api.fl", broken)],
    );
    for args in [&["inspect", "Lib.Api", "--emit", "iface"][..], &["build"]] {
        let out = flick_in(&dir, args);
        assert_ne!(code(&out), Some(0), "{args:?}: {out:?}");
        assert!(out.stdout.is_empty(), "{args:?}: {out:?}");
        let errors = String::from_utf8_lossy(&out.stderr);
        assert!(
            errors.contains("FLICK-T001") && errors.contains("missingValue"),
            "{errors}"
        );
        assert!(!dir.join("dist/Lib/Api.iface").exists());
    }
}

#[test]
fn inspect_writes_a_readable_builtin_interface() {
    let dir = project(
        "cli_inspect_builtin_interface",
        &[("flick.toml", STD_LIB), ("src/Lib/Api.fl", API)],
    );
    let output = flick_in(&dir, &["inspect", "Prelude", "--emit", "iface"]);
    assert_eq!(code(&output), Some(0), "{output:?}");
    let interface = iface::read(&output.stdout, "Prelude").expect("valid builtin");
    assert!(!interface.exports.is_empty());
}

#[test]
fn inspect_output_release_matches_build_release() {
    let source = concat!(
        "module App.Main exposing (main, helper)\n\n",
        "import Host\nimport Platform\n\n",
        "helper : Int -> Int\n",
        "let helper x = Option.with_default 0 (Some (x + 1))\n\n",
        "main : Unit ->{Host.Console; AppError} Unit\n",
        "let main () = Platform.stdout_line (show (helper 41))\n",
    );
    let dir = project(
        "cli_inspect_release_output",
        &[("flick.toml", APP), ("src/App/Main.fl", source)],
    );
    let built = flick_in(&dir, &["build", "--profile", "release"]);
    assert_eq!(code(&built), Some(0), "{built:?}");
    let expected = fs::read_to_string(dir.join("dist/App/Main.js")).expect("built Main.js");

    let inspected = flick_in(
        &dir,
        &[
            "inspect",
            "App.Main",
            "--emit",
            "output",
            "--profile",
            "release",
        ],
    );
    assert_eq!(code(&inspected), Some(0), "{inspected:?}");
    assert_eq!(String::from_utf8_lossy(&inspected.stdout), expected);

    let debug_inspected = flick_in(
        &dir,
        &[
            "inspect",
            "App.Main",
            "--emit",
            "output",
            "--profile",
            "debug",
        ],
    );
    assert_eq!(code(&debug_inspected), Some(0), "{debug_inspected:?}");
    assert_ne!(String::from_utf8_lossy(&debug_inspected.stdout), expected);
}

#[test]
fn inspect_defects_traces_resolved_references_and_rechecks_edits() {
    let manifest = format!(
        "{LIB}\n[dependencies]\nstd = \"{}\"\n[lint]\nno-let-assert = false\n",
        env!("CARGO_PKG_VERSION")
    );
    let first = r#"module Lib.Start exposing (first)

first : List String -> String
let first stops =
  let names = stops
  let assert [name, ..._] = names as "empty route"
  name
"#;
    let routes = r#"module Lib.Routes exposing (..)

import Lib.Start as Route
import Effect
import Exit

check_route : List String -> Unit
let check_route stops = ignore (Route.first stops)

missing : Int -> String
let missing n = if n == 0 then todo "missing" else show n

abort : String ->{} String
let abort text = Effect.die text

quotient : Int -> Int
let quotient n = Int.unsafe_div 12 n

data : String -> Exit e String
let data reason = Exit.die reason

type error EmptyRoute
safe : List String ->{; EmptyRoute} String
let safe stops =
  let [name, ..._] = stops else Fail.fail EmptyRoute
  name

later : String -> String
let later s = if s == "" then missing 0 else later ""

alias : List String -> String
let alias = Route.first

unsafe_route : List String ->{} String
let unsafe_route stops = Effect.or_die (safe stops)

unsafe_layer : Layer ri e ro -> Layer ri none ro
let unsafe_layer x = Layer.or_die x
"#;
    let dir = project(
        "cli_inspect_defects",
        &[
            ("flick.toml", &manifest),
            ("src/Lib/Start.fl", first),
            ("src/Lib/Routes.fl", routes),
        ],
    );
    let inspect = |module: &str| {
        let out = flick_in(&dir, &["inspect", module, "--emit", "defects"]);
        assert_eq!(code(&out), Some(0), "{out:?}");
        String::from_utf8(out.stdout).expect("utf-8 report")
    };
    assert_eq!(
        inspect("Lib.Routes"),
        "Potential defects in Lib.Routes\n\
         Lib.Routes.abort -> Effect.die (Lib.Routes:14)\n\
         Lib.Routes.alias -> Lib.Start.first -> let assert (Lib.Start:6)\n\
         Lib.Routes.check_route -> Lib.Start.first -> let assert (Lib.Start:6)\n\
         Lib.Routes.later -> Lib.Routes.missing -> todo (Lib.Routes:11)\n\
         Lib.Routes.missing -> todo (Lib.Routes:11)\n\
         Lib.Routes.quotient -> Int.unsafe_div (Lib.Routes:17)\n\
         Lib.Routes.unsafe_layer -> Layer.or_die (Lib.Routes:38)\n\
         Lib.Routes.unsafe_route -> Effect.or_die (Lib.Routes:35)\n"
    );

    fs::write(
        dir.join("src/Lib/Start.fl"),
        first
            .replace("let assert", "let")
            .replace("as \"empty route\"", "else \"unknown\""),
    )
    .expect("edit");
    assert_eq!(
        inspect("Lib.Start"),
        "Potential defects in Lib.Start\nNo known defect sources found.\n"
    );
    let after = inspect("Lib.Routes");
    assert!(
        !after.contains("Lib.Start") && after.contains("Effect.die"),
        "{after}"
    );
}

const DOOR: &str = concat!(
    "module Shop.Door exposing (Event(..), Phase(..), State, initial, observe, step)\n\n",
    "import Machine exposing (plugin machine)\n\n",
    "machine Door {\n  data { visits : Int }\n  initial Closed { visits = 0 }\n",
    "  state Closed | Open\n  event Push\n  reason Worn\n\n",
    "  on Closed + Push when data.visits < 1000 -> Open { visits = data.visits + 1 }\n",
    "  on Open + Push -> reject Worn\n  otherwise reject\n}\n",
);

/// The rules of a module's machine, and of a package only what it publishes.
#[test]
fn inspect_reads_a_machine() {
    let packages = concat!(
        crate::official_packages!(),
        "machine = \"",
        env!("CARGO_PKG_VERSION"),
        "\"\n"
    );
    let shop = project(
        "cli_inspect_machine/shop",
        &[
            (
                "flick.toml",
                &format!("schema-version = 1\n\n[project]\nkind = \"lib\"\n\n{packages}"),
            ),
            ("src/Shop/Door.fl", DOOR),
        ],
    );
    let read = |dir: &Path, module: &str| -> serde_json::Value {
        let out = flick_in(dir, &["inspect", module, "--emit", "machine"]);
        assert_eq!(code(&out), Some(0), "{out:?}");
        serde_json::from_slice(&out.stdout).expect("JSON")
    };
    let own = read(&shop, "Shop.Door");
    assert_eq!(own["name"], "State$machine");
    assert_eq!(own["unsupported"], serde_json::Value::Null);
    assert_eq!(own["graph"]["transitions"][0]["id"], "Closed+Push");
    assert_eq!(own["model"]["rules"].as_array().map(Vec::len), Some(2));

    let app = project(
        "cli_inspect_machine/app",
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n{packages}shop = {{ path = \"../shop\" }}\n"
                ),
            ),
            (
                "src/App/Main.fl",
                "module App.Main exposing (start)\n\nimport Shop.Door as Door\n\nlet start = Door.initial\n",
            ),
        ],
    );
    let closed = read(&app, "Shop.Door");
    assert_eq!(closed["digest"], own["digest"]);
    assert!(closed.get("model").is_none(), "{closed}");
    assert!(!closed.to_string().contains("Worn"), "{closed}");
    assert!(
        closed["missing"]
            .as_str()
            .is_some_and(|why| why.contains("publish model")),
        "{closed}"
    );
    let open = DOOR.replace("otherwise reject", "otherwise reject\n  publish model");
    fs::write(shop.join("src/Shop/Door.fl"), open).expect("write");
    let open = read(&app, "Shop.Door");
    assert_eq!(open["model"]["rules"], own["model"]["rules"]);

    let out = flick_in(&app, &["inspect", "App.Main", "--emit", "machine"]);
    assert_ne!(code(&out), Some(0), "{out:?}");
    assert!(stderr(&out).contains("no `machine` block"), "{out:?}");
}
