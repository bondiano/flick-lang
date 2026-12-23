//! Integration tests for standalone `packages/ui` extraction:
//! - Building an external consumer offline and locked for both JS (`Ui`/`ui {}`/`component`)
//!   and VM (portable `Ui.Core` without `@ts` or `FLICK-P064`).
//! - Verifying a third-party package plugin declaring `ui` and `component` heads
//!   compiles and expands with zero `FLICK-P044` collision.

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use flick_core::DEFAULT_STD_VERSION;
use flick_core::implicit_packages::official_packages;

use crate::common::{build_seed_dir, flick_in, project};

fn release_cli(dir: &Path, store: &Path, seed: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .env("FLICK_NO_CHECKOUT_STD", "1")
        .env_remove("FLICK_STD_PATH")
        .env("FLICK_STORE", store)
        .env("XDG_CACHE_HOME", store.join("cache"))
        .env("FLICK_SEED_DIR", seed)
        .env_remove("NO_COLOR")
        .output()
        .expect("flick runs")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
#[allow(clippy::too_many_lines)]
fn external_ui_package_builds_offline_locked_for_js_and_vm() {
    let all_official: Vec<&str> = official_packages().collect();
    let seed = build_seed_dir(
        "ui-extraction-seed",
        &all_official,
        DEFAULT_STD_VERSION,
        |_, t| t,
    );
    let store = project("ui-extraction-store", &[]);
    fs::create_dir_all(&store).expect("store");

    // 1. JS consumer using `ui {}`, `component`, `Atom`, and `Ui`.
    let js_manifest = format!(
        "schema-version = 1\n\n\
         [project]\nkind = \"app\"\nentry = \"App.Main\"\n\n\
         [dependencies]\nstd = \"{DEFAULT_STD_VERSION}\"\nui = \"{DEFAULT_STD_VERSION}\"\n"
    );
    let js_main = "module App.Main exposing (main, counter)\n\n\
                   import Atom\n\
                   import Ui exposing (Ui, plugin component, plugin ui)\n\n\
                   count : Atom.Writable Int\n\
                   let count = Atom.make 0\n\n\
                   component counter () = ui { text (show (Atom.value count)) }\n\n\
                   main : Unit -> Unit\n\
                   let main () =\n  \
                     let _ : Ui = Ui.render counter ()\n  \
                     ()\n";
    let js_app = project(
        "ui-extraction-js-app",
        &[("flick.toml", &js_manifest), ("src/App/Main.fl", js_main)],
    );
    let install = release_cli(&js_app, &store, &seed, &["install", "--offline"]);
    assert!(
        install.status.success(),
        "js install: {}",
        text(&install.stderr)
    );
    assert!(js_app.join("flick.lock").is_file(), "flick.lock created");
    let locked = release_cli(
        &js_app,
        &store,
        &seed,
        &["install", "--offline", "--locked"],
    );
    assert!(
        locked.status.success(),
        "js install --locked: {}",
        text(&locked.stderr)
    );

    let js_build = release_cli(
        &js_app,
        &store,
        &seed,
        &["build", "--offline", "--target", "js"],
    );
    assert!(
        js_build.status.success(),
        "js build: {}",
        text(&js_build.stderr)
    );
    assert!(js_app.join("dist/Ui.js").is_file(), "emitted dist/Ui.js");
    assert!(
        js_app.join("dist/App/Main.js").is_file(),
        "emitted dist/App/Main.js"
    );

    // 2. VM consumer importing portable `Ui.Core` (zero `@ts`, zero `FLICK-P064`).
    let vm_manifest = format!(
        "schema-version = 1\n\n\
         [project]\nkind = \"app\"\nentry = \"App.Main\"\n\n\
         [build]\ntarget = \"vm\"\n\n\
         [dependencies]\nstd = \"{DEFAULT_STD_VERSION}\"\nui = \"{DEFAULT_STD_VERSION}\"\n"
    );
    let vm_main = "module App.Main exposing (main, ready)\n\n\
                   import Host\n\
                   import Platform\n\
                   import Ui.Core exposing (Lifecycle)\n\n\
                   ready : Lifecycle s -> String\n\
                   let ready _ = \"portable-ui-core\"\n\n\
                   main : Unit ->{Host.Console} Unit\n\
                   let main () = Platform.stdout_line \"vm-ui-core-ok\"\n";
    let vm_app = project(
        "ui-extraction-vm-app",
        &[("flick.toml", &vm_manifest), ("src/App/Main.fl", vm_main)],
    );
    let vm_install = release_cli(&vm_app, &store, &seed, &["install", "--offline"]);
    assert!(
        vm_install.status.success(),
        "vm install: {}",
        text(&vm_install.stderr)
    );
    assert!(vm_app.join("flick.lock").is_file(), "vm flick.lock created");
    let vm_locked = release_cli(
        &vm_app,
        &store,
        &seed,
        &["install", "--offline", "--locked"],
    );
    assert!(
        vm_locked.status.success(),
        "vm install --locked: {}",
        text(&vm_locked.stderr)
    );

    let vm_build = release_cli(
        &vm_app,
        &store,
        &seed,
        &["build", "--offline", "--target", "vm"],
    );
    assert!(
        vm_build.status.success(),
        "vm build: {}",
        text(&vm_build.stderr)
    );
    let vm_run = release_cli(
        &vm_app,
        &store,
        &seed,
        &["run", "--offline", "--target", "vm"],
    );
    assert!(vm_run.status.success(), "vm run: {}", text(&vm_run.stderr));
    assert_eq!(text(&vm_run.stdout), "vm-ui-core-ok\n");
}

#[test]
fn third_party_plugin_declaring_ui_and_component_heads_has_no_p044_collision() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let ui_toml = fs::read_to_string(repo_root.join("packages/ui/flick.toml"))
        .expect("packages/ui/flick.toml");
    let sha256 = ui_toml
        .lines()
        .find_map(|line| {
            line.trim()
                .strip_prefix("plugin-sha256 = \"")?
                .strip_suffix('"')
        })
        .expect("plugin-sha256 in packages/ui/flick.toml");
    let wasm_bytes = fs::read(repo_root.join("packages/ui/plugin/component.wasm"))
        .expect("packages/ui/plugin/component.wasm");

    let plugin_manifest = format!(
        "schema-version = 1\n\n\
         [package]\nname = \"custom-ui\"\nversion = \"0.1.0\"\n\
         plugin = \"plugin/component.wasm\"\n\
         plugin-sha256 = \"{sha256}\"\n\n\
         [project]\nkind = \"lib\"\n\n\
         [dependencies]\nstd = \"{DEFAULT_STD_VERSION}\"\n"
    );
    let custom_ui_src = "module Ui exposing (Ui(..), View(..), text, fragment, view, component)\n\n\
                         type Ui = Text String | Fragment (List Ui)\n\n\
                         type View p = View (p -> Ui)\n\n\
                         text : String -> Ui\n\
                         let text s = Text s\n\n\
                         fragment : List Ui -> Ui\n\
                         let fragment xs = Fragment xs\n\n\
                         view : (p -> Ui) -> View p\n\
                         let view f = View f\n\n\
                         component : (p -> Ui) -> p -> Ui\n\
                         let component f p = f p\n";
    let app_manifest = format!(
        "schema-version = 1\n\n\
         [project]\nkind = \"lib\"\n\n\
         [dependencies]\nstd = \"{DEFAULT_STD_VERSION}\"\n\
         custom-ui = {{ path = \"../custom-ui\" }}\n"
    );
    let app_main = "module App.Main exposing (banner, greeting)\n\n\
                    import Ui exposing (Ui, plugin component, plugin ui)\n\n\
                    banner : Ui\n\
                    let banner = ui {\n  text \"hello\"\n  text \"world\"\n}\n\n\
                    component greeting (name : String) = ui { text name }\n";

    let root = project(
        "ui-extraction-third-party-heads",
        &[
            ("custom-ui/flick.toml", &plugin_manifest),
            ("custom-ui/src/Ui.fl", custom_ui_src),
            ("app/flick.toml", &app_manifest),
            ("app/src/App/Main.fl", app_main),
        ],
    );
    fs::create_dir_all(root.join("custom-ui/plugin")).expect("plugin dir");
    fs::write(root.join("custom-ui/plugin/component.wasm"), &wasm_bytes).expect("write wasm");

    let checked = flick_in(
        root.join("app"),
        &["check", "--offline", "--color", "never"],
    );
    let stderr = text(&checked.stderr);
    assert!(
        !stderr.contains("FLICK-P044"),
        "compiler must not reserve `ui`/`component` heads: {stderr}"
    );
    assert!(
        checked.status.success(),
        "third-party ui/component plugin failed: {stderr}"
    );
}
