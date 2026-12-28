use super::{common, success};
use flick_core::project::config;
use flick_core::source::FileId;
use std::fs;
use std::path::Path;

/// The contract, the server and the client of Conduit, under the tight
/// `[lint]` thresholds of each.
#[test]
fn the_conduit_workspace_checks_and_is_formatted() {
    let dir = common::example("conduit", "examples/conduit-check");
    // The test copies only examples/conduit. Keep the client's checkout dependency.
    let manifest = dir.join("client/flick.toml");
    let text = fs::read_to_string(&manifest).expect("client manifest");
    let ui = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/ui");
    fs::write(
        &manifest,
        text.replace("\"../../../packages/ui\"", &format!("{ui:?}")),
    )
    .expect("relocate ui");
    success(&dir, &["check", "--warnings-as-errors"]);
    success(&dir, &["fmt", "--check"]);
}

/// The page mounts a portable program and runs its commands on the plain runtime.
#[test]
fn the_conduit_client_mounts_with_the_host_of_its_runtime() {
    let client = Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples/conduit/client");
    let text = fs::read_to_string(client.join("flick.toml")).expect("the client's flick.toml");
    let config = config::parse(&text, FileId::default()).expect("a valid flick.toml");
    let is_rt = !matches!(
        config
            .targets
            .get("js")
            .and_then(|t| t.get("runtime"))
            .map(|o| &o.value),
        Some(config::TargetValue::String(v)) if v == "effect"
    );
    assert!(is_rt, "Conduit commands require the plain runtime");
    let script = fs::read_to_string(client.join("src/main.js")).expect("the page's script");
    for (name, module) in [
        ("mount", "browser"),
        ("promiseFacade", "rt"),
        ("connect", "browser/history"),
    ] {
        let binding = format!("import {{ {name} }} from \"@flick-lang/runtime/{module}\"");
        assert!(script.contains(&binding), "missing {binding}:\n{script}");
    }
}
