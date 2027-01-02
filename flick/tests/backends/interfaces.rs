//! End-to-end tests proving a backend receives module interface inputs if and
//! only if its descriptor declares `flick.interface@0.1.0`, using both
//! `test/literal` (undeclared) and `test/literal-interfaces` (declared) as
//! real WebAssembly components.

use std::path::PathBuf;

use super::*;
use flick_core::iface;

fn build_with_component(
    name: &str,
    backend_id: &str,
    target_section: &str,
    wasm_rel_path: &str,
) -> (PathBuf, serde_json::Value, serde_json::Value) {
    let component = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join(wasm_rel_path);
    let bytes = fs::read(&component).unwrap_or_else(|e| {
        panic!(
            "missing component fixture `{}` (build with `just backend-fixtures`): {e}",
            component.display()
        )
    });
    let digest = flick_backend::sha256(&bytes);
    let config = format!(
        "{CONFIG}\n[build.backend]\nid = \"{backend_id}\"\nversion = \"1.0.0\"\n\
         sha256 = \"{digest}\"\ncomponent = \"backend.wasm\"\n\
         [target.{target_section}]\ncase = \"interfaces\"\n"
    );
    let root = project(
        name,
        &[
            ("flick.toml", &config),
            (
                "src/App.fl",
                "module App exposing (main)\nmain : Unit -> Unit\nlet main () = ()\n",
            ),
        ],
    );
    fs::write(root.join("backend.wasm"), &bytes).expect("write component");
    let built = flick_in(
        &root,
        &["build", "--timings", "--diagnostics", "json", "--offline"],
    );
    assert!(
        built.status.success(),
        "{backend_id} build failed: {built:?}"
    );
    let report: serde_json::Value = serde_json::from_slice(
        &fs::read(root.join("dist/interfaces-report.json")).expect("interfaces-report.json"),
    )
    .expect("parse report");
    let stderr = String::from_utf8(built.stderr).expect("UTF-8 stderr");
    let timings = stderr
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .find(|event| event["type"] == "timings")
        .expect("timings event");
    (root, report, timings)
}

#[test]
#[ignore = "requires just wasm-backends"]
fn literal_fixture_covers_declared_and_undeclared_interface_inputs() {
    // 1. `test/literal` does NOT declare `flick.interface@0.1.0`: receives zero interface inputs,
    //    while own `.iface` build artifacts are still emitted.
    let (plain_root, plain_report, plain_timings) = build_with_component(
        "backend_interfaces_undeclared",
        "test/literal",
        "literal",
        "target/wasm32-wasip2/release/flick_test_backend.wasm",
    );
    assert_eq!(plain_report["interface_input_count"], 0, "{plain_report}");
    assert_eq!(plain_report["modules_with_interface"], 0, "{plain_report}");
    assert_eq!(
        plain_report["builtin_with_interface_count"], 0,
        "{plain_report}"
    );
    let plain_module_count = plain_report["module_count"]
        .as_u64()
        .expect("plain module_count");
    assert!(
        plain_module_count >= 10,
        "core reachable modules must be present: {plain_report}"
    );
    assert_eq!(
        plain_report["builtin_without_interface_count"].as_u64(),
        Some(plain_module_count - 1),
        "{plain_report}"
    );
    assert!(
        plain_report["own_modules"]["App__own"].is_null(),
        "{plain_report}"
    );
    let app_iface_plain =
        fs::read(plain_root.join("dist/App__own.iface")).expect("App.iface written");
    iface::read(&app_iface_plain, "App__own").expect("valid own .iface artifact");
    let plain_metrics = plain_timings["metrics"].as_array().expect("metrics");
    assert!(
        !plain_metrics
            .iter()
            .any(|m| m["label"] == "interface_bytes"),
        "undeclared backend must report no interface_bytes: {plain_metrics:?}"
    );

    // 2. `test/literal-interfaces` DOES declare `flick.interface@0.1.0`: guest reads and
    //    SHA-256-verifies every own and built-in module's interface input.
    let (declared_root, declared_report, declared_timings) = build_with_component(
        "backend_interfaces_declared",
        "test/literal-interfaces",
        "literal-interfaces",
        "target/wasm32-wasip2/release/examples/interfaces.wasm",
    );
    let module_count = declared_report["module_count"]
        .as_u64()
        .expect("module_count");
    assert_eq!(
        module_count, plain_module_count,
        "declared and undeclared backends must see the same reachable module set: {declared_report}"
    );
    assert_eq!(
        declared_report["modules_with_interface"].as_u64(),
        Some(module_count),
        "every own and built-in module must carry a verified interface: {declared_report}"
    );
    assert_eq!(
        declared_report["interface_input_count"].as_u64(),
        Some(module_count),
        "{declared_report}"
    );
    assert_eq!(
        declared_report["builtin_without_interface_count"], 0,
        "{declared_report}"
    );
    let app_iface_declared =
        fs::read(declared_root.join("dist/App__own.iface")).expect("App.iface written");
    assert_eq!(app_iface_plain, app_iface_declared);
    assert_eq!(
        declared_report["own_modules"]["App__own"]["sha256"].as_str(),
        Some(flick_backend::sha256(&app_iface_declared).as_str()),
        "{declared_report}"
    );
    assert!(
        declared_report["sample_builtins"]["Prelude"]["sha256"]
            .as_str()
            .is_some_and(|s| s.len() == 64),
        "{declared_report}"
    );
    let declared_metrics = declared_timings["metrics"].as_array().expect("metrics");
    let iface_bytes = declared_metrics
        .iter()
        .find(|m| m["label"] == "interface_bytes")
        .and_then(|m| m["bytes"].as_u64())
        .expect("declared backend reports interface_bytes");
    assert!(iface_bytes > 0, "{declared_metrics:?}");
}
