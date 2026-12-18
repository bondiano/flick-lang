//! Keys from labeled inputs: each meaningful axis misses alone, and what the
//! action does not read keeps its result.

use super::outputs;
use crate::ir::identity::{ActionError, ActionKey, ContentStore, MemoryHost};
use crate::project::cache::Key;
use crate::project::lock::LockedBackend;

const PROVIDER: &str = "flick:emit:v1";

fn backend(id: &str, sha256: &str) -> LockedBackend {
    LockedBackend {
        id: id.to_owned(),
        version: "1.0.0".to_owned(),
        sha256: sha256.to_owned(),
        url: "https://a.example/backend.wasm".to_owned(),
    }
}

/// The key of an emission over `inputs` with the backend `pin`.
fn emit(provider: &str, inputs: &[(&str, &str)], pin: &LockedBackend) -> ActionKey {
    let mut key = Key::default();
    for (label, bytes) in inputs {
        key.add(*label, bytes.as_bytes());
    }
    key.backend_action_key(provider, pin)
}

#[test]
fn each_input_provider_and_target_axis_misses_alone() {
    let store = ContentStore::new(MemoryHost::default());
    let js = backend("js", "aa");
    let inputs = [
        ("src/App.fl", "let main = 1"),
        ("flick.toml", "[package]"),
        ("target", "js"),
    ];
    let built = emit(PROVIDER, &inputs, &js);
    let files = outputs(&[("app.js", b"main()"), ("app.js.map", b"{}")]);
    store.publish_action(built, &files).expect("published");

    // the same inputs in another order are the same action
    let reordered = [inputs[2], inputs[0], inputs[1]];
    assert_eq!(emit(PROVIDER, &reordered, &js), built);
    assert_eq!(store.resolve_action(built).expect("a hit").outputs, files);

    let edited = [("src/App.fl", "let main = 2"), inputs[1], inputs[2]];
    let retargeted = [inputs[0], inputs[1], ("target", "go")];
    let variants = [
        ("an input", emit(PROVIDER, &edited, &js)),
        ("the provider", emit("flick:emit:v2", &inputs, &js)),
        ("the target", emit(PROVIDER, &retargeted, &js)),
        ("the backend", emit(PROVIDER, &inputs, &backend("go", "aa"))),
        (
            "its component",
            emit(PROVIDER, &inputs, &backend("js", "ab")),
        ),
    ];
    for (axis, key) in variants {
        assert_ne!(key, built, "{axis}");
        assert!(
            matches!(store.resolve_action(key), Err(ActionError::Unrecorded)),
            "{axis} misses"
        );
    }
    // the old mapping still answers its own inputs
    assert_eq!(store.resolve_action(built).expect("a hit").outputs, files);
    // a mirror of the same component keeps the action
    let mirrored = LockedBackend {
        url: "https://b.example/backend.wasm".to_owned(),
        ..js
    };
    assert_eq!(emit(PROVIDER, &inputs, &mirrored), built);
}
