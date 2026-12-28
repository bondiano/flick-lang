//! Two modules with the same code: the store keeps one copy of the code,
//! and the program keeps two modules, each with its own manifest and its
//! own initialization (D21). The VM side, where each instance initializes
//! and keeps its state on its own, is tested in `flick-vm`.

use super::super::package_tests::{TempDir, manifest, write_files};
use super::build_program;
use crate::iface::Namespace;
use crate::ir::identity::{
    ContentId, ContentStore, DecodeLimits, InitStep, MemoryHost, ModuleManifest, publish_program,
    resolve_program,
};

const TWIN: &str = "exposing (seed)\n\nseed : Int\nlet seed = 7 * 6\n";

#[test]
fn modules_with_the_same_code_share_its_objects_and_initialize_apart() {
    let checkout = TempDir::new("program-shared");
    let app = checkout.0.join("app");
    let a = format!("module Twin.A {TWIN}");
    let b = format!("module Twin.B {TWIN}");
    write_files(
        &app,
        &[
            ("flick.toml", &manifest("app", "0.1.0", "")),
            ("src/Twin/A.fl", &a),
            ("src/Twin/B.fl", &b),
            (
                "src/App.fl",
                "module App exposing (main)\n\nimport Twin.A\nimport Twin.B\n\n\
                 main : Int\nlet main = Twin.A.seed + Twin.B.seed\n",
            ),
        ],
    );
    let build = build_program(&app, &[("App__own", "main")]).expect("a program");
    let store = ContentStore::new(MemoryHost::default());
    let root = publish_program(&store, &build).expect("published");
    let closure = resolve_program(&store, root, DecodeLimits::DEFAULT).expect("a closure");
    let twin = |name: &str| {
        let address = (closure.manifest.modules.iter())
            .find(|(module, _)| module == name)
            .expect("a module")
            .1;
        (address, &closure.modules[&address])
    };
    let ((a, a_manifest), (b, b_manifest)) = (twin("Twin.A"), twin("Twin.B"));
    assert_ne!(a, b, "two modules, two manifests");
    let seed = |manifest: &ModuleManifest| {
        let entry = manifest.lookup(Namespace::Value, "seed").expect("seed");
        (entry.def_id.clone(), entry.body.expect("a body"))
    };
    let ((a_seed, a_body), (b_seed, b_body)) = (seed(a_manifest), seed(b_manifest));
    assert_eq!(a_body, b_body, "one body object for both");
    assert!(closure.objects.contains_key(&ContentId::from(a_body)));
    assert_ne!(a_seed, b_seed, "each module defines its own `seed`");
    assert_eq!(a_manifest.initialization, [InitStep::Value(a_seed)]);
    assert_eq!(b_manifest.initialization, [InitStep::Value(b_seed)]);
}
