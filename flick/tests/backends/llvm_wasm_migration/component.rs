//! WIT import reclamation, nested Result/Vec lowering, and synchronous Flick plugin (`pairs`) tests.

use std::fs;
use std::path::Path;

use wasmtime::component::{Component, Linker};
use wasmtime::{Engine, Store, StoreLimits, StoreLimitsBuilder};

use super::super::common::{flick_in, project};
use super::{NATIVE_TOOLS, copy_tree, require_llvm_tools};

type NestedPeer = Result<Vec<String>, Option<String>>;

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "verifies both Boundary.fl import reclamation and peer.wit nested result reclamation under tight Wasmtime memory limits"
)]
fn native_wasm32_component_reclaims_wit_imports_and_nested_results() -> wasmtime::Result<()> {
    if !require_llvm_tools() {
        return Ok(());
    }
    let std_path = concat!(env!("CARGO_MANIFEST_DIR"), "/../packages/std");
    let boundary_root = project(
        "llvm_wasm_import_reclaim",
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n[project]\nkind = \"lib\"\n\
                     [dependencies]\nstd = {{ path = \"{std_path}\" }}\n\
                     [build]\nenvironment = \"native/wasm32-component\"\n\
                     [target.native]\nwit = \"world.wit\"\n{NATIVE_TOOLS}"
                ),
            ),
            (
                "world.wit",
                include_str!("../../../../tools/wasm-perceus/wit/world.wit"),
            ),
            (
                "src/Boundary.fl",
                include_str!("../../../../tools/wasm-perceus/wit/src/Boundary.fl"),
            ),
        ],
    );
    let build = flick_in(
        &boundary_root,
        &["build", "--offline", "--profile", "release"],
    );
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let engine = Engine::default();
    let component = Component::from_file(&engine, boundary_root.join("dist/component.wasm"))?;
    let mut store = Store::new(
        &engine,
        StoreLimitsBuilder::new().memory_size(1 << 20).build(),
    );
    store.limiter(|limits| limits);
    let mut linker = Linker::<StoreLimits>::new(&engine);
    let text = "λ🍐".repeat(1024);
    linker
        .instance("bench:memory/input")?
        .func_wrap("text", move |_, (_index,): (i32,)| Ok((text.clone(),)))?;
    let guest = linker.instantiate(&mut store, &component)?;
    let measure = guest.get_typed_func::<(i32,), (i32,)>(&mut store, "measure")?;
    assert_eq!(measure.call(&mut store, (512,))?, (512 * 3072,));

    let peer_root = project(
        "llvm_wasm_nested_result",
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n[project]\nkind = \"lib\"\n\
                     [dependencies]\nstd = {{ path = \"{std_path}\" }}\n\
                     [build]\nenvironment = \"native/wasm32-component\"\n\
                     [target.native]\nwit = \"peer.wit\"\nworld = \"flick-client\"\n{NATIVE_TOOLS}"
                ),
            ),
            (
                "peer.wit",
                include_str!("../../../../tests/backends/wasm-peer/wit/peer.wit"),
            ),
            (
                "src/Client.fl",
                include_str!("../../../../tests/backends/wasm-peer/client.fl"),
            ),
        ],
    );
    let build_peer = flick_in(&peer_root, &["build", "--offline", "--profile", "release"]);
    assert!(
        build_peer.status.success(),
        "{}",
        String::from_utf8_lossy(&build_peer.stderr)
    );
    let peer_comp = Component::from_file(&engine, peer_root.join("dist/component.wasm"))?;
    let mut store = Store::new(
        &engine,
        StoreLimitsBuilder::new().memory_size(4 << 20).build(),
    );
    store.limiter(|limits| limits);
    let mut linker = Linker::<StoreLimits>::new(&engine);
    linker
        .instance("fixture:peer/text@1.0.0")?
        .func_wrap("tag", |_, (s,): (String,)| {
            Ok((format!("Host[{}]{s}", s.encode_utf16().count()),))
        })?;
    let guest = linker.instantiate(&mut store, &peer_comp)?;
    let call_peer = guest.get_typed_func::<(String,), (String,)>(&mut store, "call-peer")?;
    for (input, expected) in [
        ("", "Host[0]!"),
        ("a😀b", "Host[4]a😀b!"),
        ("\u{feff}\0", "Host[2]\u{feff}\0!"),
    ] {
        assert_eq!(call_peer.call(&mut store, (input.to_owned(),))?.0, expected);
    }
    let mirror = guest.get_typed_func::<(NestedPeer,), (NestedPeer,)>(&mut store, "mirror")?;
    let big = "λ🍐".repeat(4096);
    for expected in [Ok(vec![big.clone()]), Err(Some(big))]
        .into_iter()
        .cycle()
        .take(64)
    {
        assert_eq!(mirror.call(&mut store, (expected.clone(),))?.0, expected);
    }
    Ok(())
}

#[test]
fn native_wasm32_component_builds_synchronous_flick_plugin_pairs() {
    if !require_llvm_tools() {
        return;
    }
    let pairs_src = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/plugins/pairs/flick");
    let plugin_sdk = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/plugin-sdk");
    let std_pkg = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    let root = project("llvm_wasm_plugin_pairs", &[]);
    copy_tree(&pairs_src, &root);
    let manifest = format!(
        "schema-version = 1\n\
         [package]\nname = \"pairs\"\nversion = \"0.1.0\"\n\
         [project]\nkind = \"lib\"\n\
         [dependencies]\nstd = {{ path = \"{}\" }}\nplugin-sdk = {{ path = \"{}\" }}\n\
         [build]\nenvironment = \"native/wasm32-component\"\n\
         [target.native]\nworld = \"plugin\"\n\
         {NATIVE_TOOLS}\
         [plugins.pairs]\nfs-read = [\"stated.txt\", \"fixture.txt\"]\nenv = [\"PAIRS_VALUE\"]\nnet = [\"127.0.0.1\"]\n\
         [lint.max-params-by-function]\n\"Pairs.Entry.derive\" = 5\n",
        std_pkg.display(),
        plugin_sdk.display(),
    );
    fs::write(root.join("flick.toml"), manifest).expect("write migrated plugin manifest");
    let build = flick_in(&root, &["build", "--offline", "--profile", "release"]);
    assert!(
        build.status.success(),
        "pairs plugin build failed:\nSTDOUT:\n{}\nSTDERR:\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let engine = Engine::default();
    let plugin_bytes =
        fs::read(root.join("dist/component.wasm")).expect("read LLVM-built pairs plugin");
    let _component = Component::from_binary(&engine, &plugin_bytes)
        .expect("native/wasm32-component emits a validated flick:plugin/plugin component");

    // Exercise the LLVM-compiled plugin live inside the real compiler plugin host:
    // expand a `pairs { x = 1.0 }` block, load a `.pairs` file as a module, and
    // verify `pairs/X004` diagnostics on invalid `.pairs` input.
    let consumer = project(
        "llvm_wasm_plugin_pairs_consumer",
        &[
            (
                "lib/flick.toml",
                "schema-version = 1\n[package]\nname = \"pairs\"\nversion = \"1.0.0\"\n\
                 plugin = \"pairs.wasm\"\nload = [\"pairs\"]\n[project]\nkind = \"lib\"\n",
            ),
            (
                "lib/src/Pairs.fl",
                "module Pairs exposing (version)\nversion : Float\nlet version = 1.0\n",
            ),
            (
                "app/flick.toml",
                &format!(
                    "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n\
                     [dependencies]\nstd = {{ path = \"{}\" }}\npairs = {{ path = \"../lib\" }}\n",
                    std_pkg.display()
                ),
            ),
            ("app/src/App/Words.pairs", "hello = \"hi\"\n"),
            (
                "app/src/App/Main.fl",
                "module App.Main exposing (main, point, greeting)\n\n\
                 import Pairs exposing (plugin pairs)\n\
                 import App.Words\n\n\
                 point : { x : Float; blocks : Float }\n\
                 let point = pairs { x = 1.0 }\n\n\
                 greeting : String\n\
                 let greeting = App.Words.hello\n\n\
                 main : Unit -> Unit\n\
                 let main () = ()\n",
            ),
        ],
    );
    fs::write(consumer.join("lib/pairs.wasm"), &plugin_bytes).expect("install LLVM pairs.wasm");
    let checked = flick_in(consumer.join("app"), &["check", "--offline"]);
    assert!(
        checked.status.success(),
        "consumer check with LLVM-compiled pairs plugin failed:\n{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    fs::write(
        consumer.join("app/src/App/Words.pairs"),
        "hello = \"hi\"\noops\n",
    )
    .expect("write invalid pairs");
    let bad = flick_in(consumer.join("app"), &["check", "--offline"]);
    let bad_err = String::from_utf8_lossy(&bad.stderr);
    assert!(
        !bad.status.success()
            && bad_err.contains("pairs/X004")
            && bad_err.contains("Words.pairs:2"),
        "expected pairs/X004 from LLVM-compiled plugin: {bad_err}"
    );
}
