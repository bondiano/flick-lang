use std::path::{Path, PathBuf};
use std::process::Command;
use wasmtime::component::{Component, Linker};
use wasmtime::{Engine, Store};

use super::common::{flick_in, project};

#[test]
fn a_flick_export_runs_as_a_typed_component_on_runtime_inputs() {
    let root = project(
        "wasm_component_export",
        &[
            (
                "flick.toml",
                "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\nenvironment = \"wasm/component\"\n[target.wasm]\nwit = \"counter.wit\"\n",
            ),
            (
                "counter.wit",
                "package example:counter; world counter { export increment: func(value: s32) -> s32; }",
            ),
            (
                "src/Counter.fl",
                "module Counter exposing (increment)\n\n@export \"increment\"\nincrement : Int -> Int\nlet increment value = value + 1\n",
            ),
        ],
    );
    let check = flick_in(&root, &["check", "--offline"]);
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );
    let build = flick_in(&root, &["build", "--offline"]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let engine = Engine::default();
    let component = Component::from_file(&engine, root.join("dist/component.wasm"))
        .expect("the selected backend emitted a component");
    let mut store = Store::new(&engine, ());
    let instance = Linker::new(&engine)
        .instantiate(&mut store, &component)
        .expect("instantiate the standalone counter");
    let increment = instance
        .get_typed_func::<(i32,), (i32,)>(&mut store, "increment")
        .expect("the component exports the declared WIT type");
    for (input, expected) in [(0, 1), (-15, -14), (i32::MAX, i32::MIN)] {
        assert_eq!(
            increment.call(&mut store, (input,)).expect("call"),
            (expected,)
        );
    }
}

/// A `mut` block, or a call of `Local.Array`, needs local storage; the
/// built-in `Local.Array` alone does not, so other builds still succeed.
#[test]
fn wasm_refuses_local_storage_before_writing_an_artifact() {
    let cases = [
        (
            "wasm_local_storage_capability",
            include_str!("../../../tests/run/codegen/local_state_counter.fl"),
        ),
        (
            "wasm_local_array_capability",
            include_str!("../../../tests/run/codegen/local_array.fl"),
        ),
    ];
    for (name, source) in cases {
        let root = project(
            name,
            &[
                (
                    "flick.toml",
                    concat!(
                        "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n[build]\nenvironment = \"wasm/node\"\n",
                        crate::official_packages!()
                    ),
                ),
                ("src/App/Main.fl", source),
            ],
        );
        let build = flick_in(&root, &["--offline", "build"]);
        let stderr = String::from_utf8_lossy(&build.stderr);
        assert!(!build.status.success(), "{stderr}");
        assert!(stderr.contains("FLICK-P013"), "{stderr}");
        assert!(stderr.contains("storage.local"), "{stderr}");
        assert!(!root.join("dist/program.wasm").exists());
    }
}

type Nested = Result<Vec<String>, Option<String>>;

#[test]
#[ignore = "needs Node to run the browser loader and the Node launcher"]
fn core_environments_deliver_a_working_loader_and_wasi_delivers_a_command() {
    let main = "main : Unit -> Unit\nlet main () = ()\n";
    for platform in ["node", "browser", "wasi"] {
        let config = format!(
            "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"Echo\"\n[build]\nenvironment = \"wasm/{platform}\"\n"
        );
        let source = if platform == "wasi" {
            format!("module Echo exposing (main)\n\n{main}")
        } else {
            format!(
                "module Echo exposing (main, increment)\n\n{main}\n@export \"increment\"\nincrement : Int -> Int\nlet increment n = n + 1\n"
            )
        };
        let root = project(
            &format!("wasm-target-{platform}"),
            &[("flick.toml", &config), ("src/Echo.fl", &source)],
        );
        let build = flick_in(&root, &["--offline", "build"]);
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        if platform == "wasi" {
            let engine = Engine::default();
            let component =
                Component::from_file(&engine, root.join("dist/main.wasm")).expect("WASI component");
            let mut store = Store::new(&engine, ());
            let guest = Linker::new(&engine)
                .instantiate(&mut store, &component)
                .expect("instantiate WASI command");
            let interface = guest
                .get_export_index(&mut store, None, "wasi:cli/run@0.2.0")
                .expect("WASI interface");
            let run = guest
                .get_export_index(&mut store, Some(&interface), "run")
                .expect("WASI run");
            assert_eq!(
                guest
                    .get_typed_func::<(), (Result<(), ()>,)>(&mut store, run)
                    .expect("typed run")
                    .call(&mut store, ())
                    .expect("WASI command"),
                (Ok(()),)
            );
        } else {
            let output = Command::new("node").current_dir(root.join("dist")).args([
                "--input-type=module", "-e",
                "import {readFile} from 'node:fs/promises'; import {instantiate} from './program.mjs'; const api=await instantiate(await readFile('./program.wasm')); console.log(api['Echo.increment'](-9));",
            ]).output().expect("JavaScript host");
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert_eq!(output.stdout, b"-8\n");
            if platform == "node" {
                let run = flick_in(&root, &["--offline", "run"]);
                assert!(
                    run.status.success(),
                    "{}",
                    String::from_utf8_lossy(&run.stderr)
                );
            }
        }
    }
}

#[test]
fn wit_import_temporaries_are_reclaimed_inside_a_long_running_export() {
    use wasmtime::{StoreLimits, StoreLimitsBuilder};

    let root = project(
        "wasm_import_scratch",
        &[
            (
                "flick.toml",
                include_str!("../../../tools/wasm-perceus/wit/flick.toml"),
            ),
            (
                "world.wit",
                include_str!("../../../tools/wasm-perceus/wit/world.wit"),
            ),
            (
                "src/Boundary.fl",
                include_str!("../../../tools/wasm-perceus/wit/src/Boundary.fl"),
            ),
        ],
    );
    let build = flick_in(&root, &["build", "--offline", "--profile", "release"]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let engine = Engine::default();
    let component =
        Component::from_file(&engine, root.join("dist/component.wasm")).expect("component");
    let mut store = Store::new(
        &engine,
        StoreLimitsBuilder::new().memory_size(1 << 20).build(),
    );
    store.limiter(|limits| limits);
    let mut linker = Linker::<StoreLimits>::new(&engine);
    let text = "λ🍐".repeat(1024);
    linker
        .instance("bench:memory/input")
        .expect("interface")
        .func_wrap("text", move |_, (_index,): (i32,)| Ok((text.clone(),)))
        .expect("register host string");
    let guest = linker
        .instantiate(&mut store, &component)
        .expect("instantiate");
    let measure = guest
        .get_typed_func::<(i32,), (i32,)>(&mut store, "measure")
        .expect("typed function");
    // More than 3 MiB crosses this one call. The same small arena and heap
    // must supply every iteration while earlier returned strings are released.
    assert_eq!(
        measure
            .call(&mut store, (512,))
            .expect("bounded working set"),
        (512 * 3072,)
    );
}

#[test]
fn a_string_projected_from_an_imported_inline_tuple_escapes_its_parent() {
    use wasmtime::{StoreLimits, StoreLimitsBuilder};

    let root = project(
        "wasm_import_projected_string",
        &[
            (
                "flick.toml",
                include_str!("../../../tools/wasm-perceus/wit/flick.toml"),
            ),
            (
                "world.wit",
                r"package fixture:escape;
interface source {
    pair: func(index: s32) -> tuple<string, tuple<string, string>>;
}
world boundary {
    import source;
    export selected-text: func(index: s32) -> string;
}
",
            ),
            (
                "src/Boundary.fl",
                r#"module Boundary exposing (selected_text)

pair : Int -> (String, (String, String))
foreign pure pair from "wit:fixture:escape/source" "pair"

@export "selected-text"
selected_text : Int -> String
let selected_text i =
  let (_, (_, selected)) = pair i
  selected
"#,
            ),
        ],
    );
    let build = flick_in(&root, &["build", "--offline", "--profile", "release"]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let engine = Engine::default();
    let component = Component::from_file(&engine, root.join("dist/component.wasm"))
        .expect("compiled component");
    let mut store = Store::new(
        &engine,
        StoreLimitsBuilder::new().memory_size(1 << 20).build(),
    );
    store.limiter(|limits| limits);
    let mut linker = Linker::<StoreLimits>::new(&engine);
    let suffix = "λ🍐".repeat(256);
    let payload = suffix.clone();
    linker
        .instance("fixture:escape/source")
        .expect("source interface")
        .func_wrap("pair", move |_, (i,): (i32,)| {
            Ok(((payload.clone(), (payload.clone(), format!("{i}:{payload}"))),))
        })
        .expect("register imported nested tuple");
    let guest = linker
        .instantiate(&mut store, &component)
        .expect("instantiate projected string fixture");
    let selected_text = guest
        .get_typed_func::<(i32,), (String,)>(&mut store, "selected-text")
        .expect("selected string export");
    for i in 0..256 {
        assert_eq!(
            selected_text
                .call(&mut store, (i,))
                .expect("projected string result")
                .0,
            format!("{i}:{suffix}")
        );
    }
}

fn compiled_peer_client() -> PathBuf {
    let root = project(
        "wasm_component_peer",
        &[
            (
                "flick.toml",
                "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\nenvironment = \"wasm/component\"\n[target.wasm]\nwit = \"peer.wit\"\nworld = \"flick-client\"\n",
            ),
            (
                "peer.wit",
                include_str!("../../../tests/backends/wasm-peer/wit/peer.wit"),
            ),
            (
                "src/Client.fl",
                include_str!("../../../tests/backends/wasm-peer/client.fl"),
            ),
        ],
    );
    let build = flick_in(&root, &["--offline", "build"]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    root.join("dist/component.wasm")
}

#[test]
#[ignore = "requires the Rust peer built by just backend-fixtures"]
fn a_flick_guest_calls_a_rust_guest_and_reclaims_nested_wit_values() {
    use wasmtime::{StoreLimits, StoreLimitsBuilder};

    let engine = Engine::default();
    let peer = Component::from_file(
        &engine,
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../target/wasm32-wasip2/release/examples/peer.wasm"),
    )
    .expect("compiled Rust peer");
    let mut store = Store::new(
        &engine,
        StoreLimitsBuilder::new().memory_size(4 << 20).build(),
    );
    store.limiter(|limits| limits);
    let mut linker = Linker::<StoreLimits>::new(&engine);
    linker
        .define_unknown_imports_as_traps(&peer)
        .expect("unused Rust runtime imports");
    let rust = linker
        .instantiate(&mut store, &peer)
        .expect("instantiate Rust peer");
    let namespace = rust
        .get_export_index(&mut store, None, "fixture:peer/text@1.0.0")
        .expect("Rust interface");
    let tag = rust
        .get_export_index(&mut store, Some(&namespace), "tag")
        .expect("Rust tag");
    let tag = rust
        .get_typed_func::<(String,), (String,)>(&mut store, tag)
        .expect("Rust string signature");
    let mut linker = Linker::new(&engine);
    linker
        .instance("fixture:peer/text@1.0.0")
        .expect("WIT import")
        .func_wrap("tag", move |context, args: (String,)| {
            tag.call(context, args)
        })
        .expect("route to Rust component");
    let component = Component::from_file(&engine, compiled_peer_client()).expect("Flick component");
    let guest = linker
        .instantiate(&mut store, &component)
        .expect("instantiate Flick guest");
    let call = guest
        .get_typed_func::<(String,), (String,)>(&mut store, "call-peer")
        .expect("import through guest");
    for (input, expected) in [
        ("", "Rust[0]!"),
        ("a😀b", "Rust[6]a😀b!"),
        ("\u{feff}\0", "Rust[4]\u{feff}\0!"),
    ] {
        assert_eq!(
            call.call(&mut store, (input.to_owned(),))
                .expect("both guest boundaries")
                .0,
            expected
        );
    }
    let mirror = guest
        .get_typed_func::<(Nested,), (Nested,)>(&mut store, "mirror")
        .expect("nested result");
    for expected in [
        Ok(vec![]),
        Err(None),
        Ok(vec![String::new(), "λ".into()]),
        Err(Some(String::new())),
    ] {
        assert_eq!(
            mirror
                .call(&mut store, (expected.clone(),))
                .expect("nested value")
                .0,
            expected
        );
    }
    let text = "λ🍐".repeat(8192);
    for expected in [Ok(vec![text.clone()]), Err(Some(text))]
        .into_iter()
        .cycle()
        .take(128)
    {
        assert_eq!(
            mirror
                .call(&mut store, (expected.clone(),))
                .expect("post-return reclaims success and error storage")
                .0,
            expected
        );
    }
}

#[test]
fn the_host_uses_describe_check_target_and_generate_of_a_flick_backend() {
    use flick_ir::{ItemKind, Program};
    use std::fs;

    let author = project(
        "wasm_backend_author",
        &[
            (
                "flick.toml",
                include_str!("../../../tests/backends/flick/flick.toml"),
            ),
            (
                "src/Example.fl",
                include_str!("../../../tests/backends/flick/src/Example.fl"),
            ),
            (
                "src/Backend/Bindings.fl",
                include_str!("../../../tests/backends/flick/src/Backend/Bindings.fl"),
            ),
        ],
    );
    let result = flick_in(&author, &["--offline", "build"]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let bytes = fs::read(author.join("dist/component.wasm")).expect("Flick-authored backend");
    let digest = flick_backend::sha256(&bytes);
    let config = format!(
        "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\nenvironment = \"flick-echo/archive\"\n[build.backend]\nid = \"test/flick-echo\"\nversion = \"0.1.0\"\ncomponent = \"backend.wasm\"\nsha256 = \"{digest}\"\n"
    );
    let consumer = project(
        "wasm_backend_consumer",
        &[
            ("flick.toml", &config),
            (
                "src/Envelope.fl",
                "module Envelope exposing (answer)\n\nanswer : Int\nlet answer = 42\n",
            ),
        ],
    );
    fs::write(consumer.join("backend.wasm"), bytes).expect("install pinned fixture");
    for verb in ["check", "build"] {
        let out = flick_in(&consumer, &["--offline", verb]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let generated = fs::read(consumer.join("dist/program.cbor")).expect("guest-generated artifact");
    let ir = Program::from_cbor(&generated).expect("original request IR returned intact");
    assert!(
        ir.modules
            .iter()
            .find(|module| module.name == "Envelope")
            .expect("input module")
            .items
            .iter()
            .any(|item| matches!(&item.kind,ItemKind::Value{name,..} if name=="answer"))
    );
}
