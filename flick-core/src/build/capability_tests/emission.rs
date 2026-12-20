use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::{env, fs};

use super::diagnostics;
use crate::build::{Backend, Extras, Settings, builtin_modules_of, emit};
use crate::codegen::{self, EffectBridge, Known, Labels, Options};
use crate::diagnostics::codes;
use crate::ir::tests::check_text;
use crate::ir::{self, ItemKind};
use crate::project::target_preflight::needs_adapter;
use crate::project::{Compilation, Compiled};
use crate::source::SourceMap;
use crate::types;
use flick_backend_js::codegen::collect_adapter_stubs;

#[test]
fn the_effect_adapter_cannot_enable_vm_host_modules() {
    for (module, name) in [
        ("Vm.Host", "live"),
        ("Vm.Sqlite", "memory"),
        ("Vm.Graphics", "defaults"),
        ("Vm.Window", "defaults"),
        ("Vm.Input", "CloseRequested"),
    ] {
        let source = format!(
            "module App.Main exposing (main)\nimport {module} as V\nmain : Unit ->{{}} Unit\nlet main () = ignore V.{name}\n"
        );
        for bridge in [EffectBridge::Absent, EffectBridge::Available] {
            let found = diagnostics(&source, bridge, false);
            assert!(
                found
                    .iter()
                    .any(|d| d.code == codes::P064 && d.message.contains("vm")),
                "{module} must be unavailable on JavaScript: {found:?}"
            );
        }
    }
}

/// The bindings of std and core only the adapter implements, by the first
/// part of their module's name, as `runtime/adapter_only/<Family>.txt` lists
/// them: the list only shrinks. `FLICK_WRITE_ADAPTER_ONLY=1` writes it.
#[test]
fn the_bindings_only_the_adapter_has_only_go_down() {
    // Preflight rejects VM-only modules before checking adapter availability.
    // Keep every binding usable from JS in the ratchet, including modules
    // gated on the presence of the Effect adapter itself.
    let vm_only: HashSet<_> = types::builtins_of(true)
        .iter()
        .filter(|iface| iface.when.as_deref() == Some("vm"))
        .map(|iface| iface.module.as_str())
        .collect();
    let mut computed: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for module in builtin_modules_of(true) {
        if vm_only.contains(module.name.as_str()) {
            assert_eq!(types::implicit_package_of(&module.name), Some("vm-host"));
            continue;
        }
        for item in &module.items {
            if let ItemKind::Foreign(foreign) = &item.kind
                && needs_adapter(foreign, None)
            {
                let family = module.name.split('.').next().unwrap_or(&module.name);
                computed
                    .entry(family.to_owned())
                    .or_default()
                    .insert(format!(
                        "{}.{}",
                        module.name,
                        foreign.source_name.as_deref().unwrap_or(&foreign.name)
                    ));
            }
        }
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../runtime/adapter_only");
    if env::var_os("FLICK_WRITE_ADAPTER_ONLY").is_some() {
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("writable");
        for (family, bindings) in &computed {
            let mut lines = bindings.iter().cloned().collect::<Vec<_>>().join("\n");
            lines.push('\n');
            fs::write(dir.join(format!("{family}.txt")), lines).expect("writable");
        }
    }
    let listed: BTreeSet<String> = fs::read_dir(&dir)
        .map_or_default(|entries| entries.flatten().map(|e| e.path()).collect::<Vec<_>>())
        .iter()
        .flat_map(|path| {
            fs::read_to_string(path)
                .unwrap_or_default()
                .lines()
                .map(str::to_owned)
                .collect::<Vec<_>>()
        })
        .collect();
    let computed: BTreeSet<String> = computed.into_values().flatten().collect();
    let new: Vec<&String> = computed.difference(&listed).collect();
    let moved: Vec<&String> = listed.difference(&computed).collect();
    assert!(
        new.is_empty(),
        "only the adapter implements these bindings of std: implement them in runtime/\n{new:#?}"
    );
    assert!(
        moved.is_empty(),
        "Flick's runtime implements these bindings now: delete their lines from runtime/adapter_only/\n{moved:#?}"
    );
}

#[test]
fn adapter_only_builtin_modules_emit_pure_lazy_stubs_without_adapter() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../runtime/adapter_only");
    let listed_modules: BTreeSet<String> = fs::read_dir(&dir)
        .expect("runtime/adapter_only directory")
        .flatten()
        .flat_map(|entry| {
            fs::read_to_string(entry.path())
                .expect("adapter_only list")
                .lines()
                .filter_map(|line| line.rsplit_once('.').map(|(m, _)| m.to_owned()))
                .collect::<Vec<_>>()
        })
        .collect();
    assert!(!listed_modules.is_empty());

    let builtins = builtin_modules_of(true);
    let builtin_names: Vec<&str> = builtins.iter().map(|m| m.name.as_str()).collect();
    let packages = BTreeMap::new();
    let workers = HashMap::new();
    let direct = HashSet::new();
    let lang = ir::lang_items();
    let known = Known::of(&lang);
    let stubs = collect_adapter_stubs(builtins, &[], true, EffectBridge::Absent);
    let options = Options {
        builtins: &builtin_names,
        paths: None,
        packages: &packages,
        resolved: &[],
        typescript: None,
        release: false,
        workers: &workers,
        direct: &direct,
        labels: Labels::None,
        rt: true,
        effect_bridge: EffectBridge::Absent,
        lang: &known,
        adapter_stubs: Some(&stubs),
        types: None,
        sync_foreigns: None,
    };

    for module_name in &listed_modules {
        let module = builtins
            .iter()
            .find(|m| &m.name == module_name)
            .unwrap_or_else(|| panic!("missing builtin IR for {module_name}"));
        let out = codegen::js(module, &options);
        assert!(
            !out.code
                .lines()
                .any(|line| line.starts_with("import ") && line.contains("@flick-lang/effect-ts")),
            "{module_name} must not import @flick-lang/effect-ts without the adapter:\n{}",
            out.code
        );
        if module_name.as_str() == "Cli.Prompt" {
            assert!(
                out.code
                    .contains("export const node = /*#__PURE__*/ (() =>"),
                "{module_name}.node must be a pure lazy stub:\n{}",
                out.code
            );
            assert!(
                !out.code
                    .contains("export const node = /*#__PURE__*/ node_of("),
                "{module_name}.node must not call node_of at load time:\n{}",
                out.code
            );
        }
    }
}

#[test]
fn stream_family_rule_keeps_rt_streams_native_and_switches_whole_family_on_pubsub() {
    let pure_stream = r"module App.Main exposing (main)

import Stream

main : Unit ->{} Unit
let main () = ignore (Stream.run_collect (Stream.map (+ 1) (Stream.range 1 5)))
";
    let pubsub_stream = r"module App.Main exposing (main)

import PubSub
import Stream

main : Unit ->{Alloc} Unit
let main () =
  let hub : PubSub.PubSub Int = PubSub.unbounded { replay = None }
  ignore (Stream.run_collect (Stream.take 1 (Stream.from_pubsub hub)))
";
    for release in [false, true] {
        let pure_diags = diagnostics(pure_stream, EffectBridge::Absent, release);
        assert!(
            pure_diags.is_empty(),
            "release={release}: pure rt stream must not need the adapter: {pure_diags:?}"
        );
        let found = diagnostics(pubsub_stream, EffectBridge::Absent, release);
        assert!(
            !found.is_empty() && found.iter().all(|d| d.code == codes::P064),
            "release={release}: Stream.from_pubsub must require the adapter: {found:?}"
        );
        assert!(
            diagnostics(pubsub_stream, EffectBridge::Available, release).is_empty(),
            "release={release}: Stream.from_pubsub must pass with the adapter"
        );
    }

    let builtins = builtin_modules_of(true);
    let builtin_names: Vec<&str> = builtins.iter().map(|m| m.name.as_str()).collect();
    let packages = BTreeMap::new();
    let workers = HashMap::new();
    let direct = HashSet::new();
    let lang = ir::lang_items();
    let known = Known::of(&lang);
    let stream_run = builtins
        .iter()
        .find(|m| m.name == "Stream.Run")
        .expect("Stream.Run builtin IR");

    let emit_stream_run = |effect_bridge| {
        codegen::js(
            stream_run,
            &Options {
                builtins: &builtin_names,
                paths: None,
                packages: &packages,
                resolved: &[],
                typescript: None,
                release: false,
                workers: &workers,
                direct: &direct,
                labels: Labels::None,
                rt: true,
                effect_bridge,
                lang: &known,
                adapter_stubs: None,
                types: None,
                sync_foreigns: None,
            },
        )
        .code
    };
    let native_out = emit_stream_run(EffectBridge::Available);
    assert!(
        native_out.contains("@flick-lang/runtime/rt/stream/"),
        "Stream.Run must import native rt Stream when stream family stays on rt:\n{native_out}"
    );
    let adapter_out = emit_stream_run(EffectBridge::AvailableWithStream);
    assert!(
        !adapter_out.contains("@flick-lang/runtime/rt/stream/")
            && !adapter_out.contains("@flick-lang/runtime/rt/effect/Stream"),
        "Stream.Run must switch to adapter Stream under AvailableWithStream:\n{adapter_out}"
    );
    assert!(
        adapter_out.contains("@flick-lang/effect-ts/effect/Stream"),
        "Stream.Run must import adapter Stream under AvailableWithStream:\n{adapter_out}"
    );
}

#[test]
fn server_with_fetch_client_keeps_http_server_on_rt() {
    let source = r#"module App.Main exposing (main)

import Http.ServerRequest
import Http.ServerResponse
import Http.FetchClient
import Http.Server
import Http.Client

handler : Http.ServerRequest.ServerRequest ->{} Http.ServerResponse.ServerResponse
let handler _ = Http.ServerResponse.text "ok" Http.ServerResponse.defaults

main : Unit ->{Async} Unit
let main () =
  try
    provide Http.FetchClient.layer {
      scope {
        let _server = Http.Server.serve { host = "127.0.0.1"; port = 0; gracefulShutdownTimeout = None } handler
        let _client = Http.Client.current ()
        ()
      }
    }
  with
  | _ -> ()
"#;
    let (ir, interface) = check_text("App.Main", source).expect("the source checks");
    let mut sources = SourceMap::default();
    let file = sources.add("App/Main.fl", source);
    let compilation = Compilation {
        modules: vec![Compiled {
            name: ir.name.clone(),
            path: PathBuf::from("/app/src/App/Main.fl"),
            file,
            test: false,
            package: None,
            imports: vec![],
            ir: Arc::new(ir),
            declarations: Arc::new(interface.clone()),
            interface,
            expansion: None,
            #[cfg(not(target_arch = "wasm32"))]
            parse: None,
            #[cfg(not(target_arch = "wasm32"))]
            syntax: None,
        }],
        ..Compilation::default()
    };
    let entries = [("main".into(), "App.Main".into())];
    for bridge in [EffectBridge::Absent, EffectBridge::Available] {
        let settings = Settings {
            package: None,
            entries: &entries,
            typescript: false,
            release: true,
            extras: Extras::default(),
            source_path: &|_| "App/Main.fl".into(),
            source_dir: &|_| None,
            out_dir: Path::new("/app/dist"),
            root: None,
            backend: Backend::Rt,
            effect_bridge: bridge,
            ui: None,
            runners: &[],
            environment: None,
        };
        let (outputs, diags) = emit(&compilation, &sources, &settings);
        assert!(diags.is_empty(), "bridge={bridge:?}: {diags:?}");
        let server_file = outputs
            .iter()
            .find(|a| a.path.ends_with("Http/Server.js"))
            .expect("emitted _flick/Http/Server.js");
        assert!(
            server_file
                .contents
                .contains("@flick-lang/runtime/rt/effect/http/HttpServer"),
            "bridge={bridge:?}: Http.Server.serve must bind to rt HttpServer:\n{}",
            server_file.contents
        );
        assert!(
            !server_file.contents.lines().any(|line| {
                line.contains("flickServe") && line.contains("@flick-lang/effect-ts")
            }),
            "bridge={bridge:?}: Http.Server.serve must not import flickServe from the adapter:\n{}",
            server_file.contents
        );
        if bridge == EffectBridge::Absent {
            let adapter_imports: Vec<String> = outputs
                .iter()
                .flat_map(|a| {
                    a.contents
                        .lines()
                        .filter(|line| {
                            line.starts_with("import ") && line.contains("@flick-lang/effect-ts")
                        })
                        .map(move |line| format!("{}: {line}", a.path))
                })
                .collect();
            assert!(
                adapter_imports.is_empty(),
                "bridge={bridge:?}: build must not import @flick-lang/effect-ts:\n{}",
                adapter_imports.join("\n")
            );
        }
    }
}
