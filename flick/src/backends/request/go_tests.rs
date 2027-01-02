//! Unit tests for Go backend `BuildRequest` preparation: direct Go package
//! foreign bindings, `[target.go.dependencies]`, and project `go.sum` inputs.

use std::path::{Path, PathBuf};
use std::{env, fs, process};

use flick_backend::{
    Abi, BackendId, BackendPin, DeclaredInputs, Descriptor, Environment, InputKind, Limits, Mode,
    NamedRange, Profile, ValueAbi, VersionRange, sha256, validate_request,
};
use flick_core::build::Extras;
use flick_core::diagnostics::codes;
use flick_core::project;
use flick_core::source::SourceMap;

use super::Prepared;
use crate::backends::Selected;
use crate::backends::options::ResolvedOptions;
use crate::commands::build::{BuildPlan, Purpose};
use crate::sources::FsHost;

fn temp_dir(name: &str) -> PathBuf {
    let dir = env::temp_dir().join(format!("flick-go-req-{name}-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create dir");
    dir
}

fn go_descriptor() -> Descriptor {
    let range = |minimum: &str, maximum: &str| VersionRange {
        minimum: minimum.into(),
        maximum_exclusive: maximum.into(),
    };
    Descriptor {
        identity: BackendId {
            id: "flick/go".into(),
            version: "0.5.0".into(),
        },
        backend_api: range("0.1.0", "0.2.0"),
        ir: range("0.38.0", "0.39.0"),
        language: range("0.5.0", "0.6.0"),
        runtime_abis: vec![NamedRange {
            name: "flickrt".into(),
            versions: range("0.5.0", "0.6.0"),
        }],
        environments: vec![Environment {
            backend: "go".into(),
            platform: "native".into(),
        }],
        tags: vec!["go".into()],
        axes: vec![],
        profiles: vec![Profile::Debug, Profile::Release],
        modes: vec![Mode::WholeProgram],
        capabilities: vec![],
        options: vec![],
        launch_runtimes: vec![],
        host_tools: vec!["go".into()],
        projections: vec![Abi {
            name: "flick.go".into(),
            version: "0.1.0".into(),
        }],
        stages_by_class_option: None,
        foreign_extension: Some("go".into()),
        foreign_suffixes: vec![".go".into()],
        handled_services: vec![],
        foreign_adapters: vec![],
        type_form_attributes: vec![],
        value_abi: Some(ValueAbi {
            abi: Abi {
                name: "flick.go-ffi".into(),
                version: "0.1.0".into(),
            },
            opaque_type: "flickrt.Value".into(),
            catch_error_type: "error".into(),
            catch_lang_item: Some("string".into()),
            entries: vec![],
            unsupported: vec![],
            fallback_reason: "outside table".into(),
            admits_copied_data: false,
        }),
    }
}

fn go_plan(out_dir: PathBuf) -> BuildPlan {
    BuildPlan {
        purpose: Purpose::Build,
        backend: Selected::Native,
        target: "go".into(),
        target_overridden: false,
        options: ResolvedOptions::default(),
        inspect_module: None,
        out_dir,
        entries: vec![("main".into(), "App.Main".into())],
        typescript: false,
        stages_by_class: false,
        suites: vec![],
        extras: Extras::default(),
        release: false,
        cacheable: false,
    }
}

fn write_go_request_fixture(root: &Path) -> &'static str {
    fs::create_dir_all(root.join("src/App")).expect("src dir");
    let toml_text = "schema-version = 1\n\
         [tools]\n\
         \"flick/go\" = [\"go\"]\n\
         [project]\n\
         kind = \"app\"\n\
         entry = \"App.Main\"\n\
         [build]\n\
         target = \"go\"\n\
         [target.go.dependencies]\n\
         \"example.com/acme/math\" = \"v1.2.3\"\n";
    fs::write(root.join("flick.toml"), toml_text).expect("toml");
    fs::write(
        root.join("go.sum"),
        "example.com/acme/math v1.2.3 h1:abc=\n",
    )
    .expect("go.sum");
    fs::write(
        root.join("src/App/Main.fl"),
        "module App.Main exposing (main)\n\
         hypot : Float -> Float -> Float\n\
         foreign pure hypot from \"math\" \"Hypot\"\n\
         scale : Float -> Float\n\
         foreign pure scale from \"example.com/acme/math\" \"Scale\"\n\
         main : Unit -> Unit\n\
         let main () =\n\
         \x20\x20let _ = scale (hypot 3.0 4.0)\n\
         \x20\x20()\n",
    )
    .expect("main");
    toml_text
}

fn prepare_go_fixture(root: &Path) -> Prepared {
    let toml_text = write_go_request_fixture(root);
    prepare_go_project(root, toml_text)
}

fn prepare_go_project(root: &Path, toml_text: &str) -> Prepared {
    let host = FsHost::new();
    let mut sources = SourceMap::default();
    let config_file = sources.add(root.join("flick.toml").display().to_string(), toml_text);
    let config = project::config::parse(toml_text, config_file).expect("config parses");
    let project = project::Project {
        root: root.to_owned(),
        config,
        config_file,
        workspace: None,
    };
    let (diags, compilation) = project::compile(
        &host,
        &mut sources,
        Some(&project),
        &[root.join("src/App/Main.fl")],
    );
    assert!(diags.is_empty(), "{diags:?}");

    let desc = go_descriptor();
    let pin = BackendPin {
        identity: BackendId {
            id: desc.identity.id.clone(),
            version: desc.identity.version.clone(),
        },
        sha256: sha256(b"go-component"),
    };
    Prepared::new(
        &host,
        &mut sources,
        Some(&project),
        &compilation,
        &go_plan(root.join("dist")),
        pin,
        &desc,
    )
}

#[test]
fn prepared_go_attaches_direct_package_bindings_dependencies_and_go_sum() {
    let root = temp_dir("deps_and_sum");
    let prepared = prepare_go_fixture(&root);
    assert!(
        prepared.diagnostics.is_empty(),
        "{:?}",
        prepared.diagnostics
    );
    let mut inputs = DeclaredInputs::new(&prepared.request.inputs, |id| {
        prepared.bytes.get(id).cloned()
    })
    .expect("declared inputs");
    validate_request(&prepared.request, &mut inputs, Limits::default())
        .expect("valid BuildRequest");

    let math_binding = prepared
        .request
        .foreign
        .iter()
        .find(|b| b.module == "App.Main" && b.specifier == "math")
        .expect("math direct package binding");
    assert!(math_binding.inputs.is_empty(), "{math_binding:?}");
    assert_eq!(math_binding.abi.name, "flick.go-ffi");
    assert_eq!(math_binding.abi.version, "0.1.0");

    let third_party = prepared
        .request
        .foreign
        .iter()
        .find(|b| b.module == "App.Main" && b.specifier == "example.com/acme/math")
        .expect("third-party direct package binding");
    assert!(third_party.inputs.is_empty(), "{third_party:?}");
    assert_eq!(third_party.abi.name, "flick.go-ffi");

    let deps_input = prepared
        .request
        .inputs
        .iter()
        .find(|i| i.id == "go/dependencies")
        .expect("go/dependencies input");
    assert_eq!(deps_input.kind, InputKind::TargetFacts);
    assert_eq!(
        prepared.bytes["go/dependencies"],
        b"example.com/acme/math v1.2.3\n"
    );

    let sum_input = prepared
        .request
        .inputs
        .iter()
        .find(|i| i.id == "go/go.sum")
        .expect("go/go.sum input");
    assert_eq!(sum_input.kind, InputKind::Lockfile);
    assert_eq!(
        prepared.bytes["go/go.sum"],
        b"example.com/acme/math v1.2.3 h1:abc=\n"
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn optional_native_templates_retry_the_valid_request_at_the_protocol_limit() {
    use flick_backend::Failure;
    use flick_backend_support::specialize::templates::INPUT_PREFIX;
    let root = temp_dir("templates_at_protocol_limit");
    let mut prepared = prepare_go_fixture(&root);
    // the backend that takes them
    prepared.request.backend.identity.id = "flick/native".into();
    let id = format!("{INPUT_PREFIX}{}/Geo", "4".repeat(64));
    let limit = prepared.request.program.len()
        + prepared.bytes.values().map(Vec::len).sum::<usize>()
        + 1024 * 1024;
    prepared.input(id.clone(), InputKind::Resource, vec![0; limit + 1]);
    let mut attempts = 0;
    prepared
        .with_optional_templates(|p| {
            attempts += 1;
            let mut inputs = DeclaredInputs::new(&p.request.inputs, |id| p.bytes.get(id).cloned())
                .expect("verified inputs");
            validate_request(
                &p.request,
                &mut inputs,
                Limits {
                    request_bytes: limit,
                    ..Limits::default()
                },
            )
            .map_err(Failure::Protocol)
        })
        .expect("cold request fits the component limits");
    assert_eq!(attempts, 2);
    assert!(!prepared.bytes.contains_key(&id));
    let _ = fs::remove_dir_all(&root);
}

/// Prepares `main` as the one module of a Go app, for a backend that
/// advertises no storage capability.
fn prepare_go_main(name: &str, main: &str) -> Prepared {
    let root = temp_dir(name);
    fs::create_dir_all(root.join("src/App")).expect("src dir");
    let toml_text = "schema-version = 1\n\
         [tools]\n\
         \"flick/go\" = [\"go\"]\n\
         [project]\n\
         kind = \"app\"\n\
         entry = \"App.Main\"\n\
         [build]\n\
         target = \"go\"\n\
         [dependencies]\n\
         std = \"0.5.0\"\n";
    fs::write(root.join("flick.toml"), toml_text).expect("toml");
    fs::write(root.join("src/App/Main.fl"), main).expect("main");
    prepare_go_project(&root, toml_text)
}

fn storage_local_sites(prepared: &Prepared) -> usize {
    let required = (prepared.request.target.required_capabilities.iter())
        .filter(|cap| cap.name == "storage.local")
        .count();
    let refused = (prepared.diagnostics.iter())
        .filter(|d| d.code == codes::P013 && d.message.contains("`storage.local`"))
        .count();
    assert_eq!(required, refused, "{:?}", prepared.diagnostics);
    required
}

#[test]
fn a_builtin_function_the_program_never_calls_demands_no_storage() {
    // `OrderedMap` imports `Codec`, whose `transform_sync` needs `storage.local`
    let ordered = prepare_go_main(
        "ordered_map",
        "module App.Main exposing (main)\n\
         import OrderedMap\n\
         main : Unit -> Unit\n\
         let main () =\n\
         \x20\x20let _ = OrderedMap.size (OrderedMap.insert 1 \"one\" OrderedMap.empty)\n\
         \x20\x20()\n",
    );
    assert!(ordered.diagnostics.is_empty(), "{:?}", ordered.diagnostics);
    assert_eq!(storage_local_sites(&ordered), 0);
    // a decoder that may fail, needing no service, runs `Codec.transform_sync`
    let transform = prepare_go_main(
        "transform_sync",
        "module App.Main exposing (main)\n\
         import Codec\n\
         checked : Int ->{; SchemaError} Int\n\
         let checked n =\n\
         \x20\x20if n < 0 then Fail.fail (SchemaError [{ path = \"\"; message = \"negative\" }]) else n\n\
         positive : Unit -> PureCodec Json Int\n\
         let positive () = Codec.transform checked identity Int.json\n\
         main : Unit -> Unit\n\
         let main () =\n\
         \x20\x20let _ = positive ()\n\
         \x20\x20()\n",
    );
    assert_eq!(storage_local_sites(&transform), 1);
}
