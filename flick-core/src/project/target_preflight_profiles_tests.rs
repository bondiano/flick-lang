//! Unit tests for target-support profile preflight (`vm/native` rejecting
//! unhandled `Database`, custom backend `handled_services` participating in
//! `GatedTable`, and `TargetOverride.environment` switching profiles).

use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};

use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::implicit_packages::IMPLICIT_PACKAGES;
use crate::project::config::BackendEnvironment;
use crate::project::{BackendTags, Host, Project, TargetOverride, check, check_for, discover};
use crate::source::SourceMap;

struct MemHost {
    files: BTreeMap<PathBuf, Vec<u8>>,
    backends: Vec<BackendTags>,
}

impl MemHost {
    fn new(files: &[(&str, &str)], backends: Vec<BackendTags>) -> Self {
        let files = files
            .iter()
            .map(|(p, t)| (PathBuf::from(p), t.as_bytes().to_vec()))
            .collect();
        Self { files, backends }
    }
}

impl Host for MemHost {
    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(IMPLICIT_PACKAGES)
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.files
            .get(path)
            .cloned()
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, path.display().to_string()))
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }

    fn backend_tags(&self, _project: &Project) -> Vec<BackendTags> {
        self.backends.clone()
    }
}

fn check_project(
    files: &[(&str, &str)],
    roots: &[&str],
    backends: Vec<BackendTags>,
) -> (Vec<Diagnostic>, SourceMap) {
    let host = MemHost::new(files, backends);
    let mut sources = SourceMap::default();
    let project = discover(&host, &mut sources, Path::new("/app"), None)
        .expect("manifest parses")
        .expect("project");
    let root_paths: Vec<PathBuf> = roots.iter().map(PathBuf::from).collect();
    let diags = check(&host, &mut sources, Some(&project), &root_paths);
    (diags, sources)
}

#[test]
fn vm_native_rejects_non_native_backend_services_at_use_site() {
    let custom_backend = BackendTags {
        id: "acme/cloud".into(),
        short: "cloud".into(),
        tags: vec!["cloud".into()],
        axes: vec![],
        environments: vec![("cloud".into(), "server".into())],
        handled_services: vec![("cloud".into(), "server".into(), vec!["Queue".into()])],
        foreign_adapters: Vec::new(),
        type_form_attributes: Vec::new(),
        value_abi: None,
    };
    let manifest = r#"schema-version = 1
[project]
kind = "lib"
[build]
environment = "vm/native"
"#;
    let lib = r#"module App.Lib exposing (run)
service Queue =
  send : String ->{} Unit

run : Unit ->{Queue} Unit
let run () = Queue.send "ping"
"#;
    let (diagnostics, sources) = check_project(
        &[("/app/flick.toml", manifest), ("/app/src/App/Lib.fl", lib)],
        &["/app/src/App/Lib.fl"],
        vec![custom_backend],
    );
    let e020: Vec<_> = diagnostics
        .iter()
        .filter(|d| d.code == codes::E020)
        .collect();
    assert_eq!(e020.len(), 1, "{diagnostics:?}");
    let span = e020[0].span.expect("use-site span");
    assert_eq!(&sources.get(span.file).text[span.range()], "Queue.send");
}

#[test]
fn custom_backend_handled_services_participate_in_gated_service_preflight() {
    let custom_backend = BackendTags {
        id: "acme/cloud".into(),
        short: "cloud".into(),
        tags: vec!["cloud".into()],
        axes: vec![],
        environments: vec![
            ("cloud".into(), "server".into()),
            ("cloud".into(), "edge".into()),
        ],
        handled_services: vec![("cloud".into(), "server".into(), vec!["Queue".into()])],
        foreign_adapters: Vec::new(),
        type_form_attributes: Vec::new(),
        value_abi: None,
    };
    let lib = r"module App.Lib exposing (push, handled)
service Queue =
  send : String ->{} Unit

push : String ->{Queue} Unit
let push msg = Queue.send msg

handled : String ->{} Unit
let handled msg =
  provide Queue ({ send = fun _ -> () }) {
    Queue.send msg
  }
";
    let edge_toml =
        "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\nenvironment = \"cloud/edge\"\n";
    let (edge_diags, edge_sources) = check_project(
        &[("/app/flick.toml", edge_toml), ("/app/src/App/Lib.fl", lib)],
        &["/app/src/App/Lib.fl"],
        vec![custom_backend.clone()],
    );
    let e020: Vec<_> = edge_diags
        .iter()
        .filter(|d| d.code == codes::E020)
        .collect();
    assert_eq!(e020.len(), 1, "{edge_diags:?}");
    let span = e020[0].span.expect("Queue span");
    assert_eq!(
        &edge_sources.get(span.file).text[span.range()],
        "Queue.send"
    );

    let server_toml =
        "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\nenvironment = \"cloud/server\"\n";
    let (server_diags, _) = check_project(
        &[
            ("/app/flick.toml", server_toml),
            ("/app/src/App/Lib.fl", lib),
        ],
        &["/app/src/App/Lib.fl"],
        vec![custom_backend],
    );
    assert!(
        !server_diags.iter().any(|d| d.severity == Severity::Error),
        "cloud/server handles Queue: {server_diags:?}"
    );
}

#[test]
fn target_override_environment_switches_preflight_profile() {
    let manifest = "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n[build]\nenvironment = \"js/node\"\n";
    let js_mod =
        "@when \"js\"\nmodule Platform exposing (name)\nname : String\nlet name = \"web\"\n";
    let app = "module App.Main exposing (main)\nimport Platform\nmain : Unit -> Unit\nlet main () =\n  let _ = Platform.name\n  ()\n";
    let host = MemHost::new(
        &[
            ("/app/flick.toml", manifest),
            ("/app/src/Platform.fl", js_mod),
            ("/app/src/App/Main.fl", app),
        ],
        vec![],
    );
    let mut sources = SourceMap::default();
    let project = discover(&host, &mut sources, Path::new("/app"), None)
        .expect("manifest")
        .expect("project");

    // Default manifest environment (js/node) passes.
    let (ok, _) = check_for(
        &host,
        &mut sources,
        Some(&project),
        &[PathBuf::from("/app/src/App/Main.fl")],
        None,
        None,
        None,
    );
    assert!(!ok.iter().any(|d| d.severity == Severity::Error), "{ok:?}");

    // Overriding environment to vm/native rejects reachable `@when "js"` module at use site.
    let override_vm = TargetOverride {
        target: Some("vm".into()),
        target_overridden: true,
        environment: Some(BackendEnvironment {
            backend: "vm".into(),
            platform: "native".into(),
        }),
        backend: None,
        options: BTreeMap::new(),
        rt: Some(false),
        ui: None,
        effect_adapter: None,
        for_tests: false,
        test_paths: Vec::new(),
        skip_backend_check_target: true,
        disable_native_overrides: false,
        repl_private_access: BTreeMap::new(),
        external_interfaces: BTreeMap::new(),
        external_privates: BTreeMap::new(),
    };
    let (diags, _) = check_for(
        &host,
        &mut sources,
        Some(&project),
        &[PathBuf::from("/app/src/App/Main.fl")],
        None,
        Some(&override_vm),
        None,
    );
    let p064: Vec<_> = diags.iter().filter(|d| d.code == codes::P064).collect();
    assert_eq!(p064.len(), 1, "{diags:?}");
    let span = p064[0].span.expect("use-site span");
    assert_eq!(&sources.get(span.file).text[span.range()], "Platform.name");
}
