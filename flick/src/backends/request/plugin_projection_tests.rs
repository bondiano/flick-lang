//! Integration tests verifying plugin-projected `TargetFacts` flow from
//! `Plugin::project_facts` through `Compilation` into `BuildRequest.projections`.

use std::collections::BTreeSet;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use flick_backend::{Backend, BackendId, DeclaredInputs, Limits, validate_request};
use flick_backend_js::Javascript;
use flick_core::diagnostics::Severity;
use flick_core::plugin::{Expander, Native};

use super::*;
use crate::backends::Selected;
use crate::backends::options::ResolvedOptions;

struct DemoProjector {
    payload_override: Option<(String, Vec<u8>)>,
}

impl flick_plugin::Plugin for DemoProjector {
    fn metadata(&self) -> flick_plugin::PluginMetadata {
        flick_plugin::PluginMetadata {
            heads: vec![flick_plugin::HeadSpec {
                head: "mark".into(),
                module: "Demo".into(),
                ..flick_plugin::HeadSpec::default()
            }],
            projections: vec!["demo.facts".into(), "demo.extra".into(), "demo.old".into()],
            ..flick_plugin::PluginMetadata::default()
        }
    }

    fn collect(&self, _: &[flick_plugin::Block], _: &mut dyn flick_plugin::Compiler) -> Vec<u8> {
        Vec::new()
    }

    fn expand(
        &self,
        block: &flick_plugin::Block,
        _: &[u8],
        _: &mut dyn flick_plugin::Compiler,
    ) -> Result<flick_plugin::Arena, Vec<flick_plugin::Diagnostic>> {
        let mut b = flick_plugin::Builder::new(block.whole());
        let root = b.expr(flick_plugin::Expr::Number(1.0));
        Ok(b.finish(root))
    }

    fn project_facts(
        &self,
        facts: &flick_plugin::ModuleFacts,
    ) -> Vec<flick_plugin::ProjectionFact> {
        let payload = match &self.payload_override {
            Some((module, bytes)) if facts.module == *module => bytes.clone(),
            _ => b"shared-target-facts".to_vec(),
        };
        vec![
            flick_plugin::ProjectionFact {
                schema: "demo.facts".into(),
                version: "1.0.0".into(),
                payload,
            },
            // Unrequested schema — must NOT be attached.
            flick_plugin::ProjectionFact {
                schema: "demo.extra".into(),
                version: "1.0.0".into(),
                payload: b"unused".to_vec(),
            },
            // Version mismatch — descriptor asks for `demo.old` at `2.0.0`, not `1.0.0`.
            flick_plugin::ProjectionFact {
                schema: "demo.old".into(),
                version: "1.0.0".into(),
                payload: b"wrong-version".to_vec(),
            },
        ]
    }
}

struct DemoHost {
    files: BTreeMap<PathBuf, String>,
    plugin: Arc<dyn Expander>,
}

impl project::Host for DemoHost {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.files
            .get(path)
            .map(|s| s.as_bytes().to_vec())
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, path.display().to_string()))
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }

    fn plugin(&self, package: &str, _: Option<&Path>) -> Result<Arc<dyn Expander>, String> {
        if package == "demo" {
            Ok(Arc::clone(&self.plugin))
        } else {
            Err(format!("unknown plugin `{package}`"))
        }
    }
}

fn prepare_demo_projections(payload_override: Option<(String, Vec<u8>)>) -> Prepared {
    let host = DemoHost {
        files: BTreeMap::from([
            (
                PathBuf::from("/demo-app/flick.toml"),
                "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n[dependencies]\ndemo = { path = \"../demo-lib\" }\n"
                    .to_owned(),
            ),
            (
                PathBuf::from("/demo-app/src/App/Peer.fl"),
                "module App.Peer exposing (peer)\n\nimport Demo exposing (plugin mark)\n\npeer : Int\nlet peer = mark {}\n"
                    .to_owned(),
            ),
            (
                PathBuf::from("/demo-app/src/App/Main.fl"),
                "module App.Main exposing (main)\n\nimport App.Peer\nimport Demo exposing (plugin mark)\n\nvalue : Int\nlet value = mark {} + App.Peer.peer\n\nmain : Unit -> Unit\nlet main () =\n  let _ = value\n  ()\n"
                    .to_owned(),
            ),
            (
                PathBuf::from("/demo-lib/flick.toml"),
                "schema-version = 1\n[package]\nname = \"demo\"\nversion = \"0.1.0\"\nplugin = \"demo.wasm\"\n[project]\nkind = \"lib\"\n"
                    .to_owned(),
            ),
            (
                PathBuf::from("/demo-lib/src/Demo.fl"),
                "module Demo exposing (ok)\n\nok : Int\nlet ok = 1\n".to_owned(),
            ),
        ]),
        plugin: Arc::new(Native::new(
            "demo",
            DemoProjector { payload_override },
        )),
    };
    let mut sources = SourceMap::default();
    let proj = project::discover(&host, &mut sources, Path::new("/demo-app"), None)
        .expect("discover")
        .expect("project");
    let (diagnostics, compilation) = project::compile(
        &host,
        &mut sources,
        Some(&proj),
        &[PathBuf::from("/demo-app/src/App/Main.fl")],
    );
    assert!(
        !diagnostics.iter().any(|d| d.severity == Severity::Error),
        "{diagnostics:?}"
    );
    let output = BuildPlan {
        purpose: Purpose::Build,
        backend: Selected::Native,
        target: "js".into(),
        target_overridden: false,
        options: ResolvedOptions::js(false, false, false, false, false),
        inspect_module: None,
        out_dir: "unused-projection-output".into(),
        entries: vec![("main".into(), "App.Main".into())],
        typescript: false,
        stages_by_class: false,
        suites: vec![],
        extras: build::Extras::default(),
        release: false,
        cacheable: false,
    };
    let mut descriptor = Javascript.describe();
    descriptor.projections.push(Abi {
        name: "demo.facts".into(),
        version: "1.0.0".into(),
    });
    descriptor.projections.push(Abi {
        name: "demo.old".into(),
        version: "2.0.0".into(),
    });
    Prepared::new(
        &FsHost::new(),
        &mut sources,
        None,
        &compilation,
        &output,
        BackendPin {
            identity: BackendId {
                id: "test/plugin-projections".into(),
                version: "1.0.0".into(),
            },
            sha256: flick_backend::sha256(b"test component"),
        },
        &descriptor,
    )
}

#[test]
fn plugin_projected_target_facts_attach_deduplicate_validate_and_affect_cache_key() {
    let shared = prepare_demo_projections(None);
    let request = &shared.request;

    // Only exact `(schema, version)` matches (`demo.facts@1.0.0`) attach;
    // unrequested (`demo.extra`) and version-mismatched (`demo.old@1.0.0`) do not.
    assert!(
        !request
            .projections
            .iter()
            .any(|p| p.schema.name == "demo.extra" || p.schema.name == "demo.old"),
        "unrequested or version-mismatched plugin projections must not attach: {:?}",
        request.projections
    );

    let demo_projections: Vec<_> = request
        .projections
        .iter()
        .filter(|p| p.schema.name == "demo.facts")
        .collect();
    assert_eq!(demo_projections.len(), 2, "{demo_projections:?}");
    let modules: BTreeSet<&str> = demo_projections.iter().map(|p| p.module.as_str()).collect();
    assert_eq!(modules, BTreeSet::from(["App.Main", "App.Peer"]));

    // Identical payloads across both modules deduplicate to ONE content-addressed
    // `InputKind::TargetFacts` entry.
    let expected_hash = flick_backend::sha256(b"shared-target-facts");
    let expected_id = format!("projection/demo.facts/1.0.0/{expected_hash}");
    for p in &demo_projections {
        assert_eq!(p.schema.version, "1.0.0");
        assert_eq!(p.input, expected_id);
    }
    let matching_inputs: Vec<_> = request
        .inputs
        .iter()
        .filter(|i| i.id == expected_id)
        .collect();
    assert_eq!(matching_inputs.len(), 1, "payload must be deduplicated");
    assert_eq!(matching_inputs[0].kind, InputKind::TargetFacts);
    assert_eq!(matching_inputs[0].sha256, expected_hash);
    assert_eq!(shared.bytes[&expected_id], b"shared-target-facts");

    // Full request validates cleanly via `flick_backend::validate_request`.
    let mut inputs = DeclaredInputs::new(&request.inputs, |id| shared.bytes.get(id).cloned())
        .expect("declared side inputs");
    validate_request(request, &mut inputs, Limits::default())
        .expect("request with plugin TargetFacts validates");

    // Changing one module's projected payload produces a distinct input AND
    // changes the backend cache key.
    let changed = prepare_demo_projections(Some((
        "App.Main".into(),
        b"updated-main-target-facts".to_vec(),
    )));
    assert_ne!(
        flick_backend::cache_key(&shared.request),
        flick_backend::cache_key(&changed.request),
        "cache key must incorporate plugin TargetFacts changes"
    );
    let changed_ids: BTreeSet<&str> = changed
        .request
        .projections
        .iter()
        .filter(|p| p.schema.name == "demo.facts")
        .map(|p| p.input.as_str())
        .collect();
    assert_eq!(
        changed_ids.len(),
        2,
        "distinct payloads get distinct inputs"
    );
}
