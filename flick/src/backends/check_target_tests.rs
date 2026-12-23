//! Unit tests for early `check-target` capability validation and plugin
//! `TargetFacts` projection attachment.

use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};

use flick_backend::{
    Abi, Backend, BackendId, BackendPin, BuildRequest, Capability, Environment, InputKind, Mode,
    Profile, Projection, TargetRequest, TargetSupport,
};
use flick_backend_js::Javascript;
use flick_core::diagnostics::codes;
use flick_core::project::{Host, compile};
use flick_core::source::SourceMap;
use flick_plugin::ProjectionFact;

use super::validate_target_support;
use crate::backends::request;

fn cap(name: &str) -> Capability {
    Capability {
        name: name.into(),
        version: "0.1.0".into(),
    }
}

fn sample_request(required_capabilities: Vec<Capability>) -> BuildRequest {
    BuildRequest {
        target: TargetRequest {
            backend_api: flick_backend::VERSION.into(),
            ir_version: flick_ir::VERSION.into(),
            language_version: "0.1.0".into(),
            runtime_abis: Vec::new(),
            environment: Environment {
                backend: "custom".into(),
                platform: "native".into(),
            },
            tags: vec!["custom".into(), "native".into()],
            host_package: None,
            profile: Profile::Debug,
            mode: Mode::WholeProgram,
            required_capabilities,
            options: Vec::new(),
        },
        backend: BackendPin {
            identity: BackendId {
                id: "acme/custom".into(),
                version: "0.1.0".into(),
            },
            sha256: "0".repeat(64),
        },
        program: Vec::new(),
        module_root: None,
        modules: Vec::new(),
        sources: Vec::new(),
        entries: Vec::new(),
        test_roots: Vec::new(),
        foreign: Vec::new(),
        inline_foreign: Vec::new(),
        projections: Vec::new(),
        package_targets: Vec::new(),
        root_handlers: Vec::new(),
        inputs: Vec::new(),
        toolchains: Vec::new(),
        runtime_dependencies: Vec::new(),
        declared_dependencies: None,
        exports: Vec::new(),
        headers: None,
    }
}

#[test]
fn validate_target_support_rejects_missing_required_capabilities() {
    let req = sample_request(vec![cap("ui.templates"), cap("ui.dom")]);
    let ok = TargetSupport {
        capabilities: vec![cap("ui.templates"), cap("ui.dom")],
    };
    assert!(validate_target_support("acme/custom", &req, None, &ok).is_empty());

    let partial = TargetSupport {
        capabilities: vec![cap("ui.templates")],
    };
    let diags = validate_target_support("acme/custom", &req, None, &partial);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, codes::P012);
    assert!(
        diags[0].message.contains("ui.dom@0.1.0"),
        "{}",
        diags[0].message
    );

    let mut desc = Javascript.describe();
    desc.capabilities = vec![cap("ui.templates")];
    let desc_diags = validate_target_support("acme/custom", &req, Some(&desc), &ok);
    assert_eq!(desc_diags.len(), 1, "{desc_diags:?}");
    assert_eq!(desc_diags[0].code, codes::P012);
    assert!(
        desc_diags[0].message.contains("ui.dom@0.1.0"),
        "{}",
        desc_diags[0].message
    );
}

#[test]
fn attach_plugin_projections_into_attaches_and_deduplicates_matching_facts() {
    struct Mem(BTreeMap<PathBuf, &'static str>);
    impl Host for Mem {
        fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
            self.0
                .get(path)
                .map(|s| s.as_bytes().to_vec())
                .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, path.display().to_string()))
        }
        fn display(&self, path: &Path) -> String {
            path.display().to_string()
        }
    }

    let host = Mem(BTreeMap::from([
        (
            PathBuf::from("src/A.fl"),
            "module A exposing (x)\nx : Int\nlet x = 1\n",
        ),
        (
            PathBuf::from("src/B.fl"),
            "module B exposing (y)\ny : Int\nlet y = 2\n",
        ),
    ]));
    let mut sources = SourceMap::default();
    let (diags, mut compilation) = compile(
        &host,
        &mut sources,
        None,
        &[PathBuf::from("src/A.fl"), PathBuf::from("src/B.fl")],
    );
    assert!(diags.is_empty(), "{diags:?}");
    let payload = b"{\"kind\":\"template\",\"holes\":1}".to_vec();
    for m in &mut compilation.modules {
        m.projections.push(ProjectionFact {
            schema: "flick.ui".into(),
            version: "0.1.0".into(),
            payload: payload.clone(),
        });
        m.projections.push(ProjectionFact {
            schema: "flick.other".into(),
            version: "9.9.9".into(),
            payload: b"ignored".to_vec(),
        });
    }
    let mut desc = Javascript.describe();
    desc.projections = vec![Abi {
        name: "flick.ui".into(),
        version: "0.1.0".into(),
    }];
    let mut projections: Vec<Projection> = Vec::new();
    let mut inputs = Vec::new();
    let mut bytes = BTreeMap::new();
    request::attach_plugin_projections_into(
        &compilation,
        |name| name == "A" || name == "B",
        &desc,
        &mut projections,
        &mut inputs,
        &mut bytes,
    );
    assert_eq!(projections.len(), 2, "{projections:?}");
    assert_eq!(inputs.len(), 1, "identical payload deduplicated by sha256");
    assert_eq!(inputs[0].kind, InputKind::TargetFacts);
    assert_eq!(projections[0].input, projections[1].input);
    assert_eq!(bytes[&inputs[0].id], payload);
}
