use std::path::Path;

use flick_backend::{
    Abi, Backend, BackendId, BackendPin, DeclaredInputs, INTERFACE_PROJECTION,
    INTERFACE_PROJECTION_VERSION, InputKind, Limits, sha256, validate_request,
};
use flick_backend_js::Javascript;
use flick_core::diagnostics::Severity;
use flick_core::iface;
use flick_core::project;
use flick_core::source::SourceMap;
use flick_core::types;

use super::Prepared;
use super::interfaces::builtin_interfaces;
use super::tests::{go_test_descriptor, plan_for};
use crate::backends::options::ResolvedOptions;
use crate::sources::FsHost;

fn assert_no_interface_inputs(
    target: &str,
    compilation: &project::Compilation,
    prepared: &Prepared,
) {
    assert!(
        prepared
            .request
            .inputs
            .iter()
            .all(|i| i.kind != InputKind::Interface),
        "{target} must not receive interface inputs"
    );
    assert!(
        prepared
            .request
            .modules
            .iter()
            .all(|m| m.interface.is_none()),
        "{target} own and built-in modules must have interface: None"
    );
    for module in &compilation.modules {
        let path = format!("{}.iface", module.name.replace('.', "/"));
        let artifact = prepared
            .shared
            .iter()
            .find(|a| a.path == path)
            .unwrap_or_else(|| panic!("own `.iface` artifact `{path}` missing for {target}"));
        iface::read(&artifact.contents, &module.name)
            .expect("published own `.iface` remains valid");
    }
}

#[test]
fn interface_inputs_are_sent_only_when_declared_and_builtins_are_cached() {
    let host = FsHost::new();
    let mut sources = SourceMap::default();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/run/codegen/gadt_rows.fl");
    let (diagnostics, compilation) = project::compile(&host, &mut sources, None, &[root]);
    assert!(
        !diagnostics.iter().any(|d| d.severity == Severity::Error),
        "{diagnostics:?}"
    );
    let pin = BackendPin {
        identity: BackendId {
            id: "test/interfaces".into(),
            version: "1.0.0".into(),
        },
        sha256: sha256(b"test component"),
    };

    let js_desc = Javascript.describe();
    let go_desc = go_test_descriptor();
    assert!(!js_desc.reads_interfaces());
    assert!(!go_desc.reads_interfaces());
    for (target, desc) in [("js", &js_desc), ("go", &go_desc)] {
        let opts = if target == "js" {
            ResolvedOptions::js(false, false, false, false, false)
        } else {
            ResolvedOptions::default()
        };
        let prepared = Prepared::new(
            &host,
            &mut sources,
            None,
            &compilation,
            &plan_for(target, opts),
            pin.clone(),
            desc,
        );
        assert_no_interface_inputs(target, &compilation, &prepared);
    }

    let mut with_ifaces = go_desc;
    with_ifaces.projections = vec![Abi {
        name: INTERFACE_PROJECTION.into(),
        version: INTERFACE_PROJECTION_VERSION.into(),
    }];
    assert!(with_ifaces.reads_interfaces());
    let first = Prepared::new(
        &host,
        &mut sources,
        None,
        &compilation,
        &plan_for("literal-interfaces", ResolvedOptions::default()),
        pin.clone(),
        &with_ifaces,
    );
    let mut inputs = DeclaredInputs::new(&first.request.inputs, |id| first.bytes.get(id).cloned())
        .expect("verified inputs");
    validate_request(&first.request, &mut inputs, Limits::default())
        .expect("request with interface inputs validates");
    let total_builtins = types::builtin_sources().len();
    assert!(
        first.request.modules.len() > compilation.modules.len()
            && first.request.modules.len() < total_builtins,
        "only reached built-ins receive interface inputs (got {}, total builtins {total_builtins})",
        first.request.modules.len(),
    );
    for module in &first.request.modules {
        let id = module
            .interface
            .as_deref()
            .unwrap_or_else(|| panic!("missing interface input for `{}`", module.name));
        let declared = first
            .request
            .inputs
            .iter()
            .find(|i| i.id == id)
            .expect("declared input");
        assert_eq!(declared.kind, InputKind::Interface);
        let bytes = &first.bytes[id];
        assert_eq!(bytes.len() as u64, declared.size);
        assert_eq!(sha256(bytes), declared.sha256);
        iface::read(bytes, &module.name).expect("valid module interface");
    }

    let cached_a = builtin_interfaces(false).expect("cached builtins");
    let cached_b = builtin_interfaces(false).expect("cached builtins reused");
    assert_eq!(cached_a.as_ptr(), cached_b.as_ptr());
    let second = Prepared::new(
        &host,
        &mut sources,
        None,
        &compilation,
        &plan_for("literal-interfaces", ResolvedOptions::default()),
        pin,
        &with_ifaces,
    );
    assert_eq!(first.request.inputs, second.request.inputs);
    assert_eq!(first.bytes, second.bytes);
}
