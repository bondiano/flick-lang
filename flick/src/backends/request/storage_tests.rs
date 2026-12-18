//! Call the component directly, without driver validation or a CLI handshake.

use super::{Backend, BackendPin, DeclaredInputs, fixture_at};
use crate::component;
use flick_backend::host::{Budget, WasmBackend};
use flick_ir::{
    Expr, ExprKind, ItemKind, MemoryEvidence, MemoryProperty, Program, Span, StorageOp,
};

fn require_alignment(expr: &mut Expr, site: &mut Option<Span>) {
    if let ExprKind::Storage(storage) = &mut expr.kind
        && matches!(storage.op, StorageOp::Alloc { .. })
        && site.is_none()
    {
        let mut evidence = MemoryEvidence::access(&storage.op).expect("allocation");
        evidence.required.push(MemoryProperty::Alignment(32));
        storage.evidence = Some(Box::new(evidence));
        *site = Some(expr.span);
    }
    expr.each_child_mut(&mut |child| require_alignment(child, site));
}

#[test]
fn the_pinned_component_rechecks_memory_on_check_and_direct_generation() {
    let (mut prepared, _) = fixture_at(
        "tests/run/codegen/local_state_counter.fl",
        false,
        false,
        true,
    );
    let bytes = include_bytes!("../../../../backends/js/package/component.wasm");
    let pin = BackendPin {
        identity: prepared.request.backend.identity.clone(),
        sha256: flick_backend::sha256(bytes),
    };
    let backend = WasmBackend::load(
        component::engine().expect("engine"),
        pin.clone(),
        bytes,
        Budget::default(),
    )
    .expect("pinned JS component");
    prepared.request.backend = pin;
    let mut inputs = DeclaredInputs::new(&prepared.request.inputs, |id| {
        prepared.bytes.get(id).cloned()
    })
    .expect("fixture inputs");
    backend
        .check_target(&prepared.request, &mut inputs)
        .expect("ordinary local slot");
    let mut program = Program::from_cbor(&prepared.request.program).expect("fixture program");
    let mut site = None;
    for module in program.modules.iter_mut().filter(|m| !m.builtin) {
        for item in &mut module.items {
            if let ItemKind::Value { body, .. } = &mut item.kind {
                require_alignment(body, &mut site);
            }
        }
    }
    let site = site.expect("counter allocation");
    prepared.request.program = program.to_cbor();
    // Simulate a caller dropping the capability from the request header.
    let check = backend
        .check_target(&prepared.request, &mut inputs)
        .expect_err("check rejects");
    let generate = backend
        .generate(&prepared.request, &mut inputs)
        .expect_err("no partial artifact");
    for diagnostics in [check, generate] {
        assert!(
            diagnostics[0].message.contains("memory.alignment"),
            "{diagnostics:?}"
        );
        let at = diagnostics[0].span.as_ref().expect("source span");
        assert_eq!(
            (at.file, at.start, at.end),
            (site.file.index(), site.start, site.end)
        );
    }
}
