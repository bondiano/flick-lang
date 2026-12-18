use std::cell::Cell;

use flick_backend::{Capability, Limits, Policy, generate};

use super::{Mock, common, request};

#[test]
fn a_backend_without_storage_capabilities_cannot_emit_a_partial_artifact() {
    use flick_ir::{Expr, ExprKind, ItemKind, Lit, Program, StorageExpr, StorageOp};
    let backend = Mock {
        calls: Cell::new(0),
        refuse: false,
        unstable: false,
    };
    let mut request = request();
    let mut program = Program::from_cbor(&request.program).expect("fixture program");
    let ItemKind::Value { body, .. } = &mut program.modules[0].items[0].kind else {
        unreachable!()
    };
    let span = body.span;
    *body = Expr::new(
        ExprKind::Storage(Box::new(StorageExpr {
            evidence: None,
            op: StorageOp::Region { region: "s".into() },
            operands: vec![Expr::new(ExprKind::Lit(Lit::Unit), span)],
        })),
        span,
    );
    request.program = program.to_cbor();
    request.target.required_capabilities = program
        .storage_requirements()
        .into_iter()
        .map(|name| Capability {
            name: name.into(),
            version: flick_ir::STORAGE_CAPABILITY_VERSION.into(),
        })
        .collect();
    let policy = Policy {
        authorize_step: &common::authorize,
        authorize_launch: &common::authorize_launch,
        toolchains: &[],
        environment: &[],
        reserved_paths: &[],
        limits: Limits::default(),
    };
    let error = generate(
        &backend,
        &request,
        &policy,
        |_| panic!("no inputs before handshake"),
        true,
    )
    .err()
    .expect("unsupported local region");
    assert!(error.to_string().contains("storage.local"), "{error}");
    assert_eq!(backend.calls.get(), 0);
}

#[test]
fn a_matching_storage_class_cannot_hide_a_dropped_or_unsupported_range_requirement() {
    use flick_backend::{check_storage, handshake, validate_request};
    use flick_ir::{
        ExprKind, ItemKind, MemoryEvidence, MemoryProperty, PRIVATE_STORAGE_CAPABILITIES, Program,
        STORAGE_CAPABILITY_VERSION, StorageExpr, StorageOp, StorageOwner,
    };
    let mut request = request();
    let mut program = Program::from_cbor(&request.program).expect("fixture program");
    let ItemKind::Value { body, .. } = &mut program.modules[0].items[0].kind else {
        unreachable!()
    };
    let span = body.span;
    let op = StorageOp::Alloc {
        owner: StorageOwner::Confined,
        labels: vec!["slot".into()],
    };
    let mut evidence = MemoryEvidence::access(&op).expect("allocation");
    evidence.required.push(MemoryProperty::Alignment(32));
    body.kind = ExprKind::Storage(Box::new(StorageExpr {
        evidence: Some(Box::new(evidence)),
        op,
        operands: vec![body.clone()],
    }));
    // A component caller can supply a built-in as an explicit entry. It
    // remains a root even with no incoming reference or lang-item role.
    program.modules[0].builtin = true;
    assert!(program.storage_requirements().is_empty());
    request.modules[0].role = flick_backend::ModuleRole::Builtin;
    let entry = request.entries.pop().expect("explicit main");
    assert!(flick_backend::storage_requirements(&request, &program).is_empty());
    request.entries.push(entry);
    assert_eq!(
        flick_backend::storage_requirements(&request, &program).get("memory.alignment"),
        Some(&span)
    );
    request.program = program.to_cbor();
    let cap = |name: &str| Capability {
        name: name.into(),
        version: STORAGE_CAPABILITY_VERSION.into(),
    };
    request
        .target
        .required_capabilities
        .push(cap("storage.confined"));
    let reason = validate_request(&request, &mut common::inputs(&request), Limits::default())
        .expect_err("dropped memory capability");
    assert!(reason.contains("memory.alignment"), "{reason}");
    request
        .target
        .required_capabilities
        .push(cap("memory.alignment"));
    let mut descriptor = common::descriptor();
    descriptor.capabilities.push(cap("storage.confined"));
    assert!(handshake(&request.backend, &descriptor, &request.target).is_err());
    descriptor.capabilities.push(cap("memory.alignment"));
    handshake(&request.backend, &descriptor, &request.target).expect("matching names");
    let mut old = descriptor.clone();
    old.ir.minimum = "0.26.0".into();
    old.ir.maximum_exclusive = "0.27.0".into();
    assert!(handshake(&request.backend, &old, &request.target).is_err());
    let error = check_storage(&request, &program, &PRIVATE_STORAGE_CAPABILITIES)
        .expect_err("an ordinary slot cannot promise 32-byte alignment");
    assert!(error[0].message.contains("memory.alignment"));
    let site = error[0].span.as_ref().expect("access span");
    assert_eq!(
        (site.file, site.start, site.end),
        (span.file.index(), span.start, span.end)
    );
}

#[test]
fn a_direct_component_call_checks_mandatory_header_properties_too() {
    use flick_backend::check_storage;
    use flick_ir::{PRIVATE_STORAGE_CAPABILITIES, Program};
    let mut request = request();
    let program = Program::from_cbor(&request.program).expect("fixture program");
    for (name, version) in [("memory.alignment", "0.1.0"), ("storage.local", "99.0.0")] {
        request.target.required_capabilities = vec![Capability {
            name: name.into(),
            version: version.into(),
        }];
        let diagnostics = check_storage(&request, &program, &PRIVATE_STORAGE_CAPABILITIES)
            .expect_err("header requires unavailable property");
        assert!(diagnostics[0].message.contains(name));
    }
}

#[test]
fn an_unsupported_required_ownership_capability_fails_preflight() {
    use flick_backend::{check_storage, handshake, validate_request};
    use flick_ir::{
        ItemKind, OWNERSHIP_EVIDENCE_VERSION, OwnershipCapability, OwnershipEvidence,
        OwnershipFact, OwnershipSite, PRIVATE_STORAGE_CAPABILITIES, Program,
        STORAGE_CAPABILITY_VERSION, StorageOp,
    };
    let mut request = request();
    let mut program = Program::from_cbor(&request.program).expect("fixture program");
    let item_name = match &program.modules[0].items[0].kind {
        ItemKind::Value { name, .. } => name.clone(),
        _ => unreachable!(),
    };
    program.modules[0]
        .exports
        .ownership_evidence
        .push(OwnershipEvidence {
            version: OWNERSHIP_EVIDENCE_VERSION,
            item: item_name,
            fact: OwnershipFact::NonDuplicableMove,
            site: OwnershipSite::Storage {
                op: StorageOp::AtOnce,
                read_only: false,
            },
            required_capability: Some(OwnershipCapability::ZeroCopyMove),
        });
    assert!(
        flick_backend::storage_requirements(&request, &program)
            .contains_key("ownership.zero-copy-move")
    );
    request.program = program.to_cbor();

    // Omitting the mandatory ownership capability from required_capabilities fails request validation.
    let err = validate_request(&request, &mut common::inputs(&request), Limits::default())
        .expect_err("dropped mandatory ownership capability");
    assert!(err.contains("ownership.zero-copy-move"), "{err}");

    // Declaring it fails handshake unless the backend descriptor advertises it.
    let cap = Capability {
        name: "ownership.zero-copy-move".into(),
        version: STORAGE_CAPABILITY_VERSION.into(),
    };
    request.target.required_capabilities.push(cap.clone());
    let mut descriptor = common::descriptor();
    assert!(handshake(&request.backend, &descriptor, &request.target).is_err());
    descriptor.capabilities.push(cap);
    handshake(&request.backend, &descriptor, &request.target).expect("matching ownership cap");

    // A backend supporting only ordinary private storage rejects the mandatory contract (`P012`).
    let diagnostics = check_storage(&request, &program, &PRIVATE_STORAGE_CAPABILITIES)
        .expect_err("backend cannot honor required zero-copy move contract");
    assert_eq!(diagnostics[0].code, "P012");
    assert!(diagnostics[0].message.contains("ownership.zero-copy-move"));
}
