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
