use super::{at, program};
use crate::{
    AtomicAccess, Expr, ExprKind, FileId, Lit, Param, Pat, Stage, Stmt, StorageExpr,
    StorageFieldMode, StorageOp, StorageOrder, StorageOwner, TypeInterner, TypeRef, validate,
};
use std::collections::BTreeSet;

fn operation(op: StorageOp, operands: Vec<Expr>, ty: Option<TypeRef>) -> Expr {
    let mut expr = at(ExprKind::Storage(Box::new(StorageExpr {
        evidence: None,
        op,
        operands,
    })));
    expr.ty = ty;
    expr
}

fn unit() -> Expr {
    at(ExprKind::Lit(Lit::Unit))
}

fn errors(expr: Expr) -> Vec<String> {
    validate(
        &program(expr),
        &|_| false,
        &BTreeSet::from([FileId::new(0)]),
    )
}

fn integer(n: i32) -> Expr {
    at(ExprKind::Lit(Lit::Int(n)))
}

fn fields(owner: StorageOwner, mode: StorageFieldMode) -> (TypeRef, TypeRef, TypeRef) {
    let mut types = TypeInterner::new();
    let int = types.named("Prelude", "Int", vec![]);
    let unit = types.named("Prelude", "Unit", vec![]);
    let handle = types.storage_handle(owner, vec![("n".into(), mode, int.clone())]);
    (handle, int, unit)
}

fn cell(owner: &StorageOwner, ty: &TypeRef) -> Expr {
    operation(
        StorageOp::Alloc {
            owner: owner.clone(),
            labels: vec!["n".into()],
        },
        vec![integer(41)],
        Some(ty.clone()),
    )
}

#[test]
fn fresh_region_orders_writes_and_reads_and_preserves_every_wire_operand() {
    let owner = StorageOwner::Local("outer".into());
    let (handle, int, unit) = fields(owner.clone(), StorageFieldMode::Mutable);
    let bind = Stmt::let_typed(
        Pat::Bind("c".into()),
        vec![("c".into(), handle.clone())],
        cell(&owner, &handle),
    );
    let local = || at(ExprKind::Local("c".into()));
    let write = operation(
        StorageOp::Store {
            owner: owner.clone(),
            field: "n".into(),
        },
        vec![local(), integer(42)],
        Some(unit),
    );
    let read = operation(
        StorageOp::Load {
            owner,
            field: "n".into(),
        },
        vec![local()],
        Some(int.clone()),
    );
    let body = at(ExprKind::Block(
        vec![bind, Stmt::Expr(write)],
        Box::new(read),
    ));
    let region = operation(
        StorageOp::Region {
            region: "outer".into(),
        },
        vec![body],
        Some(int),
    );
    assert!(
        errors(region.clone()).is_empty(),
        "{:?}",
        errors(region.clone())
    );
    let expected = program(region);
    assert_eq!(
        expected.storage_requirements(),
        BTreeSet::from(["storage.local"])
    );
    #[cfg(feature = "json")]
    assert_eq!(
        crate::Program::from_json(&expected.to_json()).expect("checked storage IR round-trips"),
        expected
    );
    #[cfg(feature = "cbor")]
    assert_eq!(
        crate::Program::from_cbor(&expected.to_cbor()).expect("checked storage IR round-trips"),
        expected
    );
}

#[test]
fn handle_layout_modes_and_owner_are_checked_at_each_access() {
    let owner = StorageOwner::Confined;
    let (plain, int, unit) = fields(owner.clone(), StorageFieldMode::Plain);
    let store = operation(
        StorageOp::Store {
            owner: owner.clone(),
            field: "n".into(),
        },
        vec![cell(&owner, &plain), integer(7)],
        Some(unit),
    );
    assert!(
        errors(store)
            .iter()
            .any(|e| e.contains("cannot access Plain"))
    );
    let load = |owner: StorageOwner, receiver| {
        operation(
            StorageOp::Load {
                owner,
                field: "n".into(),
            },
            vec![receiver],
            Some(int.clone()),
        )
    };
    assert!(
        errors(load(owner.clone(), integer(8)))
            .iter()
            .any(|e| e.contains("checked storage handle"))
    );
    let wrong = errors(load(
        StorageOwner::Local("wrong".into()),
        cell(&owner, &plain),
    ));
    assert!(wrong.iter().any(|e| e.contains("not in scope")));
    assert!(wrong.iter().any(|e| e.contains("ownership evidence")));
    let structural = at(ExprKind::Field(Box::new(cell(&owner, &plain)), "n".into()));
    assert!(
        errors(structural)
            .iter()
            .any(|e| e.contains("explicit storage access"))
    );
    let fake = Expr {
        ty: Some(plain),
        ..at(ExprKind::Record(vec![("n".into(), integer(1))]))
    };
    assert!(
        errors(load(owner, fake))
            .iter()
            .any(|e| e.contains("cannot mint storage"))
    );
}

#[test]
fn regions_are_lexical_and_a_plain_handle_cannot_transfer_ownership() {
    let owner = StorageOwner::Local("s".into());
    let (handle, _, _) = fields(owner.clone(), StorageFieldMode::Mutable);
    assert!(
        errors(cell(&owner, &handle))
            .iter()
            .any(|e| e.contains("not in scope"))
    );
    let escape = operation(
        StorageOp::Region { region: "s".into() },
        vec![cell(&owner, &handle)],
        None,
    );
    assert!(errors(escape).iter().any(|e| e.contains("escapes")));
    let param = operation(
        StorageOp::RegionParam { region: "s".into() },
        vec![unit()],
        None,
    );
    assert!(errors(param).iter().any(|e| e.contains("function entry")));
    let transfer = operation(
        StorageOp::Transfer,
        vec![cell(&owner, &handle)],
        Some(handle),
    );
    assert!(
        errors(transfer)
            .iter()
            .any(|e| e.contains("exclusive ownership evidence"))
    );
}

#[test]
fn atomic_read_modify_write_is_one_ordered_instruction_at_serialization() {
    let owner = StorageOwner::Shared;
    let (handle, int, unit) = fields(owner.clone(), StorageFieldMode::Atomic);
    let make = |access, args, result| {
        operation(
            StorageOp::Atomic {
                owner: owner.clone(),
                field: "n".into(),
                access,
            },
            args,
            Some(result),
        )
    };
    let add = make(
        AtomicAccess::FetchAdd(StorageOrder::SeqCst),
        vec![cell(&owner, &handle), integer(1)],
        int,
    );
    assert!(errors(add.clone()).is_empty(), "{:?}", errors(add.clone()));
    let expected = program(add);
    assert_eq!(
        expected.storage_requirements(),
        BTreeSet::from(["storage.atomic"])
    );
    #[cfg(feature = "json")]
    assert_eq!(
        crate::Program::from_json(&expected.to_json()).expect("checked storage IR round-trips"),
        expected
    );
    #[cfg(feature = "cbor")]
    assert_eq!(
        crate::Program::from_cbor(&expected.to_cbor()).expect("checked storage IR round-trips"),
        expected
    );
    let invalid = make(
        AtomicAccess::Store(StorageOrder::Acquire),
        vec![cell(&owner, &handle), integer(1)],
        unit,
    );
    assert!(errors(invalid).iter().any(|e| e.contains("memory order")));
}

#[test]
fn comparing_publications_requires_an_observed_identity_even_for_equal_values() {
    let owner = StorageOwner::Shared;
    let (handle, int, _) = fields(owner.clone(), StorageFieldMode::Publication);
    let mut types = TypeInterner::new();
    let boolean = types.named("Prelude", "Bool", vec![]);
    let witness = types.storage_publication(int);
    let atomic = |access| StorageOp::Atomic {
        owner: owner.clone(),
        field: "n".into(),
        access,
    };
    let observed = operation(
        atomic(AtomicAccess::Observe(StorageOrder::Acquire)),
        vec![cell(&owner, &handle)],
        Some(witness),
    );
    let compare = |expected| {
        operation(
            atomic(AtomicAccess::ComparePublish {
                success: StorageOrder::AcqRel,
                failure: StorageOrder::Acquire,
            }),
            vec![cell(&owner, &handle), expected, integer(41)],
            Some(boolean.clone()),
        )
    };
    let legal = program(compare(observed));
    assert!(validate(&legal, &|_| false, &BTreeSet::from([FileId::new(0)])).is_empty());
    assert_eq!(
        legal.storage_requirements(),
        BTreeSet::from(["storage.atomic", "storage.publication"])
    );
    #[cfg(feature = "cbor")]
    assert_eq!(
        crate::Program::from_cbor(&legal.to_cbor())
            .expect("checked storage IR round-trips")
            .to_cbor(),
        legal.to_cbor()
    );
    assert!(
        errors(compare(integer(41)))
            .iter()
            .any(|e| e.contains("publication identity"))
    );
}

#[test]
fn malformed_layouts_and_region_binders_are_rejected_after_import() {
    use crate::{Param, Stage};
    let (_, int, _) = fields(StorageOwner::Confined, StorageFieldMode::Mutable);
    let s = StorageOwner::Local("s".into());
    let (handle, _, _) = fields(s.clone(), StorageFieldMode::Mutable);
    let source = cell(&s, &handle);
    let read = operation(
        StorageOp::Load {
            owner: s,
            field: "n".into(),
        },
        vec![source],
        Some(int.clone()),
    );
    let param = operation(
        StorageOp::RegionParam { region: "s".into() },
        vec![read],
        Some(int),
    );
    let callback = |stage| {
        at(ExprKind::Lambda {
            params: vec![Param {
                pat: Pat::Wild,
                stage,
                ty: None,
                binder_types: vec![],
            }],
            body: Box::new(param.clone()),
        })
    };
    assert!(errors(callback(Stage::Sync)).is_empty());
    assert!(
        errors(callback(Stage::Pure))
            .iter()
            .any(|e| e.contains("region parameter outside"))
    );
    let outer = operation(
        StorageOp::Region { region: "s".into() },
        vec![operation(
            StorageOp::Region { region: "s".into() },
            vec![unit()],
            None,
        )],
        None,
    );
    assert!(
        errors(outer)
            .iter()
            .any(|e| e.contains("reuses a live region"))
    );
    let mut types = TypeInterner::new();
    let bad_handle = types.named("$storage", "Local", vec![]);
    let fake = cell(&StorageOwner::Confined, &bad_handle);
    assert!(
        errors(fake)
            .iter()
            .any(|e| e.contains("malformed storage type evidence"))
    );
}

#[test]
fn forwarding_an_abstract_local_payload_preserves_its_owner_when_instantiated() {
    use crate::storage::{StorageLayout, is_storage_handle, malformed_storage_type};
    let mut types = TypeInterner::new();
    let region = types.var("s");
    let payload = types.var("a");
    let generic = types.named("$storage", "Local", vec![region, payload]);
    assert!(is_storage_handle(&generic));
    assert!(!malformed_storage_type(&generic));
    assert!(StorageLayout::from_type(&generic).is_none());
    let owner = StorageOwner::Local("outer".into());
    let (confined, _, _) = fields(StorageOwner::Confined, StorageFieldMode::Mutable);
    let (expected, _, _) = fields(owner.clone(), StorageFieldMode::Mutable);
    let outer = types.var("outer");
    let actual = generic.substitute(&[("s", &outer), ("a", &confined)], &mut types);
    assert_eq!(actual, expected);
    let (exclusive, _, _) = fields(StorageOwner::Exclusive, StorageFieldMode::Mutable);
    let wrong = generic.substitute(&[("s", &outer), ("a", &exclusive)], &mut types);
    assert!(malformed_storage_type(&wrong));
    let (_, int, _) = fields(owner, StorageFieldMode::Mutable);
    let mut receiver = at(ExprKind::Local("abstract".into()));
    receiver.ty = Some(generic);
    let load = operation(
        StorageOp::Load {
            owner: StorageOwner::Local("s".into()),
            field: "n".into(),
        },
        vec![receiver],
        Some(int),
    );
    assert!(
        errors(load)
            .iter()
            .any(|e| e.contains("requires a checked storage handle"))
    );
}

#[test]
fn open_storage_handle_validates_access_and_rejects_allocation() {
    let mut types = TypeInterner::new();
    let int = types.named("Prelude", "Int", vec![]);
    let string = types.named("Prelude", "String", vec![]);
    let open = types.storage_handle_with_tail(
        StorageOwner::Confined,
        vec![("n".into(), StorageFieldMode::Mutable, int.clone())],
        Some("r".into()),
    );
    let tail_row = types.record(vec![("name".into(), string.clone())], None);
    let closed = types.storage_handle(
        StorageOwner::Confined,
        vec![
            ("n".into(), StorageFieldMode::Mutable, int.clone()),
            ("name".into(), StorageFieldMode::Plain, string),
        ],
    );
    assert_eq!(open.substitute(&[("r", &tail_row)], &mut types), closed);

    let mut receiver = at(ExprKind::Local("open_cell".into()));
    receiver.ty = Some(open.clone());
    let load = operation(
        StorageOp::Load {
            owner: StorageOwner::Confined,
            field: "n".into(),
        },
        vec![receiver],
        Some(int.clone()),
    );
    let mut lam = at(ExprKind::Lambda {
        params: vec![Param {
            pat: Pat::Bind("open_cell".into()),
            stage: Stage::Runtime,
            ty: Some(open.clone()),
            binder_types: vec![("open_cell".into(), open.clone())],
        }],
        body: Box::new(load),
    });
    lam.ty = Some(types.fun(open.clone(), Stage::Runtime, int));
    assert!(errors(lam).is_empty());

    let bad_alloc = cell(&StorageOwner::Confined, &open);
    assert!(
        errors(bad_alloc)
            .iter()
            .any(|e| e.contains("closed storage layout"))
    );
}

#[test]
fn memory_requests_survive_round_trips_and_reject_stale_sites() {
    use crate::{ByteOrder, MemoryEvidence, MemoryPlace, MemoryProperty as P, MemoryRange};

    let owner = StorageOwner::Confined;
    let (handle, int, _) = fields(owner.clone(), StorageFieldMode::Mutable);
    let op = StorageOp::Load {
        owner: owner.clone(),
        field: "n".into(),
    };
    let mut evidence = MemoryEvidence::access(&op).expect("well formed memory fixture");
    evidence
        .preferred
        .push(P::Location(MemoryPlace::ExternalRam));
    evidence.required.extend([
        P::Alignment(32),
        P::Layout {
            width: 4,
            stride: 8,
            order: ByteOrder::Little,
        },
        P::NoAlloc,
    ]);
    let read = |evidence| {
        let mut read = operation(op.clone(), vec![cell(&owner, &handle)], Some(int.clone()));
        let ExprKind::Storage(storage) = &mut read.kind else {
            unreachable!()
        };
        storage.evidence = Some(Box::new(evidence));
        read
    };
    let expr = read(evidence.clone());
    assert!(
        errors(expr.clone()).is_empty(),
        "{:?}",
        errors(expr.clone())
    );
    let p = program(expr);
    assert!(p.same_memory_requests(&p.clone()));
    let mut downgraded = evidence.clone();
    downgraded.required.remove(1);
    assert!(!p.same_memory_requests(&program(read(downgraded))));
    assert!(!p.same_memory_requests(&program(unit())));
    assert_eq!(
        p.storage_requirements(),
        BTreeSet::from([
            "storage.confined",
            "memory.alignment",
            "memory.layout",
            "memory.no-alloc"
        ])
    );
    #[cfg(any(feature = "cbor", feature = "json"))]
    check_memory_wire(&p);

    let invalid = |evidence| {
        let expr = read(evidence);
        assert!(
            program(expr.clone())
                .storage_requirements()
                .contains("memory.invalid-evidence")
        );
        assert!(!errors(expr).is_empty());
    };
    let mut stale = evidence.clone();
    stale.version += 1;
    invalid(stale);
    let mut wrong_range = evidence.clone();
    wrong_range.range = MemoryRange::Element;
    invalid(wrong_range);
    let mut wrong_owner = evidence.clone();
    wrong_owner.operation = StorageOp::Load {
        owner: StorageOwner::Exclusive,
        field: "n".into(),
    };
    invalid(wrong_owner);
    let mut wrong_field = evidence.clone();
    wrong_field.operation = StorageOp::Load {
        owner: owner.clone(),
        field: "other".into(),
    };
    invalid(wrong_field);
    for property in [
        P::Alignment(3),
        P::Layout {
            width: 4,
            stride: 2,
            order: ByteOrder::Little,
        },
        P::Location(MemoryPlace::InternalRam),
    ] {
        let mut bad = evidence.clone();
        bad.required[1] = property;
        invalid(bad);
    }
    evidence.required.clear();
    invalid(evidence);
}

#[test]
fn ordinary_write_cannot_certify_flash_or_allocation_freedom() {
    use crate::{MemoryEvidence, MemoryPlace, MemoryProperty as P};
    let op = StorageOp::ArrayMake {
        owner: StorageOwner::Local("s".into()),
    };
    let mut request = MemoryEvidence::access(&op).expect("well formed memory fixture");
    request
        .required
        .push(P::Location(MemoryPlace::ReadOnlyFlash));
    assert!(
        request
            .validate(&op)
            .expect_err("impossible request")
            .contains("read-only")
    );
    request.required[1] = P::NoAlloc;
    assert!(
        request
            .validate(&op)
            .expect_err("impossible request")
            .contains("allocating")
    );
    request.required.pop();
    request.rename_region("s", "fresh");
    assert!(request.validate(&op).is_err());
    assert!(
        request
            .validate(&StorageOp::ArrayMake {
                owner: StorageOwner::Local("fresh".into())
            })
            .is_ok()
    );
}

#[cfg(any(feature = "cbor", feature = "json"))]
fn check_memory_wire(p: &crate::Program) {
    #[cfg(feature = "cbor")]
    assert_eq!(
        crate::Program::from_cbor(&p.to_cbor()).expect("well formed memory fixture"),
        *p
    );
    #[cfg(feature = "json")]
    assert_eq!(
        serde_json::from_slice::<crate::Program>(
            &serde_json::to_vec(p).expect("well formed memory fixture")
        )
        .expect("well formed memory fixture"),
        *p
    );
}

#[test]
fn reading_a_plain_field_does_not_prove_write_access() {
    use crate::{MemoryEvidence, MemoryProperty};
    let owner = StorageOwner::Confined;
    let (handle, int, _) = fields(owner.clone(), StorageFieldMode::Plain);
    let op = StorageOp::Load {
        owner: owner.clone(),
        field: "n".into(),
    };
    let mut request = MemoryEvidence::access(&op).expect("reader");
    request.required.push(MemoryProperty::Writable);
    let mut read = operation(op, vec![cell(&owner, &handle)], Some(int));
    let ExprKind::Storage(storage) = &mut read.kind else {
        unreachable!()
    };
    storage.evidence = Some(Box::new(request));
    assert!(errors(read).iter().any(|e| e.contains("access right")));
}
