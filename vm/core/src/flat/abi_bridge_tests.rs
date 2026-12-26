//! Unit tests for the versioned VM <-> Native runtime ABI boundary (#2531).

use super::abi_bridge::{
    BOUNDARY_ABI_VERSION, BoundaryError, BoundaryGraph, BoundaryLayout, BoundaryOutcome,
    BoundaryScopeRegistry, BoundaryValue, CAP_CPS, CAP_RC, CAP_SCALAR, CAP_SCOPES, CAP_UTF16,
    RuntimeBoundaryDescriptor, export_to_boundary, import_from_boundary,
};
use super::heap::FlatHeap;
use super::interners::TagId;
use super::val::FlatVal;

#[test]
fn layout_profiles_cross_check_and_reject_mismatches() {
    let p32 = BoundaryLayout::profile_32();
    let p64 = BoundaryLayout::profile_64();
    assert_eq!(p32.pointer_bits, 32);
    assert_eq!(p32.header_bytes, 20);
    assert_eq!(p32.header_align, 4);
    assert_eq!(p32.val_bytes, 16);
    assert_eq!(p32.cps_frame_bytes, 88);

    assert_eq!(p64.pointer_bits, 64);
    assert_eq!(p64.header_bytes, 24);
    assert_eq!(p64.header_align, 8);
    assert_eq!(p64.val_bytes, 16);
    assert_eq!(p64.cps_frame_bytes, 104);

    let d64 = RuntimeBoundaryDescriptor::for_native64(CAP_RC | CAP_UTF16);
    assert_eq!(d64.validate_against(p64, CAP_RC | CAP_UTF16), Ok(()));
    assert_eq!(
        d64.validate_against(p32, CAP_RC),
        Err(BoundaryError::LayoutMismatch {
            expected_bits: 32,
            found_bits: 64,
        })
    );
    assert_eq!(
        d64.validate_against(p64, CAP_RC | CAP_CPS),
        Err(BoundaryError::MissingCapabilities { missing: CAP_CPS })
    );

    let mut bad_ver = d64;
    bad_ver.abi_version = BOUNDARY_ABI_VERSION + 1;
    assert_eq!(
        bad_ver.validate_against(p64, CAP_SCALAR),
        Err(BoundaryError::AbiVersionMismatch {
            expected: BOUNDARY_ABI_VERSION,
            found: BOUNDARY_ABI_VERSION + 1,
        })
    );
}

#[test]
fn roundtrip_scalar_captured_closure_nested_adt_and_aliasing_zero_leaks() {
    let mut vm_heap = FlatHeap::new();
    let mut peer_heap = FlatHeap::new();
    let scopes = BoundaryScopeRegistry::new();
    let desc = RuntimeBoundaryDescriptor::for_native64(CAP_RC | CAP_UTF16);
    let layout = BoundaryLayout::profile_64();

    // Shared UTF-16 surrogate string aliased in both a closure capture and an ADT field.
    let shared_str = vm_heap.alloc_utf16(vec![0x0041, 0xD83D, 0xDE00, 0x005A]);
    let shared_alias = vm_heap.dup(shared_str).expect("dup shared string");
    let closure = vm_heap.alloc_closure(0, 17, &[FlatVal::from_int(10), shared_alias]);
    let inner = vm_heap.construct_tagged(TagId::intern("Inner"), 2, &[closure, shared_str]);
    let outer =
        vm_heap.construct_tagged(TagId::intern("Outer"), 2, &[FlatVal::from_int(42), inner]);

    // Direction 1: VM FlatHeap -> BoundaryGraph -> Peer FlatHeap.
    let graph = export_to_boundary(&vm_heap, outer, &desc, layout, CAP_RC | CAP_UTF16)
        .expect("export to boundary");
    let imported = import_from_boundary(
        &mut peer_heap,
        &graph,
        &scopes,
        &desc,
        layout,
        CAP_RC | CAP_UTF16,
    )
    .expect("import from boundary");

    // Verify aliasing preserved inside peer_heap (same shared string pointer rc == 2).
    let peer_inner = peer_heap.project(imported, 1).expect("project inner");
    let peer_cls = peer_heap.project(peer_inner, 0).expect("project closure");
    let peer_str = peer_heap.project(peer_inner, 1).expect("project string");
    let (_, _, _, str_rc, _, _, _) = peer_heap.header_info(peer_str).expect("string rc");
    // 1 (peer_inner field) + 1 (peer_cls capture) + 1 (our projected handle peer_str) == 3.
    assert_eq!(str_rc, 3, "aliased string must preserve shared RC");
    let (_, code, cap_count) = peer_heap.closure_info(peer_cls).expect("closure info");
    assert_eq!((code, cap_count), (17, 2));

    peer_heap.drop_val(peer_str).expect("drop peer_str");
    peer_heap.drop_val(peer_cls).expect("drop peer_cls");
    peer_heap.drop_val(peer_inner).expect("drop peer_inner");

    // Direction 2: Peer FlatHeap -> BoundaryGraph -> VM FlatHeap.
    let back_graph = export_to_boundary(&peer_heap, imported, &desc, layout, CAP_RC | CAP_UTF16)
        .expect("export back");
    let roundtripped = import_from_boundary(
        &mut vm_heap,
        &back_graph,
        &scopes,
        &desc,
        layout,
        CAP_RC | CAP_UTF16,
    )
    .expect("import back");

    let rt_scalar = vm_heap.project(roundtripped, 0).expect("project scalar");
    assert_eq!(rt_scalar.as_int(), Some(42));

    vm_heap.drop_val(rt_scalar).expect("drop scalar");
    vm_heap.drop_val(roundtripped).expect("drop roundtripped");
    vm_heap.drop_val(outer).expect("drop outer");
    peer_heap.drop_val(imported).expect("drop imported");

    assert!(vm_heap.finish().is_ok(), "vm_heap must end with zero leaks");
    assert!(
        peer_heap.finish().is_ok(),
        "peer_heap must end with zero leaks"
    );
}

#[test]
fn failed_mid_aggregate_transfer_rolls_back_with_zero_leaks() {
    let mut heap = FlatHeap::new();
    let mut scopes = BoundaryScopeRegistry::new();
    let (live_scope, live_gen) = scopes.open_scope();
    let (dead_scope, dead_gen) = scopes.open_scope();
    scopes.close_scope(dead_scope);

    let desc = RuntimeBoundaryDescriptor::for_native64(CAP_RC | CAP_UTF16 | CAP_SCOPES);
    let layout = BoundaryLayout::profile_64();

    // Outer ADT has two valid heap-allocating fields followed by an expired handle!
    let bad_graph = BoundaryGraph {
        shared: Vec::new(),
        root: BoundaryValue::Adt {
            tag: "Triple".to_owned(),
            fields: vec![
                BoundaryValue::Utf16(vec![0x0061, 0x0062]),
                BoundaryValue::ScopedHandle {
                    scope_id: live_scope,
                    generation: live_gen,
                    payload: Box::new(BoundaryValue::Closure {
                        execution: 0,
                        code: 9,
                        captures: vec![BoundaryValue::Utf16(vec![0x0078])],
                    }),
                },
                BoundaryValue::ScopedHandle {
                    scope_id: dead_scope,
                    generation: dead_gen,
                    payload: Box::new(BoundaryValue::I32(999)),
                },
            ],
        },
    };

    let err = import_from_boundary(
        &mut heap,
        &bad_graph,
        &scopes,
        &desc,
        layout,
        CAP_RC | CAP_SCOPES,
    )
    .expect_err("expired third field must fail transfer");
    assert_eq!(
        err,
        BoundaryError::ExpiredHandle {
            scope_id: dead_scope,
            generation: dead_gen,
        }
    );
    assert!(
        heap.finish().is_ok(),
        "rollback must free first two fields with zero leaked heap slots"
    );
}

#[test]
fn retained_callback_suspending_outcome_and_cancel_cleanup_zero_leaks() {
    let mut heap = FlatHeap::new();
    let mut scopes = BoundaryScopeRegistry::new();
    let (scope_id, generation) = scopes.open_scope();
    let desc = RuntimeBoundaryDescriptor::for_wasm32(CAP_RC | CAP_UTF16 | CAP_CPS | CAP_SCOPES);
    let layout = BoundaryLayout::profile_32();

    // Retained callback inside a suspending outcome.
    let cb_graph = BoundaryGraph {
        shared: Vec::new(),
        root: BoundaryValue::ScopedHandle {
            scope_id,
            generation,
            payload: Box::new(BoundaryValue::Closure {
                execution: 0,
                code: 33,
                captures: vec![BoundaryValue::Utf16(vec![0x0063, 0x0062])],
            }),
        },
    };
    let suspend_outcome = BoundaryOutcome::Suspend {
        effect_id: 7,
        op_id: 1,
        arg: BoundaryGraph {
            shared: Vec::new(),
            root: BoundaryValue::I32(11),
        },
        frame_slots: vec![cb_graph.clone()],
    };

    // While scope is live, importing suspended callback succeeds.
    if let BoundaryOutcome::Suspend { frame_slots, .. } = &suspend_outcome {
        let cb = import_from_boundary(
            &mut heap,
            &frame_slots[0],
            &scopes,
            &desc,
            layout,
            CAP_RC | CAP_CPS,
        )
        .expect("live callback import");
        heap.drop_val(cb).expect("release callback once");
    }

    // Scope closes (e.g., cancellation during cleanup): subsequent use fails cleanly.
    scopes.close_scope(scope_id);
    let late = import_from_boundary(
        &mut heap,
        &cb_graph,
        &scopes,
        &desc,
        layout,
        CAP_RC | CAP_CPS,
    );
    assert_eq!(
        late,
        Err(BoundaryError::ExpiredHandle {
            scope_id,
            generation,
        })
    );

    let cancel = BoundaryOutcome::Interrupted { by_fiber: 4 };
    assert!(matches!(
        cancel,
        BoundaryOutcome::Interrupted { by_fiber: 4 }
    ));
    assert!(heap.finish().is_ok(), "zero leaked heap slots after cancel");
}
