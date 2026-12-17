//! A rejected attach request must not change code, metadata or grants.
use flick_core::ir::memory::{HostServiceIntrinsic, Instruction, Intrinsic, Name, Operation};
use flick_core::types::Type;
use serde_json::json;

use crate::image::{compiler_hash, memory_ir_hash};
use crate::runtime::{Distribution, Runtime};
use crate::sandbox::{CapabilitySet, SandboxConfig};
use crate::session::{EvalOutcome, VmSession};

use super::tests::{RecordingSink, make_env_program, make_int_program};
use super::wire::{AttachHotSwapRequest, AttachSwapPayload, encode_cbor_b64, hash_to_hex};

#[test]
fn attach_cannot_expand_services_or_grants_on_a_client_session() {
    let mut session = VmSession::new();
    session.set_runtime(Runtime::select(Distribution::Client).expect("client"));
    let entry = Name::new("App", "answer");
    session.load_program(&make_int_program("App", "answer", 42));

    let mut incoming = make_env_program("App", "answer");
    let body = &mut incoming.functions.get_mut(&0).expect("initializer").body;
    body.instructions[1] = Instruction::Let {
        binding: 1,
        value: Operation::Intrinsic {
            kind: Intrinsic::HostService(HostServiceIntrinsic::HttpClose),
            args: vec![0],
        },
    };
    let mut swap = AttachSwapPayload {
        incoming,
        targets: vec![(entry.clone(), Some(Type::con("Prelude", "Int")), None)],
        updated_interfaces: Vec::new(),
        eager_initialize: true,
    };
    let mut request = AttachHotSwapRequest {
        compiler_hash: hash_to_hex(&compiler_hash()),
        memory_ir_hash: hash_to_hex(&memory_ir_hash()),
        swap_b64: Some(encode_cbor_b64(&swap).expect("cbor")),
        migration_b64: None,
        commit_interface_b64: None,
        alias_global: None,
    };
    let apply = |session: &mut VmSession, request: &AttachHotSwapRequest| {
        super::handler_swap::handle_hot_swap(
            session,
            &json!(request),
            &SandboxConfig::unrestricted(),
            &RecordingSink::default(),
        )
    };
    let (_, error) =
        apply(&mut session, &request).expect_err("attach must respect client service selection");
    assert!(
        error.contains("http-listener") && error.contains("client"),
        "{error}"
    );
    assert!(session.binding_scheme(&entry).is_none());
    // A malformed interface must not commit an otherwise valid replacement.
    swap.incoming = make_int_program("App", "answer", 7);
    request.swap_b64 = Some(encode_cbor_b64(&swap).expect("cbor"));
    request.commit_interface_b64 = Some("!".to_owned());
    assert!(apply(&mut session, &request).is_err());
    assert!(session.binding_scheme(&entry).is_none());
    request.commit_interface_b64 = None;
    let alias = Name::new("Next", "answer");
    request.alias_global = Some((
        encode_cbor_b64(&make_int_program("Next", "answer", 0)).expect("cbor"),
        Name::new("Missing", "source"),
        alias.clone(),
        None,
    ));
    assert!(apply(&mut session, &request).is_err());
    request.swap_b64 = None;
    assert!(apply(&mut session, &request).is_err());
    assert!(!session.has_global(&alias));
    assert!(matches!(
        session.eval_existing_on_tier(session.tier(), &entry),
        EvalOutcome::Value { rendered, .. } if rendered == "42"
    ));
    session.set_capabilities(CapabilitySet::pure());
    let grants = super::handler_swap::with_attach_sandbox(
        &mut session,
        &SandboxConfig::unrestricted(),
        |s| s.capabilities(),
    );
    assert_eq!(grants, CapabilitySet::pure());
    request.alias_global = Some((
        encode_cbor_b64(&make_env_program("Next", "answer")).expect("cbor"),
        entry,
        alias.clone(),
        None,
    ));
    let (_, error) = apply(&mut session, &request).expect_err("alias must respect session grants");
    assert!(error.contains("env"), "{error}");
    assert!(!session.has_global(&alias));
    session.shutdown().expect("clean shutdown");
}
