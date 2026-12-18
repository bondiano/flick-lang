//! Unit tests for Quickbin runtime stamp verification and payload round-trips.

use flick_core::ir::Lit;
use flick_core::ir::memory::{
    Block, Exit, Function, Global, Instruction, Name, Operation, Program,
};

use super::*;
use crate::image::build_static_image;
use crate::runtime::Runtime;
use crate::sandbox::Capability;

fn sample_image_bytes() -> Vec<u8> {
    let mut program = Program::default();
    program.functions.insert(
        0,
        Function {
            params: Vec::new(),
            body: Block {
                instructions: vec![Instruction::Let {
                    binding: 0,
                    value: Operation::Literal(Lit::Unit),
                }],
                exit: Exit::Return(0),
            },
        },
    );
    let entry = Name::new("App.Main", "main");
    program.globals.push(Global {
        name: entry.clone(),
        initializer: 0,
    });
    let img = build_static_image(program, Vec::new(), Some(entry), None).expect("static image");
    img.encode().expect("encode image")
}

fn fake_runtime_bytes() -> Vec<u8> {
    let mut rt = b"FAKE_ELF_HEADER_".to_vec();
    rt.extend_from_slice(&build_runtime_stamp());
    rt.extend_from_slice(b"_TRAILING_CODE");
    rt
}

#[test]
fn const_hashes_match_runtime_sha2() {
    assert_eq!(const_compiler_hash(), compiler_hash());
    assert_eq!(const_memory_ir_hash(), memory_ir_hash());
    let rt = fake_runtime_bytes();
    verify_runtime_binary_stamp(&rt).expect("stamp matches");
}

#[test]
fn quickbin_round_trip_preserves_image_tier_and_sandbox() {
    let rt = fake_runtime_bytes();
    assert!(
        read_quickbin_from_bytes(&rt)
            .expect("plain runtime")
            .is_none()
    );

    let image_bytes = sample_image_bytes();
    let sandbox = SandboxConfig::untrusted()
        .allow(Capability::Env)
        .allow(Capability::Graphics)
        .allow(Capability::Window)
        .allow(Capability::Input)
        .with_fuel(50_000)
        .with_heap_bytes(1024 * 1024)
        .with_wall_time_ms(2_500)
        .with_max_stack_depth(128);
    for tier in [
        VmExecTier::Reference,
        VmExecTier::Engine,
        VmExecTier::EngineNative,
    ] {
        let packed = pack_quickbin(&rt, &image_bytes, tier, &sandbox).expect("pack quickbin");
        assert!(has_quickbin_trailer(&packed));

        let loaded = read_quickbin_from_bytes(&packed)
            .expect("decode quickbin")
            .expect("trailer present");
        assert_eq!(loaded.tier, tier);
        assert_eq!(loaded.sandbox, sandbox);
        assert_eq!(loaded.image.entry(), Some(&Name::new("App.Main", "main")));
    }
}

#[test]
fn quickbin_reports_compiler_and_ir_hash_mismatches() {
    let rt = fake_runtime_bytes();
    let image_bytes = sample_image_bytes();
    let mut packed = pack_quickbin(
        &rt,
        &image_bytes,
        VmExecTier::default_tier(),
        &SandboxConfig::unrestricted(),
    )
    .expect("pack quickbin");

    let trailer_start = packed.len() - QUICKBIN_TRAILER_BYTES;
    packed[trailer_start + 64] ^= 0xff;
    let err = read_quickbin_from_bytes(&packed).expect_err("compiler hash mismatch");
    assert!(matches!(err, ImageError::CompilerHashMismatch { .. }));

    let mut bad_rt = b"ELF_".to_vec();
    let mut wrong_compiler = compiler_hash();
    wrong_compiler[0] ^= 0x55;
    bad_rt.extend_from_slice(&build_runtime_stamp_with_hashes(
        wrong_compiler,
        memory_ir_hash(),
    ));
    let stamp_err = verify_runtime_binary_stamp(&bad_rt).expect_err("runtime stamp mismatch");
    assert_eq!(
        stamp_err,
        ImageError::CompilerHashMismatch {
            expected: compiler_hash(),
            found: wrong_compiler,
        }
    );
}

#[test]
fn quickbin_tiers_keep_the_encoding_from_before_the_rename() {
    for (tier, written) in [
        (VmExecTier::Reference, "Tier0"),
        (VmExecTier::Engine, "Tier1"),
        (VmExecTier::EngineNative, "Tier2"),
    ] {
        let (mut new, mut old) = (Vec::new(), Vec::new());
        ciborium::into_writer(&tier, &mut new).expect("encode tier");
        ciborium::into_writer(&written, &mut old).expect("encode name");
        assert_eq!(new, old, "{tier:?}");
        let decoded: VmExecTier = ciborium::from_reader(old.as_slice()).expect("decode tier");
        assert_eq!(decoded, tier);
    }
}

#[test]
fn runtime_identity_rejects_bad_platform_or_conflicting_stamps() {
    let rt = fake_runtime_bytes();
    assert_eq!(
        runtime_from_binary(&rt).expect("identity"),
        Runtime::compiled()
    );
    let mut stamp = build_runtime_stamp();
    stamp[114] ^= 1;
    runtime_from_binary(&stamp).expect_err("tampered high service byte");
    stamp[114] ^= 1;
    stamp[80] ^= 0x80;
    assert!(
        runtime_from_binary(&stamp)
            .expect_err("wrong platform")
            .to_string()
            .contains("platform")
    );
    let mut conflicting = rt;
    conflicting.extend_from_slice(&stamp);
    assert!(runtime_from_binary(&conflicting).is_err());
}

#[test]
fn quickbin_rejects_unknown_capability_bits_and_old_runtime_stamps() {
    let mut meta = QuickbinMeta::from_policy(VmExecTier::Reference, &SandboxConfig::untrusted())
        .expect("pure metadata");
    meta.capability_bits = 1 << 11;
    assert!(
        meta.into_policy()
            .expect_err("unknown capability")
            .to_string()
            .contains("bitmask")
    );
    let mut legacy = build_runtime_stamp();
    legacy[15] = b'2';
    runtime_from_binary(&legacy).expect_err("legacy stamp");
}
