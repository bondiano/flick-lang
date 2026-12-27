//! 4-condition matrix & end-to-end verification tests for VM-guided AOT profiles (`#2565`):
//!
//! 1. **No profile** (deterministic baseline).
//! 2. **Matching profile** (prioritized specialization under a fixed budget, `!prof`
//!    `function_entry_count` & `branch_weights`, `hot`/`cold` placement, DWARF + `!prof`
//!    coexistence, byte-identical reproducibility).
//! 3. **Deliberately stale profile** (edited body hash / added case / corrupt CBOR ->
//!    rejected cleanly, falls back to ordinary heuristic, unchanged semantics).
//! 4. **Reversed branch distribution** (opposite branch & ADT case taken at runtime ->
//!    identical results, effect order, and abort/cancellation behavior).

use std::collections::BTreeMap;
use std::{env, fs, process};

use flick_backend::{
    Backend, BackendId, BackendPin, BuildRequest, Environment, Input, InputKind, InputRef, Inputs,
    Mode, OptionValue, Profile, Severity, TargetRequest, Toolchain,
};
use flick_ir::vm_profile::ProfileDiagnosticKind;

use super::ir_writer::SourceIndex;
use super::pgo::CodegenProfile;
use super::target::TargetProfile;
use super::tests_fixtures::{app, fun_ty, global, int_lit, int_ty, value_item};
use super::tests_vm_profile_fixtures::{
    build_matrix_program, build_profile_for_program, compile_and_run_native_harness,
};
use super::{EmitOptions, emit_with_templates_and_profile};
use crate::component::Native;

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "verifies all 4 matrix conditions, reproducibility, and native execution in one table"
)]
fn four_condition_matrix_and_reproducibility_hold_end_to_end() {
    let base_prog = build_matrix_program(false, false);
    let roots = vec![
        ("Matrix".into(), "branch_work".into()),
        ("Matrix".into(), "cold_helper".into()),
        ("Matrix".into(), "effect_eval".into()),
        ("Matrix".into(), "budget_mix".into()),
        ("Matrix".into(), "hot_poly_caller".into()),
        ("Matrix".into(), "cold_poly_caller".into()),
    ];
    let sources = SourceIndex::new(&[("matrix.fl".into(), String::new())]);
    let opts_dbg = EmitOptions::new(true, true);

    // Condition 1: No profile (baseline) + reproducibility check.
    let c1_a = emit_with_templates_and_profile(
        &base_prog,
        None,
        None,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &sources,
        opts_dbg,
    )
    .expect("c1a");
    let c1_b = emit_with_templates_and_profile(
        &base_prog,
        None,
        None,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &sources,
        opts_dbg,
    )
    .expect("c1b");
    assert_eq!(
        c1_a.llvm_ir, c1_b.llvm_ir,
        "baseline IR must be byte-identical"
    );
    assert!(!c1_a.llvm_ir.contains("!prof"));
    assert!(!c1_a.llvm_ir.contains(" hot "));

    // Condition 2: Matching profile (train favors flag < 1 / Fast arm 9999:1).
    let matching_prof = build_profile_for_program(&base_prog, 9_999, 1);
    let matching_cbor = matching_prof.to_cbor().expect("cbor");
    let cg_matching = CodegenProfile::from_cbor(&matching_cbor, &base_prog);
    assert!(cg_matching.has_usable_entries());
    assert_eq!(cg_matching.validated().stale_count(), 0);

    let c2_a = emit_with_templates_and_profile(
        &base_prog,
        None,
        None,
        Some(&cg_matching),
        &roots,
        TargetProfile::linux_x86_64(),
        &sources,
        opts_dbg,
    )
    .expect("c2a");
    let c2_b = emit_with_templates_and_profile(
        &base_prog,
        None,
        None,
        Some(&cg_matching),
        &roots,
        TargetProfile::linux_x86_64(),
        &sources,
        opts_dbg,
    )
    .expect("c2b");
    assert_eq!(
        c2_a.llvm_ir, c2_b.llvm_ir,
        "VM-profiled IR must be byte-identical on repeated builds"
    );
    assert!(
        c2_a.llvm_ir
            .contains("!\"function_entry_count\", i64 10000")
    );
    assert!(
        c2_a.llvm_ir
            .contains("!\"branch_weights\", i32 9999, i32 1")
    );
    assert!(c2_a.llvm_ir.contains(" hot nounwind !prof !"));
    assert!(c2_a.llvm_ir.contains(" cold nounwind"));
    assert!(
        c2_a.llvm_ir.contains("!llvm.dbg.cu = !{"),
        "DWARF metadata must coexist cleanly with !prof metadata"
    );

    // Condition 3: Deliberately stale profile (edited branch_work body + extra ADT case).
    let edited_prog = build_matrix_program(true, true);
    let cg_stale = CodegenProfile::from_cbor(&matching_cbor, &edited_prog);
    assert!(
        cg_stale.validated().stale_count() >= 2,
        "edited branch_work and classify must be rejected as StaleBodyHash"
    );
    assert_eq!(
        cg_stale.entry_count(&("Matrix".into(), "branch_work".into())),
        None,
        "stale branch_work must fall back to ordinary heuristic"
    );
    let c3 = emit_with_templates_and_profile(
        &edited_prog,
        None,
        None,
        Some(&cg_stale),
        &roots,
        TargetProfile::linux_x86_64(),
        &sources,
        opts_dbg,
    )
    .expect("c3");
    let c3_baseline = emit_with_templates_and_profile(
        &edited_prog,
        None,
        None,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &sources,
        opts_dbg,
    )
    .expect("c3 baseline");

    // Corrupt CBOR falls back to byte-identical baseline IR.
    let cg_corrupt = CodegenProfile::from_cbor(b"\xff\x00not-cbor", &base_prog);
    assert_eq!(
        cg_corrupt
            .validated()
            .count_kind(ProfileDiagnosticKind::CorruptPayload),
        1
    );
    let emitted_corrupt = emit_with_templates_and_profile(
        &base_prog,
        None,
        None,
        Some(&cg_corrupt),
        &roots,
        TargetProfile::linux_x86_64(),
        &sources,
        opts_dbg,
    )
    .expect("corrupt fallback");
    assert_eq!(
        emitted_corrupt.llvm_ir, c1_a.llvm_ir,
        "corrupt profile must fall back identically to baseline"
    );

    // Condition 4: Reversed branch distribution (profile favors Slow 1:9999 while eval runs both).
    let reversed_prof = build_profile_for_program(&base_prog, 1, 9_999);
    let reversed_cbor = reversed_prof.to_cbor().expect("rev cbor");
    let cg_reversed = CodegenProfile::from_cbor(&reversed_cbor, &base_prog);
    let c4 = emit_with_templates_and_profile(
        &base_prog,
        None,
        None,
        Some(&cg_reversed),
        &roots,
        TargetProfile::linux_x86_64(),
        &sources,
        opts_dbg,
    )
    .expect("c4");
    assert!(c4.llvm_ir.contains("!\"branch_weights\", i32 1, i32 9999"));

    // Independent evaluation inputs exercising Fast, Slow, cold helper,
    // normal effect completion, AND effect abort/cancellation.
    let c_driver = r#"
#include <stdio.h>
#include <stdint.h>
extern int32_t branch_work(int32_t, int32_t);
extern int32_t cold_helper(int32_t);
extern int32_t effect_eval(int32_t, int32_t);
extern int32_t budget_mix(int32_t);
int main(void) {
  int32_t r1 = branch_work(10, 0);
  int32_t r2 = branch_work(10, 2);
  int32_t r3 = cold_helper(4);
  int32_t r4 = effect_eval(7, 0);
  int32_t r5 = effect_eval(7, 1);
  int32_t r6 = budget_mix(40);
  printf("%d,%d,%d,%d,%d,%d\n", r1, r2, r3, r4, r5, r6);
  return 0;
}
"#;
    let tmp = env::temp_dir().join(format!("flick-vmprof-matrix-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("tmp");
    if let Some(out1) = compile_and_run_native_harness(&tmp, "c1_none", &c1_a, c_driver) {
        let out2 =
            compile_and_run_native_harness(&tmp, "c2_match", &c2_a, c_driver).expect("c2 run");
        let out4 = compile_and_run_native_harness(&tmp, "c4_rev", &c4, c_driver).expect("c4 run");
        assert_eq!(out1, "21,35,31,18,907,42");
        assert_eq!(out2, out1, "matching profile must preserve exact semantics");
        assert_eq!(
            out4, out1,
            "reversed branch distribution must preserve exact results & abort semantics"
        );

        let out3 = compile_and_run_native_harness(&tmp, "c3_stale", &c3, c_driver).expect("c3 run");
        let out3_base = compile_and_run_native_harness(&tmp, "c3_base", &c3_baseline, c_driver)
            .expect("c3 base run");
        assert_eq!(out3, "22,35,31,19,907,42");
        assert_eq!(
            out3, out3_base,
            "stale profile must match edited baseline semantics identically"
        );
    }
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn fixed_budget_specialization_prioritizes_hot_callee_and_runs_cold_fallback_natively() {
    let prog = build_matrix_program(false, false);
    // Deliberately list `cold_poly_caller` BEFORE `hot_poly_caller` in roots.
    let roots = vec![
        ("Matrix".into(), "cold_poly_caller".into()),
        ("Matrix".into(), "hot_poly_caller".into()),
    ];
    let sources = SourceIndex::new(&[("matrix.fl".into(), String::new())]);
    let vm_prof = build_profile_for_program(&prog, 9_999, 1);
    let cbor = vm_prof.to_cbor().expect("cbor");
    let cg_prof = CodegenProfile::from_cbor(&cbor, &prog);

    // Budget = 3 instances total: 2 roots + 1 specialized slot for `poly_id`.
    let opts = EmitOptions::new(false, true).with_max_specialize_instances(Some(3));
    let emitted = emit_with_templates_and_profile(
        &prog,
        None,
        None,
        Some(&cg_prof),
        &roots,
        TargetProfile::linux_x86_64(),
        &sources,
        opts,
    )
    .expect("budgeted emit with profile");

    assert!(
        emitted
            .llvm_ir
            .contains("define internal i32 @flick_fn_Matrix_2e_poly_id"),
        "hot Int specialization of poly_id should stay unboxed i32:\n{}",
        emitted.llvm_ir
    );
    assert!(
        emitted
            .llvm_ir
            .contains("define internal ptr @flick_fn_Matrix_2e_poly_id_24_boxed"),
        "cold String call of poly_id should fall back cleanly to boxed ptr fallback:\n{}",
        emitted.llvm_ir
    );

    let c_driver = r#"
#include <stdio.h>
#include <stdint.h>
extern int32_t hot_poly_caller(int32_t);
extern int32_t cold_poly_caller(int32_t);
int main(void) {
  printf("%d,%d\n", hot_poly_caller(123), cold_poly_caller(0));
  return 0;
}
"#;
    let tmp = env::temp_dir().join(format!("flick-vmprof-budget-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("tmp");
    if let Some(out) = compile_and_run_native_harness(&tmp, "budget", &emitted, c_driver) {
        assert_eq!(out, "123,4");
    }
    let _ = fs::remove_dir_all(&tmp);
}

struct MemInputs(BTreeMap<String, Vec<u8>>);

impl Inputs for MemInputs {
    fn read(&mut self, id: &str) -> Result<Vec<u8>, flick_backend::InputError> {
        self.0
            .get(id)
            .cloned()
            .ok_or(flick_backend::InputError::Undeclared)
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "verifies component-level vm-profile, corrupt fallback, and content-addressed pgo-profile wiring"
)]
fn component_wires_vm_profile_and_content_addressed_pgo_profile_distinctly() {
    let prog = build_matrix_program(false, false);
    let vm_prof = build_profile_for_program(&prog, 500, 5);
    let cbor = vm_prof.to_cbor().expect("cbor");

    let mut req = BuildRequest {
        backend: BackendPin {
            identity: BackendId {
                id: "flick/native".into(),
                version: "0.5.0".into(),
            },
            sha256: "0".repeat(64),
        },
        target: TargetRequest {
            backend_api: "0.1.0".into(),
            ir_version: flick_ir::VERSION.into(),
            language_version: "0.5.0".into(),
            runtime_abis: Vec::new(),
            environment: Environment {
                backend: "native".into(),
                platform: "linux-x86_64".into(),
            },
            tags: vec!["native".into()],
            host_package: None,
            profile: Profile::Release,
            mode: Mode::WholeProgram,
            required_capabilities: Vec::new(),
            options: vec![
                OptionValue {
                    key: "option.vm-profile".into(),
                    value: "profiles/train.vmprof".into(),
                },
                OptionValue {
                    key: "option.pgo-profile".into(),
                    value: "profiles/native.profdata".into(),
                },
            ],
        },
        program: prog.to_cbor(),
        module_root: None,
        modules: Vec::new(),
        sources: Vec::new(),
        inputs: vec![
            Input {
                id: "resource/vm-profile/profiles/train.vmprof".into(),
                kind: InputKind::Resource,
                sha256: flick_backend::sha256(&cbor),
                size: u64::try_from(cbor.len()).expect("len"),
            },
            Input {
                id: "resource/pgo-profile/profiles/native.profdata".into(),
                kind: InputKind::Resource,
                sha256: flick_backend::sha256(b"dummy-profdata"),
                size: 14,
            },
        ],
        projections: Vec::new(),
        package_targets: Vec::new(),
        root_handlers: Vec::new(),
        foreign: Vec::new(),
        inline_foreign: Vec::new(),
        entries: vec![flick_backend::Entry {
            name: "main".into(),
            symbol: flick_backend::Symbol {
                module: "Matrix".into(),
                name: "branch_work".into(),
            },
            runner: None,
        }],
        exports: Vec::new(),
        headers: None,
        test_roots: Vec::new(),
        toolchains: ["opt", "llc", "clang"]
            .into_iter()
            .map(|id| Toolchain {
                id: id.into(),
                version: "21.1.8".into(),
                sha256: "0".repeat(64),
            })
            .collect(),
        runtime_dependencies: Vec::new(),
        declared_dependencies: None,
    };

    let mut map = BTreeMap::new();
    map.insert("resource/vm-profile/profiles/train.vmprof".into(), cbor);
    map.insert(
        "resource/pgo-profile/profiles/native.profdata".into(),
        b"dummy-profdata".to_vec(),
    );
    let mut mem = MemInputs(map);

    let res = Native.generate(&req, &mut mem).expect("native generate");
    let exports_art = res
        .artifacts
        .iter()
        .find(|a| a.id == "exports")
        .expect("exports");
    let exports_json: serde_json::Value =
        serde_json::from_slice(&exports_art.bytes).expect("exports json");
    assert_eq!(
        exports_json["vm_profile"]["has_usable_entries"],
        serde_json::Value::Bool(true)
    );
    assert_eq!(
        exports_json["build_policy"]["vm_profile"],
        serde_json::json!("profiles/train.vmprof")
    );
    assert_eq!(
        exports_json["build_policy"]["pgo_profile"],
        serde_json::json!("profiles/native.profdata")
    );
    assert!(res.diagnostics.is_empty());

    // Corrupt VM profile emits Severity::Note fallback diagnostic without failing.
    req.inputs[0].sha256 = flick_backend::sha256(b"corrupt");
    req.inputs[0].size = 7;
    let mut bad_map = BTreeMap::new();
    bad_map.insert(
        "resource/vm-profile/profiles/train.vmprof".into(),
        b"corrupt".to_vec(),
    );
    bad_map.insert(
        "resource/pgo-profile/profiles/native.profdata".into(),
        b"dummy-profdata".to_vec(),
    );
    let mut bad_mem = MemInputs(bad_map);
    let res_bad = Native
        .generate(&req, &mut bad_mem)
        .expect("corrupt vm-profile must fall back cleanly");
    assert!(
        res_bad
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Note && d.message.contains("CorruptPayload"))
    );

    // Verify `--pgo-profile` content-addressed InputRef::Source wiring when `main` exists.
    let mut main_prog = prog;
    let main_ty = fun_ty(&[], int_ty());
    main_prog.modules[0].items.push(value_item(
        "main",
        main_ty,
        app(
            app(
                global(
                    "Matrix",
                    "branch_work",
                    fun_ty(&[int_ty(), int_ty()], int_ty()),
                ),
                int_lit(1),
                fun_ty(&[int_ty()], int_ty()),
            ),
            int_lit(0),
            int_ty(),
        ),
    ));
    req.program = main_prog.to_cbor();
    req.entries[0].symbol.name = "main".into();
    let mut map2 = BTreeMap::new();
    map2.insert(
        "resource/vm-profile/profiles/train.vmprof".into(),
        vm_prof.to_cbor().expect("cbor"),
    );
    map2.insert(
        "resource/pgo-profile/profiles/native.profdata".into(),
        b"dummy-profdata".to_vec(),
    );
    let mut mem2 = MemInputs(map2);
    let res_main = Native.generate(&req, &mut mem2).expect("native main");
    let link_step = res_main
        .steps
        .iter()
        .find(|s| s.id == "native-link")
        .expect("native-link step");
    assert!(link_step.inputs.contains(&InputRef::Source(
        "resource/pgo-profile/profiles/native.profdata".into()
    )));
    assert!(link_step.arguments.iter().any(|a| {
        a == "-fprofile-instr-use=.flick-inputs/resource/pgo-profile/profiles/native.profdata"
    }));
}
