//! Integration tests for opt-in VM profile recording (`#2565`, `flick.vm-profile` v1).
//!
//! Verifies:
//! 1. Call counts, branch taken/not-taken counts, indirect closure targets,
//!    ADT case counts, allocation counts, suspension counts, and collection size
//!    buckets (`0`, `1..=8`, `9..=64`, `65..=512`, `513+`).
//! 2. Byte-identical deterministic CBOR output across repeated runs and strict
//!    privacy (zero raw application string values or private filesystem paths).
//! 3. Native-region/loop bypass coverage gaps recorded when `NativeAccel::Enabled`
//!    vs zero gaps under `NativeAccel::Disabled`.
//! 4. Identical execution outcomes between unprofiled and profile-recording runs.

use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program as MemoryProgram};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_ir::Program as IrProgram;
use flick_ir::vm_profile::{
    FunctionProfileEntry, ProfileDiagnosticKind, VmProfile, collect_modules_sites,
    compute_modules_body_hashes,
};
use flick_vm::engine::native::is_native_regions_enabled;
use flick_vm::engine::{
    self, NativeAccel, ProfileRecordConfig, execute_main_program_recording_profile,
};
use flick_vm::reference::{Heap, HostMode, ProgramOutcome};
use flick_vm::session::render_value;

struct SingleFileHost<'a> {
    src: &'a str,
}

impl project::Host for SingleFileHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/Main.fl") {
            Ok(self.src.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        None
    }
}

struct CompiledFixture {
    ir_program: IrProgram,
    mem_program: MemoryProgram,
    config: ProfileRecordConfig,
}

fn compile_fixture(src: &str, module_name: &str, label: &str) -> CompiledFixture {
    let host = SingleFileHost { src };
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(&host, &mut sources, None, &[PathBuf::from("/Main.fl")]);
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
    let ir_modules: Vec<_> = comp.modules.iter().map(|m| (*m.ir).clone()).collect();
    let ir_body_hashes = compute_modules_body_hashes(ir_modules.iter());
    let ir_sites = collect_modules_sites(ir_modules.iter());
    let ir_program = IrProgram {
        ir_version: flick_ir::VERSION.to_owned(),
        compiler: env!("CARGO_PKG_VERSION").to_owned(),
        lang: Vec::new(),
        files: Vec::new(),
        modules: ir_modules,
    };

    let entry = Name::new(module_name, "main");
    let modules: Vec<_> = comp
        .modules
        .iter()
        .map(|m| (*m.ir).clone())
        .chain(build::builtin_modules().iter().cloned())
        .collect();
    let decls: Vec<_> = comp
        .modules
        .iter()
        .map(|m| m.declarations.as_ref())
        .chain(build::builtin_declarations().iter().map(AsRef::as_ref))
        .collect();
    let mem_program =
        perceus::lower_roots_with_declarations(modules.iter(), decls, &[&entry]).expect("lower");

    let mut config = ProfileRecordConfig::for_entry(&entry);
    label.clone_into(&mut config.provenance_label);
    config.ir_body_hashes = ir_body_hashes;
    config.ir_sites = ir_sites;

    CompiledFixture {
        ir_program,
        mem_program,
        config,
    }
}

fn render_outcome(heap: &mut Heap, outcome: ProgramOutcome) -> String {
    let text = match outcome {
        ProgramOutcome::Returned(val) => {
            let s = render_value(heap, &val).expect("render");
            heap.drop_value(val).expect("drop");
            s
        }
        other => {
            let s = format!("{other:?}");
            let _ = other.release(heap);
            s
        }
    };
    heap.finish().expect("heap clean");
    text
}

fn entry_for<'a>(
    profile: &'a VmProfile,
    module: &str,
    name: &str,
) -> Option<&'a FunctionProfileEntry> {
    profile
        .entries
        .iter()
        .find(|e| e.identity.module == module && e.identity.name == name)
}

const RICH_WORKLOAD_SRC: &str = r#"
module ProfileDemo exposing (main)

import List
import String

type Op =
  | Fast Int
  | Slow Int Int
  | Zero

effect Tick =
  control step : Int ->{} Int

classify : Op -> Int
let classify op =
  match op with
  | Fast n -> n + 1
  | Slow a b -> a + b
  | Zero -> 0

apply_fn : (Int -> Int) -> Int -> Int
let apply_fn f x = f x

inc : Int -> Int
let inc x = x * 2 + 1

dec : Int -> Int
let dec x = x * 2 - 1

hot_branch : Int -> Int
let hot_branch x =
  if x < 90 then x + 1 else x * 2

work : Int -> Int
let work n =
  let secret = "SUPER_SECRET_USER_PAYLOAD_XYZ_999"
  let mut i = 0
  let mut acc = 0
  let xs = [1, 2, 3, 4]
  let med = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  let empty = []
  while i < n do
    let op = if i < 85 then Fast i else Slow i 2
    acc = acc + classify op + hot_branch i
    acc = acc + apply_fn inc i + List.length xs + List.length med + List.length empty + String.length secret
    i = i + 1
  acc

with_effect : Int -> Int
let with_effect n =
  try
    let mut i = 0
    let mut s = 0
    while i < n do
      s = s + Tick.step i
      i = i + 1
    s
  with
  | Tick.step x -> resume (x + 1)

main : Unit -> Int
let main () =
  work 100 + with_effect 5 + apply_fn dec 10
"#;

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end verification of all 7 VM profile counter categories, privacy, and determinism"
)]
fn records_all_counters_deterministically_and_preserves_privacy_and_semantics() {
    let fixture = compile_fixture(
        RICH_WORKLOAD_SRC,
        "ProfileDemo",
        "bench /home/private/secret/train.fl",
    );
    let entry = Name::new("ProfileDemo", "main");

    // 1. Baseline unprofiled execution result.
    let mut base_heap = Heap::new();
    let base_report = engine::execute_main_program_outcome(
        &mut base_heap,
        &fixture.mem_program,
        &entry,
        u64::MAX,
    )
    .expect("baseline engine run");
    let base_val = render_outcome(&mut base_heap, base_report.outcome);

    // 2. Two independent recorded runs with identical inputs must match byte-for-byte.
    let mut h1 = Heap::new();
    let (rep1, prof1) = execute_main_program_recording_profile(
        &mut h1,
        &fixture.mem_program,
        &entry,
        u64::MAX,
        HostMode::Deterministic,
        Vec::new(),
        None,
        NativeAccel::Disabled,
        &fixture.config,
    )
    .expect("recorded run 1");
    let val1 = render_outcome(&mut h1, rep1.outcome);
    assert_eq!(
        val1, base_val,
        "profile recording must not alter execution result"
    );

    let mut h2 = Heap::new();
    let (rep2, prof2) = execute_main_program_recording_profile(
        &mut h2,
        &fixture.mem_program,
        &entry,
        u64::MAX,
        HostMode::Deterministic,
        Vec::new(),
        None,
        NativeAccel::Disabled,
        &fixture.config,
    )
    .expect("recorded run 2");
    let val2 = render_outcome(&mut h2, rep2.outcome);
    assert_eq!(val2, base_val);

    let cbor1 = prof1.to_cbor().expect("cbor1");
    let cbor2 = prof2.to_cbor().expect("cbor2");
    assert_eq!(
        cbor1, cbor2,
        "identical VM runs must produce byte-identical CBOR profiles"
    );
    assert_eq!(
        prof1.canonical_digest_sha256(),
        prof2.canonical_digest_sha256()
    );

    // 3. Privacy check: neither raw application string payloads nor private paths appear.
    let json = prof1.to_json_pretty().expect("json");
    assert!(
        !json.contains("SUPER_SECRET_USER_PAYLOAD"),
        "profile leaked raw application string payload:\n{json}"
    );
    assert!(
        !json.contains("/home/private/"),
        "profile leaked private filesystem path:\n{json}"
    );
    assert!(
        !cbor1
            .windows(b"SUPER_SECRET".len())
            .any(|w| w == b"SUPER_SECRET"),
        "CBOR payload leaked raw application string"
    );

    // 4. Validate CBOR profile against pre-VM-rewrite typed IR Program.
    let validated = VmProfile::validate_cbor_against_program(&cbor1, &fixture.ir_program);
    assert!(
        validated.matched_count() > 0,
        "recorded profile should validate against typed IR: {:?}",
        validated.diagnostics
    );
    assert_eq!(
        validated.stale_count(),
        0,
        "no entries should be stale against unchanged IR: {:?}",
        validated.diagnostics
    );
    assert_eq!(
        validated.count_kind(ProfileDiagnosticKind::IncompatibleSchema),
        0
    );

    // 5. Inspect all counter categories.
    let hot = entry_for(&prof1, "ProfileDemo", "hot_branch").expect("hot_branch recorded");
    assert_eq!(hot.counts.call_count, 100);
    let hot_b = hot
        .counts
        .branch_counts
        .get(&0)
        .expect("hot_branch site 0 recorded");
    assert_eq!(hot_b.taken, 90, "x < 90 taken 90 times");
    assert_eq!(hot_b.not_taken, 10, "x < 90 not taken 10 times");

    let classify = entry_for(&prof1, "ProfileDemo", "classify").expect("classify recorded");
    assert_eq!(classify.counts.call_count, 100);
    let adt_cases = classify
        .counts
        .adt_case_counts
        .values()
        .next()
        .expect("classify ADT case counts recorded");
    let total_cases: u64 = adt_cases.values().sum();
    assert_eq!(total_cases, 100, "all 100 ADT matches counted");
    assert!(
        adt_cases.values().any(|&c| c == 85),
        "Fast arm matched 85 times: {adt_cases:?}"
    );
    assert!(
        adt_cases.values().any(|&c| c == 15),
        "Slow arm matched 15 times: {adt_cases:?}"
    );

    let apply = entry_for(&prof1, "ProfileDemo", "apply_fn").expect("apply_fn recorded");
    assert_eq!(apply.counts.call_count, 101);
    let targets = apply
        .counts
        .closure_targets
        .values()
        .next()
        .expect("indirect closure targets recorded");
    assert_eq!(targets.get("ProfileDemo.inc").copied(), Some(100));
    assert_eq!(targets.get("ProfileDemo.dec").copied(), Some(1));

    let work = entry_for(&prof1, "ProfileDemo", "work").expect("work recorded");
    assert!(
        work.counts.alloc_count >= 100,
        "heap allocations recorded: {}",
        work.counts.alloc_count
    );
    assert!(
        work.counts.collection_size_buckets[0] >= 100,
        "empty list bucket [0] recorded: {:?}",
        work.counts.collection_size_buckets
    );
    assert!(
        work.counts.collection_size_buckets[1] >= 100,
        "small list bucket [1..=8] recorded: {:?}",
        work.counts.collection_size_buckets
    );
    assert!(
        work.counts.collection_size_buckets[2] >= 100,
        "medium collection bucket [9..=64] recorded: {:?}",
        work.counts.collection_size_buckets
    );
    let str_len = entry_for(&prof1, "String", "length").expect("String.length recorded");
    assert!(
        str_len.counts.collection_size_buckets[2] >= 100,
        "String.length recorded medium string bucket [9..=64]: {:?}",
        str_len.counts.collection_size_buckets
    );

    let eff = entry_for(&prof1, "ProfileDemo", "with_effect").expect("with_effect recorded");
    assert_eq!(eff.counts.suspend_count, 5, "5 effect performs counted");

    assert_eq!(prof1.header.coverage_gaps.total_native_region_entries, 0);
    assert!(prof1.header.coverage_gaps.bypassed_functions.is_empty());
    assert!(prof1.header.coverage_gaps.total_interpreted_dispatches > 0);

    // Roundtrip CBOR -> VmProfile preserves exact equality.
    let decoded = VmProfile::from_cbor(&cbor1).expect("decode cbor");
    assert_eq!(decoded, prof1);
}

const LOOP_BYPASS_SRC: &str = r"
module LoopBypass exposing (main)

sum_loop : Int -> Int
let sum_loop n =
  let mut i = 0
  let mut acc = 0
  while i < n do
    acc = acc + i
    i = i + 1
  acc

main : () -> Int
let main () = sum_loop 500
";

#[test]
fn native_accel_records_coverage_gaps_without_changing_result() {
    let fixture = compile_fixture(LOOP_BYPASS_SRC, "LoopBypass", "loop-bench");
    let entry = Name::new("LoopBypass", "main");

    let mut h_interp = Heap::new();
    let (rep_interp, prof_interp) = execute_main_program_recording_profile(
        &mut h_interp,
        &fixture.mem_program,
        &entry,
        u64::MAX,
        HostMode::Deterministic,
        Vec::new(),
        None,
        NativeAccel::Disabled,
        &fixture.config,
    )
    .expect("interp record");
    let val_interp = render_outcome(&mut h_interp, rep_interp.outcome);

    let mut h_native = Heap::new();
    let (rep_native, prof_native) = execute_main_program_recording_profile(
        &mut h_native,
        &fixture.mem_program,
        &entry,
        u64::MAX,
        HostMode::Deterministic,
        Vec::new(),
        None,
        NativeAccel::Enabled,
        &fixture.config,
    )
    .expect("native record");
    let val_native = render_outcome(&mut h_native, rep_native.outcome);

    assert_eq!(val_interp, val_native);
    assert_eq!(prof_interp.header.target_assumptions.vm_tier, "engine");
    assert_eq!(
        prof_native.header.target_assumptions.vm_tier,
        "engine-native"
    );
    assert_eq!(
        prof_interp.header.coverage_gaps.total_native_region_entries,
        0
    );

    if is_native_regions_enabled() {
        assert!(
            prof_native.header.coverage_gaps.total_native_region_entries > 0,
            "native-accelerated recording should report native bypass coverage gaps: {:?}",
            prof_native.header.coverage_gaps
        );
        assert!(
            !prof_native
                .header
                .coverage_gaps
                .bypassed_functions
                .is_empty(),
            "bypassed functions should be explicitly listed in coverage_gaps"
        );
    }
}
