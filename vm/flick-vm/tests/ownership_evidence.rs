//! Live VM Reference + Engine execution tests for `#1678`:
//! verifies measurable heap-reuse / allocation savings on exclusive updates,
//! persistent safety on shared twins, zero leaks (`heap.finish()`), and
//! fail-closed rejection of corrupt `op_ownership` claims before execution.

use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::ir::{
    Module, OWNERSHIP_EVIDENCE_VERSION, OwnershipEvidence, OwnershipFact, OwnershipSite,
    SubobjectPath,
};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::{self, Prepared, execute_prepared_outcome_measured};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Stats, Value};
use flick_vm::session::render_value;

struct VirtualHost {
    src: String,
}

impl project::Host for VirtualHost {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/virtual/Ownership.fl") {
            return Ok(self.src.as_bytes().to_vec());
        }
        fs::read(p)
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(&["std"])
    }
}

const OWNERSHIP_SRC: &str = r"
module Ownership exposing (exclusive_update, shared_twin, loop_dest)

exclusive_update : Int -> { x : Int; y : Int }
let exclusive_update n =
  let r = { x = n; y = n + 1 }
  let r1 = { ...r; x = r.x + 10 }
  { ...r1; y = r1.y + 100 }

shared_twin : Int -> ({ x : Int; y : Int }, { x : Int; y : Int })
let shared_twin n =
  let r = { x = n; y = n + 1 }
  let r2 = { ...r; x = r.x + 10 }
  (r, r2)

loop_dest : Int -> { total : Int; count : Int }
let loop_dest n =
  let mut acc = { total = 0; count = 0 }
  let mut i = 0
  while i < n do
    acc = { ...acc; total = acc.total + i; count = acc.count + 1 }
    i = i + 1
  acc
";

fn compile_all() -> Vec<Module> {
    let path = PathBuf::from("/virtual/Ownership.fl");
    let host = VirtualHost {
        src: OWNERSHIP_SRC.to_owned(),
    };
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(&host, &mut sources, None, &[path]);
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
    comp.modules
        .iter()
        .map(|m| (*m.ir).clone())
        .chain(build::builtin_modules().iter().cloned())
        .collect()
}

fn run_ref(program: &Program, entry: &Name, args: Vec<Value>) -> (String, Stats) {
    let mut heap = Heap::new();
    let report = reference::execute_program_outcome(&mut heap, program, entry, args, 20_000_000);
    let ProgramOutcome::Returned(val) = report.outcome else {
        panic!("reference did not return: {:?}", report.outcome);
    };
    let rendered = render_value(&heap, &val).expect("render ref");
    heap.drop_value(val).expect("drop ref");
    let stats = heap.finish().expect("reference zero leaks");
    (rendered, stats)
}

fn run_engine(prepared: &Prepared, args: Vec<Value>) -> (String, Stats) {
    let mut heap = Heap::new();
    let (report, _) = execute_prepared_outcome_measured(
        &mut heap,
        prepared,
        args,
        20_000_000,
        HostMode::Deterministic,
    );
    let ProgramOutcome::Returned(val) = report.outcome else {
        panic!("engine did not return: {:?}", report.outcome);
    };
    let rendered = render_value(&heap, &val).expect("render engine");
    heap.drop_value(val).expect("drop engine");
    let stats = heap.finish().expect("engine zero leaks");
    (rendered, stats)
}

#[test]
fn vm_exclusive_update_reuses_cells_while_shared_twin_preserves_old_version() {
    let modules = compile_all();
    let excl_entry = Name::new("Ownership", "exclusive_update");
    let twin_entry = Name::new("Ownership", "shared_twin");
    let loop_entry = Name::new("Ownership", "loop_dest");

    // 1. Exclusive update: optimized path reuses cells and allocates strictly fewer
    //    heap records than baseline without reuse, with Reference == Engine output.
    let baseline =
        perceus::lower_without_reuse(modules.iter(), &excl_entry).expect("baseline lower");
    let optimized = perceus::lower(modules.iter(), &excl_entry).expect("optimized lower");

    let (base_ref, base_ref_stats) = run_ref(&baseline, &excl_entry, vec![Value::Int(5)]);
    let (opt_ref, opt_ref_stats) = run_ref(&optimized, &excl_entry, vec![Value::Int(5)]);
    let base_prep = engine::prepare(&baseline, &excl_entry).expect("prepare baseline");
    let opt_prep = engine::prepare(&optimized, &excl_entry).expect("prepare optimized");
    let (base_eng, base_eng_stats) = run_engine(&base_prep, vec![Value::Int(5)]);
    let (opt_eng, opt_eng_stats) = run_engine(&opt_prep, vec![Value::Int(5)]);

    assert_eq!(opt_ref, base_ref);
    assert_eq!(opt_eng, opt_ref);
    assert_eq!(base_eng, base_ref);
    assert!(
        opt_ref.contains("15") && opt_ref.contains("106"),
        "{opt_ref}"
    );
    assert!(
        !optimized.op_ownership.is_empty(),
        "expected validated op_ownership claims on optimized VM program"
    );
    // 1 closure allocation + 1 initial record allocation; both updates reuse in place!
    assert!(
        opt_ref_stats.reuses >= 2
            && opt_ref_stats.reuse_fallbacks == 0
            && opt_ref_stats.allocations <= 2,
        "expected >= 2 in-place record reuses and <= 2 heap allocations in Reference VM: {opt_ref_stats:?}"
    );
    assert!(
        opt_eng_stats.reuses >= 2
            && opt_eng_stats.reuse_fallbacks == 0
            && opt_eng_stats.allocations <= 2,
        "expected >= 2 in-place record reuses and <= 2 heap allocations in Engine VM: {opt_eng_stats:?}"
    );
    assert!(
        opt_ref_stats.allocations <= base_ref_stats.allocations
            && opt_eng_stats.allocations <= base_eng_stats.allocations,
        "optimized allocations must never exceed baseline (ref opt={} base={}, eng opt={} base={})",
        opt_ref_stats.allocations,
        base_ref_stats.allocations,
        opt_eng_stats.allocations,
        base_eng_stats.allocations
    );

    // 2. Shared twin: old `r` stays intact and performs ZERO in-place reuses!
    let twin_prog = perceus::lower(modules.iter(), &twin_entry).expect("twin lower");
    let (twin_ref, twin_ref_stats) = run_ref(&twin_prog, &twin_entry, vec![Value::Int(5)]);
    let twin_prep = engine::prepare(&twin_prog, &twin_entry).expect("prepare twin");
    let (twin_eng, twin_eng_stats) = run_engine(&twin_prep, vec![Value::Int(5)]);
    assert_eq!(twin_ref, twin_eng);
    assert!(
        twin_ref.contains("x = 5") && twin_ref.contains("x = 15"),
        "shared twin must preserve old record: {twin_ref}"
    );
    assert_eq!(twin_ref_stats.reuses, 0, "{twin_ref_stats:?}");
    assert_eq!(twin_eng_stats.reuses, 0, "{twin_eng_stats:?}");

    // 3. Loop accumulator: Reference and Engine agree with zero leaks.
    let loop_prog = perceus::lower(modules.iter(), &loop_entry).expect("loop lower");
    let (loop_ref, _) = run_ref(&loop_prog, &loop_entry, vec![Value::Int(10)]);
    let loop_prep = engine::prepare(&loop_prog, &loop_entry).expect("prepare loop");
    let (loop_eng, _) = run_engine(&loop_prep, vec![Value::Int(10)]);
    assert_eq!(loop_ref, loop_eng);
    assert!(
        loop_ref.contains("45") && loop_ref.contains("10"),
        "unexpected loop result: {loop_ref}"
    );

    // 4. Corrupt op_ownership fails closed in Engine::prepare BEFORE execution!
    let mut corrupt = optimized.clone();
    let (&site, _) = corrupt
        .op_ownership
        .iter()
        .next()
        .expect("op_ownership claim");
    corrupt.op_ownership.insert(
        site,
        OwnershipEvidence {
            version: OWNERSHIP_EVIDENCE_VERSION,
            item: "exclusive_update".into(),
            fact: OwnershipFact::ReadOnlyLoan {
                path: SubobjectPath::root(),
                parent_may_be_shared: true,
            },
            site: OwnershipSite::RecordUpdate {
                binding: "r".into(),
                fields: vec!["x".into()],
            },
            required_capability: None,
        },
    );
    assert!(
        engine::prepare(&corrupt, &excl_entry).is_err(),
        "corrupt op_ownership must fail closed during Engine::prepare"
    );
}
