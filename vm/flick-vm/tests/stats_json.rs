//! Integration tests for zero-overhead-when-off VM counter reporting
//! (`RunStats` and `flick-vm run --stats-json <PATH|->`).

#![cfg(not(target_arch = "wasm32"))]

use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::{env, fs, io};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::native;
use flick_vm::engine::{self, RunStats};
use flick_vm::image::build_static_image;
use flick_vm::reference::{Heap, HostMode, ProgramOutcome};
use flick_vm::sandbox::SandboxConfig;
use flick_vm::stdlib::ConsoleSink;

struct MemHost<'a>(&'a str);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/StatsBench.fl") {
            Ok(self.0.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }
}

#[derive(Debug, Default)]
struct CaptureSink {
    stdout: String,
    stderr: String,
}

impl ConsoleSink for CaptureSink {
    fn write_stdout(&mut self, text: &str) {
        self.stdout.push_str(text);
    }

    fn write_stderr(&mut self, text: &str) {
        self.stderr.push_str(text);
    }
}

const LOOP_PROGRAM: &str = r"
module StatsBench exposing (main)

import Host
import Platform

sum_mod7 : Int -> Int
let sum_mod7 n =
  let mut i = n
  let mut acc = 0
  while i > 0 do
    acc = acc + i % 7
    i = i - 1
  acc

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (sum_mod7 10000))
";

#[path = "stats_json/ref_retention.rs"]
mod ref_retention;
#[path = "stats_json/stepped_refs.rs"]
mod stepped_refs;

fn lower_program(source: &str) -> (Program, Name, Name) {
    let entry = Name::new("StatsBench", "main");
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(
        &MemHost(source),
        &mut sources,
        None,
        &[PathBuf::from("/StatsBench.fl")],
    );
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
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
    let root = Name::new("Host", "live");
    let program = perceus::lower_roots_with_declarations(modules.iter(), decls, &[&entry, &root])
        .expect("lower StatsBench");
    (program, entry, root)
}

#[test]
fn measured_sandboxed_engine_and_native_report_deterministic_counters_with_zero_leaks() {
    let (program, entry, root) = lower_program(LOOP_PROGRAM);
    let sandbox = SandboxConfig::unrestricted();
    // Closed form for sum_{i=1}^{10000} (i % 7): floor(10000/7)*21 + 4*5/2 = 1428*21 + 10 = 29998.
    let expected = "29998\n";

    let run_engine = || {
        let mut heap = Heap::new();
        let mut sink = CaptureSink::default();
        let (report, mut stats) =
            engine::execute_sandboxed_main_program_outcome_with_sink_measured(
                &mut heap,
                &program,
                &entry,
                Some(&root),
                HostMode::Deterministic,
                Vec::new(),
                &mut sink,
                &sandbox,
            )
            .expect("engine measured");
        assert!(matches!(report.outcome, ProgramOutcome::Returned(_)));
        let _ = report.outcome.release(&mut heap);
        heap.finish().expect("engine zero heap leaks");
        stats.refresh_heap(heap.stats());
        assert_eq!(sink.stdout, expected);
        assert!(sink.stderr.is_empty());
        stats
    };

    let t1_a = run_engine();
    let t1_b = run_engine();
    assert_eq!(t1_a, t1_b, "engine counters must be deterministic");
    assert_eq!((t1_a.tier.as_str(), t1_a.native), ("engine", false));
    assert_eq!(t1_a.allocations, t1_a.frees);
    assert!(t1_a.instructions_dispatched > 10_000);
    assert!(t1_a.frames >= 1);
    assert_eq!(t1_a.native_calls, 0);
    assert_eq!(t1_a.region_calls, 0);
    assert_eq!(t1_a.loop_bailouts, 0);
    assert_eq!(t1_a.region_bailouts, 0);
    assert_eq!(t1_a.guard_fallbacks, 0);

    let run_native = || {
        let mut heap = Heap::new();
        let mut sink = CaptureSink::default();
        let (report, mut stats) =
            native::execute_sandboxed_main_program_outcome_with_sink_measured(
                &mut heap,
                &program,
                &entry,
                Some(&root),
                HostMode::Deterministic,
                Vec::new(),
                &mut sink,
                &sandbox,
            )
            .expect("native measured");
        assert!(matches!(report.outcome, ProgramOutcome::Returned(_)));
        let _ = report.outcome.release(&mut heap);
        heap.finish().expect("native zero heap leaks");
        stats.refresh_heap(heap.stats());
        assert_eq!(sink.stdout, expected);
        assert!(sink.stderr.is_empty());
        stats
    };

    let t2_a = run_native();
    let t2_b = run_native();
    assert_eq!(t2_a, t2_b, "native counters must be deterministic");
    assert_eq!((t2_a.tier.as_str(), t2_a.native), ("engine", true));
    assert_eq!(t2_a.allocations, t2_a.frees);
    assert_eq!(t2_a.loop_bailouts, 0);
    assert_eq!(t2_a.region_bailouts, 0);
    assert_eq!(t2_a.guard_fallbacks, 0);
    if native::is_native_regions_enabled() {
        assert_eq!(t2_a.native_calls, 1);
        assert!(
            t2_a.instructions_dispatched < t1_a.instructions_dispatched,
            "a loop in native code should dispatch far fewer bytecode instructions than the interpreted Engine ({} vs {})",
            t2_a.instructions_dispatched,
            t1_a.instructions_dispatched,
        );
    } else {
        assert_eq!(t2_a.native_calls, 0);
    }
}

#[test]
fn flick_vm_cli_stats_json_writes_file_or_stderr_without_polluting_stdout() {
    let (program, entry, root) = lower_program(LOOP_PROGRAM);
    let image = build_static_image(program, Vec::new(), Some(entry), Some(root))
        .expect("build static image");
    let encoded = image.encode().expect("encode image");

    let dir = env::temp_dir().join(format!("flick-vm-stats-json-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    let img_path = dir.join("loop.fvm");
    fs::write(&img_path, encoded).expect("write loop.fvm");

    let bin = Path::new(env!("CARGO_BIN_EXE_flick-vm"));
    let interpreted = ["run", "--vm-tier", "engine", "--native", "off"];

    // 1. Default run without `--stats-json`: clean stdout, empty stderr.
    let plain = Command::new(bin)
        .args(interpreted)
        .arg(&img_path)
        .output()
        .expect("run plain flick-vm");
    assert!(plain.status.success(), "{plain:?}");
    assert_eq!(String::from_utf8_lossy(&plain.stdout), "29998\n");
    assert!(plain.stderr.is_empty(), "stderr should stay empty");

    // 2. `--stats-json -` emits JSON on stderr while keeping stdout exact.
    let stderr_a = Command::new(bin)
        .args(interpreted)
        .args(["--stats-json", "-"])
        .arg(&img_path)
        .output()
        .expect("run stats stderr A");
    assert!(stderr_a.status.success(), "{stderr_a:?}");
    assert_eq!(String::from_utf8_lossy(&stderr_a.stdout), "29998\n");
    let stats_a: RunStats =
        serde_json::from_slice(&stderr_a.stderr).expect("parse RunStats from stderr");
    assert_eq!((stats_a.tier.as_str(), stats_a.native), ("engine", false));
    assert_eq!((stats_a.native_calls, stats_a.region_calls), (0, 0));
    assert_eq!(stats_a.allocations, stats_a.frees);
    assert!(stats_a.instructions_dispatched > 10_000);
    assert!(stats_a.frames >= 1);

    let stderr_b = Command::new(bin)
        .args(interpreted)
        .arg("--stats-json=-")
        .arg(&img_path)
        .output()
        .expect("run stats stderr B");
    assert!(stderr_b.status.success(), "{stderr_b:?}");
    let stats_b: RunStats =
        serde_json::from_slice(&stderr_b.stderr).expect("parse RunStats from stderr B");
    assert_eq!(stats_a, stats_b, "CLI stats JSON must be deterministic");

    // 3. `--stats-json <path>` writes JSON file with empty stderr with native code.
    let stats_file = dir.join("native-stats.json");
    let file_out = Command::new(bin)
        .args([
            "run",
            "--vm-tier",
            "engine",
            "--native",
            "on",
            "--stats-json",
        ])
        .arg(&stats_file)
        .arg(&img_path)
        .output()
        .expect("run stats file native");
    assert!(file_out.status.success(), "{file_out:?}");
    assert_eq!(String::from_utf8_lossy(&file_out.stdout), "29998\n");
    assert!(file_out.stderr.is_empty());
    let stats_t2: RunStats =
        serde_json::from_str(&fs::read_to_string(&stats_file).expect("read stats file"))
            .expect("parse RunStats from file");
    assert_eq!((stats_t2.tier.as_str(), stats_t2.native), ("engine", true));
    assert_eq!(stats_t2.allocations, stats_t2.frees);
    assert_eq!(stats_t2.loop_bailouts, 0);
    if native::is_native_regions_enabled() {
        assert_eq!(stats_t2.native_calls, 1);
        assert!(stats_t2.instructions_dispatched < stats_a.instructions_dispatched);
    }

    // 4. `--vm-tier reference --stats-json <path>` reports reference heap stats cleanly.
    let t0_file = dir.join("reference-stats.json");
    let t0_out = Command::new(bin)
        .args(["run", "--vm-tier", "reference", "--stats-json"])
        .arg(&t0_file)
        .arg(&img_path)
        .output()
        .expect("run stats file reference");
    assert!(t0_out.status.success(), "{t0_out:?}");
    assert_eq!(String::from_utf8_lossy(&t0_out.stdout), "29998\n");
    let stats_t0: RunStats =
        serde_json::from_str(&fs::read_to_string(&t0_file).expect("read t0 stats"))
            .expect("parse reference RunStats");
    assert_eq!(
        (stats_t0.tier.as_str(), stats_t0.native),
        ("reference", false)
    );
    assert_eq!(stats_t0.allocations, stats_t0.frees);

    // 5. Missing value for `--stats-json` exits with usage error code 2.
    let bad = Command::new(bin)
        .args(["run", "--stats-json"])
        .output()
        .expect("run missing stats value");
    assert_eq!(bad.status.code(), Some(2));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn flick_vm_cli_names_the_replacement_of_a_tier_from_before_the_rename() {
    let bin = Path::new(env!("CARGO_BIN_EXE_flick-vm"));
    for (digit, replacement) in [
        ("0", "--vm-tier reference"),
        ("1", "--vm-tier engine --native off"),
        ("2", "--vm-tier engine"),
    ] {
        for old in [digit.to_owned(), format!("tier{digit}")] {
            let out = Command::new(bin)
                .args(["run", "--vm-tier", &old, "missing.fvm"])
                .output()
                .expect("run renamed tier");
            assert_eq!(out.status.code(), Some(2), "{out:?}");
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(
                err.contains(&format!("VM tier `{old}` was renamed: use `{replacement}`")),
                "{err}"
            );
        }
    }
}
