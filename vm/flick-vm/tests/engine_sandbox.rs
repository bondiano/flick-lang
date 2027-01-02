//! Integration tests for Engine `SandboxConfig` enforcement (capabilities,
//! fuel, heap bytes, stack depth, wall time, LIFO finalizer unwind, and zero
//! heap leaks).

use std::path::{Path, PathBuf};
use std::{io, slice};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::Name;
use flick_core::project;
use flick_core::repl::{LoweredProgram, lower_compilation};
use flick_core::source::SourceMap;
use flick_vm::engine;
use flick_vm::image::{build_static_image, execute_sandboxed_image_main_with_sink};
use flick_vm::reference::{Error, ExecutionReport, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::sandbox::{Capability, LimitKind, SandboxConfig};
use flick_vm::stdlib::ConsoleSink;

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

struct MemHost<'a>(&'a str);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/Main.fl") {
            Ok(self.0.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }
}

fn lower_source(src: &str, entry: &Name) -> LoweredProgram {
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(
        &MemHost(src),
        &mut sources,
        None,
        &[PathBuf::from("/Main.fl")],
    );
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
    lower_compilation(&comp, slice::from_ref(entry), false).expect("lower compilation")
}

fn run_engine_sandboxed(
    heap: &mut Heap,
    lowered: &LoweredProgram,
    entry: &Name,
    sandbox: &SandboxConfig,
) -> ExecutionReport {
    let mut sink = CaptureSink::default();
    let mut report = engine::execute_sandboxed_main_program_outcome_with_sink(
        heap,
        &lowered.program,
        entry,
        lowered.root.as_ref(),
        HostMode::Deterministic,
        Vec::new(),
        &mut sink,
        sandbox,
    )
    .expect("engine sandboxed execution");
    if report.stdout.is_empty() {
        report.stdout = sink.stdout;
    }
    if report.stderr.is_empty() {
        report.stderr = sink.stderr;
    }
    report
}

#[test]
fn engine_enforces_capability_set_and_allows_explicit_grants() {
    let entry = Name::new("App.Main", "main");
    let lowered = lower_source(
        "\
module App.Main exposing (main)

import Host
import Platform\nimport Option

main : Unit ->{Host.Console, Host.Environment} Unit
let main () =
  let v = Option.with_default \"none\" (Platform.env \"FLICK_SANDBOX_KEY\")
  Platform.stdout_line v
",
        &entry,
    );

    let mut heap = Heap::new();
    let denied = run_engine_sandboxed(&mut heap, &lowered, &entry, &SandboxConfig::untrusted());
    assert!(
        matches!(
            denied.outcome,
            ProgramOutcome::Fault(Error::CapabilityDenied {
                capability: Capability::Env,
                ..
            })
        ),
        "expected Env denial, got {:?}",
        denied.outcome
    );
    heap.finish().expect("no heap leaks on capability denial");

    let mut heap = Heap::new();
    let allowed = run_engine_sandboxed(
        &mut heap,
        &lowered,
        &entry,
        &SandboxConfig::untrusted().allow(Capability::Env),
    );
    assert!(
        matches!(allowed.outcome, ProgramOutcome::Returned(Value::Unit)),
        "expected Env grant to succeed, got {:?}",
        allowed.outcome
    );
    assert_eq!(allowed.stdout, "none\n");
    heap.finish().expect("no heap leaks on allowed run");
}

#[test]
fn engine_fuel_exhaustion_runs_lifo_scope_finalizers_and_frees_heap() {
    let entry = Name::new("App.Main", "main");
    let lowered = lower_source(
        "\
module App.Main exposing (main)

import Host
import Platform

spin : Int -> Int
let spin n = spin (n + 1)

main : Unit ->{Host.Console, Async} Unit
let main () =
  scope s {
    Scope.add_finalizer (task { Platform.stdout_line \"fin1\" })
    Scope.add_finalizer (task { Platform.stdout_line \"fin2\" })
    let _ = spin 0
    ()
  }
",
        &entry,
    );

    let mut heap = Heap::new();
    let report = run_engine_sandboxed(
        &mut heap,
        &lowered,
        &entry,
        &SandboxConfig::unrestricted().with_fuel(50_000),
    );
    assert!(
        matches!(
            report.outcome,
            ProgramOutcome::Fault(Error::LimitExceeded(LimitKind::Fuel))
        ),
        "expected Fuel limit exceeded, got {:?}",
        report.outcome
    );
    assert_eq!(
        report.stdout, "fin2\nfin1\n",
        "scope finalizers must execute in LIFO order during fuel unwind"
    );
    heap.finish()
        .expect("zero leaked heap slots after fuel unwind");

    let mut heap = Heap::new();
    let wall_res = run_engine_sandboxed(
        &mut heap,
        &lowered,
        &entry,
        &SandboxConfig::unrestricted().with_wall_time_ms(50),
    );
    assert!(
        matches!(
            wall_res.outcome,
            ProgramOutcome::Fault(Error::LimitExceeded(LimitKind::WallTime))
        ),
        "expected WallTime limit exceeded, got {:?}",
        wall_res.outcome
    );
    assert_eq!(wall_res.stdout, "fin2\nfin1\n");
    heap.finish().expect("zero leaks after wall-time unwind");
}

#[test]
fn engine_and_reference_enforce_stack_depth_and_heap_bytes_limits() {
    let rec_entry = Name::new("App.Main", "main");
    let rec_lowered = lower_source(
        "\
module App.Main exposing (main)

import Host
import Platform

depth : Int -> Int
let depth n = if n <= 0 then 0 else 1 + depth (n - 1)

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (depth 400))
",
        &rec_entry,
    );

    let mut heap = Heap::new();
    let stack_res = run_engine_sandboxed(
        &mut heap,
        &rec_lowered,
        &rec_entry,
        &SandboxConfig::unrestricted().with_max_stack_depth(20),
    );
    assert!(
        matches!(
            stack_res.outcome,
            ProgramOutcome::Fault(Error::LimitExceeded(LimitKind::StackDepth))
        ),
        "expected StackDepth limit exceeded, got {:?}",
        stack_res.outcome
    );
    heap.finish().expect("zero leaks after stack depth unwind");

    let alloc_entry = Name::new("App.Main", "main");
    let alloc_lowered = lower_source(
        "\
module App.Main exposing (main)

import Host
import Platform

grow : Int -> String -> String
let grow n s = if n <= 0 then s else grow (n - 1) (s ++ s)

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (grow 16 \"abcdefgh\")
",
        &alloc_entry,
    );

    let mut heap = Heap::new();
    let t1_heap = run_engine_sandboxed(
        &mut heap,
        &alloc_lowered,
        &alloc_entry,
        &SandboxConfig::unrestricted().with_heap_bytes(8192),
    );
    assert!(
        matches!(
            t1_heap.outcome,
            ProgramOutcome::Fault(Error::LimitExceeded(LimitKind::HeapMemory))
        ),
        "engine: expected HeapMemory limit exceeded, got {:?}",
        t1_heap.outcome
    );
    heap.finish().expect("zero leaks after engine heap limit");

    let image = build_static_image(
        alloc_lowered.program,
        Vec::new(),
        Some(alloc_entry.clone()),
        alloc_lowered.root,
    )
    .expect("build static image");
    let mut heap = Heap::new();
    let mut sink = CaptureSink::default();
    let t0_heap = execute_sandboxed_image_main_with_sink(
        &mut heap,
        &image,
        &alloc_entry,
        HostMode::Deterministic,
        Vec::new(),
        &mut sink,
        &SandboxConfig::unrestricted().with_heap_bytes(8192),
    )
    .expect("reference sandboxed image run");
    assert!(
        matches!(
            t0_heap.outcome,
            ProgramOutcome::Fault(Error::LimitExceeded(LimitKind::HeapMemory))
        ),
        "reference: expected HeapMemory limit exceeded, got {:?}",
        t0_heap.outcome
    );
    heap.finish()
        .expect("zero leaks after reference heap limit");
}

type Tier<'a> = dyn Fn(&mut Heap, &SandboxConfig) -> (ProgramOutcome, String) + 'a;

/// The frames that called an operation wait aside while it runs. The limit may
/// fire where they come back, and the scopes in them still close.
#[test]
fn a_limit_at_the_end_of_an_operation_closes_the_scopes_around_its_call() {
    let entry = Name::new("App.Main", "main");
    let lowered = lower_source(
        "\
module App.Main exposing (main)

import Host
import Platform

type error Bounced = Bounced Int

service Mail =
  send : Int ->{; Bounced} Int
  limit : Unit -> Int

upto : Int -> Mail.Impl
let upto limit = {
  send = fun n -> if n > limit then Fail.fail (Bounced n) else n
  limit = fun () -> limit
}

main : Unit ->{Host.Console, Async} Unit
let main () = provide Mail (upto 1) {
  scope s {
    Scope.add_finalizer (task { Platform.stdout_line \"closed\" })
    Platform.stdout_line \"open\"
    let kept = Mail.limit ()
    let lost =
      try Mail.send (kept + 4) with
      | Bounced n -> n
    Platform.stdout_line (show lost)
  }
}
",
        &entry,
    );
    let image = build_static_image(
        lowered.program.clone(),
        Vec::new(),
        Some(entry.clone()),
        lowered.root.clone(),
    )
    .expect("build static image");
    let on_reference = |heap: &mut Heap, sandbox: &SandboxConfig| {
        let mut sink = CaptureSink::default();
        let report = execute_sandboxed_image_main_with_sink(
            heap,
            &image,
            &entry,
            HostMode::Deterministic,
            Vec::new(),
            &mut sink,
            sandbox,
        )
        .expect("reference sandboxed image run");
        (report.outcome, report.stdout + &sink.stdout)
    };
    let on_engine = |heap: &mut Heap, sandbox: &SandboxConfig| {
        let report = run_engine_sandboxed(heap, &lowered, &entry, sandbox);
        (report.outcome, report.stdout)
    };
    let tiers: [(&str, &Tier<'_>); 2] = [("reference", &on_reference), ("engine", &on_engine)];
    for (tier, run) in tiers {
        let with_fuel = |fuel| {
            let mut heap = Heap::new();
            let report = run(&mut heap, &SandboxConfig::unrestricted().with_fuel(fuel));
            heap.finish().expect("no heap leaks");
            report
        };
        let (mut closed, mut opened) = (0, 10_000);
        while closed + 1 < opened {
            let fuel = u64::midpoint(closed, opened);
            if with_fuel(fuel).1.starts_with("open") {
                opened = fuel;
            } else {
                closed = fuel;
            }
        }
        for fuel in opened.. {
            let (outcome, stdout) = with_fuel(fuel);
            assert!(!matches!(outcome, ProgramOutcome::Returned(_)), "{tier}");
            // both operations are over
            if stdout.starts_with("open\n5\n") {
                break;
            }
            assert!(
                stdout.ends_with("closed\n"),
                "{tier}, fuel {fuel}: the scope stays open: {stdout:?}"
            );
        }
    }
}
