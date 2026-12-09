//! Integration tests for [`ConsoleSink`] live streaming and buffered
//! [`ExecutionReport`] capture across VM Tiers 0 and 1 (#1221).

use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::stdlib::ConsoleSink;
use flick_vm::tier0::{self, Heap, HostMode, ProgramOutcome};
use flick_vm::tier1;

struct MemHost<'a>(&'a str);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/Output.fl") {
            Ok(self.0.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Event {
    Stdout(String),
    Stderr(String),
}

#[derive(Debug, Default)]
struct RecordingSink {
    events: Vec<Event>,
}

impl ConsoleSink for RecordingSink {
    fn write_stdout(&mut self, text: &str) {
        self.events.push(Event::Stdout(text.to_owned()));
    }

    fn write_stderr(&mut self, text: &str) {
        self.events.push(Event::Stderr(text.to_owned()));
    }
}

fn lower_module(src: &str, entry: &Name) -> (Program, Name) {
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(
        &MemHost(src),
        &mut sources,
        None,
        &[PathBuf::from("/Output.fl")],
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
    let program = perceus::lower_roots_with_declarations(modules.iter(), decls, &[entry, &root])
        .expect("perceus lower program");
    (program, root)
}

#[test]
fn console_sink_delivers_ordered_events_without_buffering_and_buffered_mode_still_captures() {
    let source = r#"
module Output exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line "A"
  Platform.stderr_line "B"
  Platform.stdout_write "P:"
  Platform.stdout_line "C"
"#;
    let entry = Name::new("Output", "main");
    let (program, root) = lower_module(source, &entry);

    let expected_events = vec![
        Event::Stdout("A\n".to_owned()),
        Event::Stderr("B\n".to_owned()),
        Event::Stdout("P:".to_owned()),
        Event::Stdout("C\n".to_owned()),
    ];

    // Tier 0 with live sink: exact ordered events, empty buffered report.
    let mut sink0 = RecordingSink::default();
    let mut h0 = Heap::new();
    let r0 = tier0::execute_rooted_main_program_outcome_with_sink(
        &mut h0,
        &program,
        &entry,
        &root,
        u64::MAX,
        HostMode::LiveOs,
        Vec::new(),
        &mut sink0,
    );
    assert!(matches!(r0.outcome, ProgramOutcome::Returned(_)));
    assert!(
        r0.stdout.is_empty(),
        "tier0 should not double-buffer stdout"
    );
    assert!(
        r0.stderr.is_empty(),
        "tier0 should not double-buffer stderr"
    );
    assert_eq!(sink0.events, expected_events);
    r0.outcome.release(&mut h0).expect("release tier0");
    assert_eq!(h0.finish().expect("zero leaks tier0").live_objects, 0);

    // Tier 1 with live sink: exact ordered events, empty buffered report.
    let mut sink1 = RecordingSink::default();
    let mut h1 = Heap::new();
    let r1 = tier1::execute_rooted_main_program_outcome_with_sink(
        &mut h1,
        &program,
        &entry,
        &root,
        u64::MAX,
        HostMode::LiveOs,
        Vec::new(),
        &mut sink1,
    )
    .expect("tier1 prepare");
    assert!(matches!(r1.outcome, ProgramOutcome::Returned(_)));
    assert!(
        r1.stdout.is_empty(),
        "tier1 should not double-buffer stdout"
    );
    assert!(
        r1.stderr.is_empty(),
        "tier1 should not double-buffer stderr"
    );
    assert_eq!(sink1.events, expected_events);
    r1.outcome.release(&mut h1).expect("release tier1");
    let stats1 = h1.finish().expect("zero leaks tier1");
    assert_eq!(stats1.live_objects, 0);
    assert_eq!(stats1.allocations, stats1.frees);

    // Programmatic buffered mode (no sink) retains full per-stream capture on both tiers.
    let mut hb0 = Heap::new();
    let rb0 = tier0::execute_rooted_main_program_outcome_with_args(
        &mut hb0,
        &program,
        &entry,
        &root,
        u64::MAX,
        HostMode::LiveOs,
        Vec::new(),
    );
    assert_eq!(rb0.stdout, "A\nP:C\n");
    assert_eq!(rb0.stderr, "B\n");
    rb0.outcome.release(&mut hb0).expect("release tier0 buf");
    assert_eq!(hb0.finish().expect("zero leaks tier0 buf").live_objects, 0);

    let mut hb1 = Heap::new();
    let rb1 = tier1::execute_rooted_main_program_outcome_with_args(
        &mut hb1,
        &program,
        &entry,
        &root,
        u64::MAX,
        HostMode::LiveOs,
        Vec::new(),
    )
    .expect("tier1 prepare buf");
    assert_eq!(rb1.stdout, "A\nP:C\n");
    assert_eq!(rb1.stderr, "B\n");
    rb1.outcome.release(&mut hb1).expect("release tier1 buf");
    assert_eq!(hb1.finish().expect("zero leaks tier1 buf").live_objects, 0);
}
