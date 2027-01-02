//! Compiles one `Main` module with spans and debugger names, and drives a
//! debugged call of one of its functions through `VmSession`.

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::{fs, io};

use flick_core::diagnostics::Severity;
use flick_core::implicit_packages::IMPLICIT_PACKAGES;
use flick_core::ir::ItemKind;
use flick_core::ir::memory::{MemorySpan, Name, Program};
use flick_core::opt::perceus;
use flick_core::plugin::{Expander, Native};
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_plugin_machine::MachinePlugin;
use flick_vm::debug::{BreakpointSpec, DebugFrame, DebugValue, StepMode, StopReason};
use flick_vm::reference::HostMode;
use flick_vm::session::{
    DebugOutcome, DebugSnapshot, EvalOutcome, ExecutionTier, StepTaskId, VmSession,
};

/// `/Main.fl` in memory, over the package `machine` on disk.
struct MemHost<'a>(&'a str);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/Main.fl") {
            Ok(self.0.as_bytes().to_vec())
        } else {
            fs::read(p)
        }
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(IMPLICIT_PACKAGES)
    }

    fn plugin(&self, _: &str, _: Option<&Path>) -> Result<Arc<dyn Expander>, String> {
        Ok(Arc::new(Native::new("machine", MachinePlugin)))
    }

    fn plugin_candidates(&self) -> Vec<(String, Option<PathBuf>)> {
        vec![("machine".to_owned(), None)]
    }

    fn virtual_package_sources(&self) -> Vec<(String, PathBuf)> {
        let machine = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../packages/machine/src");
        vec![("machine".to_owned(), machine)]
    }

    fn virtual_package_trusted(&self, package: &str) -> bool {
        package == "machine"
    }
}

/// A program and where its lines start, in the file `file`.
pub struct Compiled {
    pub program: Program,
    pub file: u32,
    pub line_starts: Vec<u32>,
}

impl Compiled {
    /// The 1-based line a span starts on.
    pub fn line(&self, span: MemorySpan) -> u32 {
        assert_eq!(span.file, self.file, "a span of another file: {span:?}");
        u32::try_from(self.line_starts.partition_point(|&s| s <= span.start)).expect("a line")
    }

    /// The 1-based line a frame is at.
    pub fn frame_line(&self, frame: &DebugFrame) -> u32 {
        self.line(frame.span.expect("a frame with a span"))
    }
}

pub fn compile(src: &str) -> Compiled {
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
    let file = sources
        .files()
        .position(|file| file.path == "/Main.fl")
        .expect("the main file");
    let line_starts = (sources.files().nth(file))
        .expect("the main file")
        .line_starts()
        .to_vec();
    let modules: Vec<_> = (comp.modules.iter().map(|m| (*m.ir).clone()))
        .chain(build::builtin_modules().iter().cloned())
        .collect();
    let decls: Vec<_> = (comp.modules.iter().map(|m| m.declarations.as_ref()))
        .chain(build::builtin_declarations().iter().map(AsRef::as_ref))
        .collect();
    let mut names: Vec<Name> = (comp.modules.iter())
        .filter(|m| m.ir.name == "Main")
        .flat_map(|m| m.ir.items.iter())
        .filter_map(|item| match &item.kind {
            ItemKind::Value { name, .. } => Some(Name::new("Main", name)),
            _ => None,
        })
        .collect();
    if src.contains("Host.Console") {
        names.push(Name::new("Host", "live"));
    }
    let roots: Vec<&Name> = names.iter().collect();
    let program = perceus::lower_roots_with_declarations(modules.iter(), decls, &roots)
        .expect("perceus lower");
    Compiled {
        program,
        file: u32::try_from(file).expect("a file id"),
        line_starts,
    }
}

/// A session with `compiled` loaded and its lines known.
pub fn session(compiled: &Compiled, tier: ExecutionTier) -> VmSession {
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(tier);
    let outcome = session.eval_declarations(&compiled.program, "Main", &[], None, None);
    assert!(
        matches!(outcome, EvalOutcome::Declaration { .. }),
        "{outcome:?}"
    );
    session.set_source_lines(compiled.file, compiled.line_starts.clone());
    session
}

pub fn line_breakpoint(session: &mut VmSession, compiled: &Compiled, line: u32) -> u32 {
    let breakpoint = session
        .add_breakpoint(BreakpointSpec::Line {
            module: "Main".to_owned(),
            file: compiled.file,
            line,
        })
        .expect("a line with code");
    assert_eq!(breakpoint.line, Some(line), "the line itself has code");
    breakpoint.id
}

pub fn start(session: &mut VmSession, entry: &str, tier: ExecutionTier) -> StepTaskId {
    session
        .start_step_call(&Name::new("Main", entry), tier)
        .expect("start the call")
}

/// Continues `task` in `mode` until it stops or finishes.
pub fn advance(session: &mut VmSession, task: StepTaskId, mode: StepMode) -> DebugOutcome {
    loop {
        match session.debug_step(task, mode, 64).expect("a debug step") {
            DebugOutcome::Running => {}
            other => return other,
        }
    }
}

/// Continues to the next stop, and returns it with a snapshot.
pub fn stop(
    session: &mut VmSession,
    task: StepTaskId,
    mode: StepMode,
) -> (StopReason, DebugSnapshot) {
    match advance(session, task, mode) {
        DebugOutcome::Stopped(reason) => {
            let snapshot = session.debug_snapshot(task, 0).expect("a paused task");
            (reason, snapshot)
        }
        other => panic!("expected a stop, got {other:?}"),
    }
}

/// The value of a finished call, as the session renders it.
pub fn finished(outcome: DebugOutcome) -> String {
    match outcome {
        DebugOutcome::Finished(EvalOutcome::Value { rendered, .. }) => rendered,
        other => panic!("expected a value, got {other:?}"),
    }
}

/// `name = value : Type` of each local of the top frame.
pub fn locals(snapshot: &DebugSnapshot) -> Vec<String> {
    snapshot.frames[0]
        .locals
        .iter()
        .map(DebugValue::describe)
        .collect()
}

pub const TIERS: [ExecutionTier; 2] = [ExecutionTier::Reference, ExecutionTier::Engine];
