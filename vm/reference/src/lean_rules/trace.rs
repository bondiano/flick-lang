//! Reference execution trace formatting for Lean `Flick.MemoryMachine.checkTrace` (#979).

use std::fmt::Write as _;

use super::LeanRule;

const LEAN_TRACE_CHUNK_SIZE: usize = 250;

/// One recorded step emitted by Reference, matching `Flick.MemoryMachine.TraceEvent`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TraceEvent {
    pub rule: LeanRule,
    pub frame_before: usize,
    pub frame_after: usize,
    pub owner_before: usize,
    pub owner_after: usize,
    pub handler_before: usize,
    pub handler_after: usize,
    pub fiber_before: usize,
    pub fiber_after: usize,
    pub live_after: usize,
    pub detail: usize,
}

impl TraceEvent {
    /// Formats this event as a Lean `Flick.MemoryMachine.TraceEvent` literal.
    pub fn write_lean(&self, out: &mut String) {
        let _ = write!(
            out,
            "⟨.{}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}⟩",
            self.rule.as_lean_name(),
            self.frame_before,
            self.frame_after,
            self.owner_before,
            self.owner_after,
            self.handler_before,
            self.handler_after,
            self.fiber_before,
            self.fiber_after,
            self.live_after,
            self.detail,
        );
    }
}

/// Complete step-by-step Reference trace checkable by `Flick.MemoryMachine.checkTrace` in Lean.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecutionTrace {
    pub init_frame_depth: usize,
    pub init_owner: usize,
    pub init_fiber: usize,
    pub events: Vec<TraceEvent>,
}

/// Mirror of `Flick.MemoryMachine.TraceState` used only to emit intermediate chunk checkpoints;
/// Lean independently proves every chunk transition `runTrace s_i chunk_i = some s_{i+1}` by `decide`.
struct MirrorState {
    frame_depth: usize,
    owner: usize,
    handler_depth: usize,
    active_fiber: usize,
    unwinding: bool,
    open_fins: Vec<(usize, Vec<usize>)>,
    closed_owners: Vec<usize>,
    halted: bool,
}

impl MirrorState {
    fn init(frame: usize, owner: usize, fiber: usize) -> Self {
        Self {
            frame_depth: frame,
            owner,
            handler_depth: 0,
            active_fiber: fiber,
            unwinding: false,
            open_fins: vec![(owner, Vec::new())],
            closed_owners: Vec::new(),
            halted: false,
        }
    }

    fn get_fins(&self, oid: usize) -> Vec<usize> {
        self.open_fins
            .iter()
            .find(|(k, _)| *k == oid)
            .map_or_else(Vec::new, |(_, v)| v.clone())
    }

    fn set_fins(&mut self, oid: usize, fs: Vec<usize>) {
        self.open_fins.retain(|(k, _)| *k != oid);
        self.open_fins.insert(0, (oid, fs));
    }

    fn advance(&mut self, ev: TraceEvent) {
        self.frame_depth = ev.frame_after;
        self.owner = ev.owner_after;
        self.handler_depth = ev.handler_after;
        self.active_fiber = ev.fiber_after;
        match ev.rule {
            LeanRule::IntrinsicScopeRun | LeanRule::IntrinsicLayerRun => {
                self.set_fins(ev.owner_after, Vec::new());
            }
            LeanRule::IntrinsicScopeAddFinalizer
            | LeanRule::IntrinsicScopeAddFinalizerExit
            | LeanRule::IntrinsicScopeAddClose => {
                let mut cur = self.get_fins(ev.owner_before);
                cur.insert(0, ev.detail);
                self.set_fins(ev.owner_before, cur);
            }
            LeanRule::ScopeCloseFinalizer => {
                self.unwinding = false;
                let mut cur = self.get_fins(ev.owner_before);
                if !cur.is_empty() {
                    cur.remove(0);
                }
                self.set_fins(ev.owner_before, cur);
            }
            LeanRule::ScopeRetireArenas => {
                self.unwinding = ev.detail == 1;
                self.open_fins.retain(|(k, _)| *k != ev.owner_before);
                self.closed_owners.insert(0, ev.owner_before);
            }
            LeanRule::IntrinsicRaise
            | LeanRule::IntrinsicEffectDie
            | LeanRule::IntrinsicFailureRethrow
            | LeanRule::IntrinsicMatchFail
            | LeanRule::DefectRaise
            | LeanRule::ControlResumeTwice => {
                self.unwinding = true;
            }
            LeanRule::UnwindScope | LeanRule::UnwindDiscontinue | LeanRule::DiscardDone => {
                self.unwinding = ev.detail == 1;
            }
            LeanRule::UnwindCatch
            | LeanRule::UnwindCatchDefect
            | LeanRule::UnwindCaptureExit
            | LeanRule::UnwindHandlerError => {
                self.unwinding = false;
            }
            LeanRule::UnwindHalt => {
                self.unwinding = false;
                self.halted = true;
            }
            LeanRule::HaltOk | LeanRule::HaltRaised | LeanRule::HaltFault => {
                self.halted = true;
            }
            _ => {}
        }
    }

    fn format_lean(&self) -> String {
        let mut open = String::from("[");
        for (idx, (oid, fins)) in self.open_fins.iter().enumerate() {
            if idx > 0 {
                open.push_str(", ");
            }
            let fins_str: Vec<String> = fins.iter().map(ToString::to_string).collect();
            let _ = write!(open, "({oid}, [{}])", fins_str.join(", "));
        }
        open.push(']');
        let closed: Vec<String> = self.closed_owners.iter().map(ToString::to_string).collect();
        format!(
            "⟨{}, {}, {}, {}, {}, {}, [{}], {}⟩",
            self.frame_depth,
            self.owner,
            self.handler_depth,
            self.active_fiber,
            self.unwinding,
            open,
            closed.join(", "),
            self.halted,
        )
    }
}

fn write_event_list(out: &mut String, events: &[TraceEvent]) {
    for (idx, ev) in events.iter().enumerate() {
        out.push_str("  ");
        ev.write_lean(out);
        if idx + 1 < events.len() {
            out.push(',');
        }
        out.push('\n');
    }
}

impl ExecutionTrace {
    /// Emits a Lean theorem proving `checkTrace init events = true` via kernel `decide`.
    ///
    /// Traces longer than `LEAN_TRACE_CHUNK_SIZE` are split into bounded 250-event chunks
    /// proved step-by-step via `runTrace s_i chunk_i = some s_{i+1} := by decide` and chained
    /// with `checkTraceChunks_cons` / `checkTraceChunks_nil`, which `checkTraceChunks_eq_checkTrace`
    /// proves equal to flat `checkTrace`.
    #[must_use]
    pub fn to_lean_theorem(&self, name: &str) -> String {
        let mut out = String::new();
        if self.events.len() <= LEAN_TRACE_CHUNK_SIZE {
            let _ = writeln!(
                out,
                "theorem {name} : checkTrace (TraceState.init {} {} {}) [",
                self.init_frame_depth, self.init_owner, self.init_fiber
            );
            write_event_list(&mut out, &self.events);
            out.push_str("] = true := by decide\n");
            return out;
        }
        let mut st = MirrorState::init(self.init_frame_depth, self.init_owner, self.init_fiber);
        let mut chunk_names = Vec::new();
        let mut step_names = Vec::new();
        for (idx, chunk) in self.events.chunks(LEAN_TRACE_CHUNK_SIZE).enumerate() {
            let start_expr = if idx == 0 {
                format!(
                    "(TraceState.init {} {} {})",
                    self.init_frame_depth, self.init_owner, self.init_fiber
                )
            } else {
                st.format_lean()
            };
            for &ev in chunk {
                st.advance(ev);
            }
            let end_expr = st.format_lean();
            let chunk_name = format!("{name}_c{idx}");
            let step_name = format!("{name}_s{idx}");
            let _ = writeln!(out, "private def {chunk_name} : List TraceEvent := [");
            write_event_list(&mut out, chunk);
            out.push_str("]\n");
            let _ = writeln!(
                out,
                "private theorem {step_name} : runTrace {start_expr} {chunk_name} = some {end_expr} := by decide\n"
            );
            chunk_names.push(chunk_name);
            step_names.push(step_name);
        }
        let mut proof = String::from("checkTraceChunks_nil rfl");
        for step_name in step_names.iter().rev() {
            proof = format!("checkTraceChunks_cons {step_name} ({proof})");
        }
        let _ = writeln!(
            out,
            "theorem {name} : checkTraceChunks (TraceState.init {} {} {}) [{}] = true :=\n  {proof}\n",
            self.init_frame_depth,
            self.init_owner,
            self.init_fiber,
            chunk_names.join(", "),
        );
        out
    }

    /// Emits a standalone Lean file importing `Formal.MemoryMachine.Trace` for a batch of traces.
    #[must_use]
    pub fn render_lean_batch(entries: &[(&str, &Self)]) -> String {
        let mut out = String::from(
            "import Formal.MemoryMachine.Trace\n\n\
             set_option maxRecDepth 200000\n\
             set_option maxHeartbeats 2000000\n\n\
             open Flick.MemoryMachine\n\n",
        );
        for (name, trace) in entries {
            out.push_str(&trace.to_lean_theorem(name));
            out.push('\n');
        }
        out
    }
}
