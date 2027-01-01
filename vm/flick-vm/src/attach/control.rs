//! Control of a running `main` by the attached client: breakpoints, pauses
//! and steps of the whole program.
//!
//! Attaching gives no control; the client claims it with `debug/claim`. There
//! is one attached client at a time, so one controller. The program waits
//! only while its controller is there: when the client leaves, the host
//! withdraws control or a pause gets no command for too long, the breakpoints
//! go away and the program runs on from where it stopped.

use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

use flick_core::repl::debug_command::{BreakTarget, DebugCommand, Resume};
use serde_json::Value;

use super::config::{AttachDiagnosticEvent, AttachSource};
use super::handler::{ERR_EXECUTION, ERR_INVALID_PARAMS};
use super::server::AttachServer;
use super::wire::{
    AttachClaimResult, AttachDebugReply, AttachDebugRequest, AttachMachine, AttachMachineSource,
    AttachRunState,
};
use crate::debug::{BreakpointSpec, DebugSnapshot, MachineStep, StepMode, StopReason, machines};
use crate::repl_host::{DebugSourceInfo, ReplHostDebugger, resolve_qualified_break_target};
use crate::session::VmSession;

/// The error of a request that needs control the client does not have.
pub const ERR_NO_CONTROL: i64 = -32011;
/// The program has ended while the client controlled it.
pub const ERR_PROGRAM_ENDED: i64 = -32012;

/// A stop of `main`.
struct Pause {
    /// The last request of the controller, or the stop when none came since.
    since: Instant,
    report: String,
    step: Option<Box<MachineStep>>,
}

/// The control of one run of `main`.
pub(super) struct Control<'a> {
    server: &'a AttachServer,
    /// The host process was asked to end, which a pause must not hold up.
    process_interrupt: Option<Arc<AtomicBool>>,
    /// The breakpoints of the controller; `None` without one.
    debugger: Option<ReplHostDebugger>,
    pause: Option<Pause>,
    mode: StepMode,
    /// The controller asked for a pause: `main` stops before the next line
    /// that it runs, or where it waits.
    pausing: bool,
    /// What `main` stops on differs from what its task was given.
    unarmed: bool,
    /// Why the client lost control, until it asks.
    lost: Option<(i64, String)>,
}

impl<'a> Control<'a> {
    pub(super) const fn new(
        server: &'a AttachServer,
        process_interrupt: Option<Arc<AtomicBool>>,
    ) -> Self {
        Self {
            server,
            process_interrupt,
            debugger: None,
            pause: None,
            mode: StepMode::Continue,
            pausing: false,
            unarmed: false,
            lost: None,
        }
    }

    /// Answers a `debug/…` request.
    pub(super) fn answer(
        &mut self,
        session: &mut VmSession,
        method: &str,
        params: &Value,
    ) -> Result<Value, (i64, String)> {
        match method {
            "debug/claim" => {
                let claimed = self.claim(session)?;
                return serde_json::to_value(claimed).map_err(|e| (ERR_EXECUTION, e.to_string()));
            }
            "debug/release" => self.release(session, "its client gave it back"),
            "debug/state" => {}
            _ => {
                let request: AttachDebugRequest = serde_json::from_value(params.clone())
                    .map_err(|e| (ERR_INVALID_PARAMS, e.to_string()))?;
                let output = self.command(session, request.command)?;
                return self.reply(Some(output));
            }
        }
        if method == "debug/state"
            && let Some(lost) = self.lost.take()
        {
            return Err(lost);
        }
        self.reply(None)
    }

    /// The controller is at work, so the pause goes on.
    pub(super) fn heard(&mut self) {
        if let Some(pause) = &mut self.pause {
            pause.since = Instant::now();
        }
    }

    fn reply(&self, output: Option<String>) -> Result<Value, (i64, String)> {
        let state = match &self.pause {
            Some(pause) => AttachRunState::Paused {
                report: pause.report.clone(),
                step: pause.step.clone(),
                location: (self.debugger.as_ref())
                    .and_then(|debugger| debugger.location().map(str::to_owned)),
            },
            None => AttachRunState::Running,
        };
        let output = output.filter(|text| !text.is_empty());
        serde_json::to_value(AttachDebugReply { output, state })
            .map_err(|e| (ERR_EXECUTION, e.to_string()))
    }

    fn claim(&mut self, session: &mut VmSession) -> Result<AttachClaimResult, (i64, String)> {
        if !self.server.control_allowed() {
            let why = "this program lets no client control it".to_owned();
            return Err((ERR_NO_CONTROL, why));
        }
        let sources = self.server.config().sources();
        if self.debugger.is_none() {
            let mut debugger = ReplHostDebugger::default();
            debugger.set_sources(session, sources.iter().map(AttachSource::info));
            self.debugger = Some(debugger);
            self.lost = None;
            self.report(&AttachDiagnosticEvent::ControlTaken);
        }
        Ok(AttachClaimResult {
            pause_seconds: self.server.config().pause_limit().as_secs(),
            lines: !sources.is_empty(),
            machines: (machines(session.program.program()).into_iter())
                .map(|module| AttachMachine {
                    source: (sources.iter().find(|source| source.module == module))
                        .map(AttachSource::text_of),
                    module,
                })
                .collect(),
        })
    }

    fn command(
        &mut self,
        session: &mut VmSession,
        command: DebugCommand,
    ) -> Result<String, (i64, String)> {
        let refused = |why: String| (ERR_EXECUTION, why);
        let paused = self.pause.is_some();
        let Some(debugger) = &mut self.debugger else {
            let never = || (ERR_NO_CONTROL, "claim control first".to_owned());
            return Err(self.lost.take().unwrap_or_else(never));
        };
        let changed = match command {
            DebugCommand::Pause => {
                if !paused {
                    self.pausing = true;
                    self.mode = StepMode::Into;
                    self.unarmed = true;
                }
                return Ok(String::new());
            }
            DebugCommand::Resume(Resume::Continue) if !paused => return Ok(String::new()),
            DebugCommand::Resume(resume) if paused => {
                self.mode = debugger.leave(resume, || snapshot(session, 0));
                self.pause = None;
                String::new()
            }
            DebugCommand::Break(target) => {
                let spec = resolve(self.server.config().sources(), &target);
                (debugger.add(session, target, spec)).map_err(refused)?
            }
            DebugCommand::Breaks => return Ok(debugger.breakpoints().list()),
            DebugCommand::Delete(id) => debugger.delete(session, id).map_err(refused)?,
            DebugCommand::Abort => {
                let why = "`:abort` ends a phrase; `:continue` lets the program run on";
                return Err(refused(why.to_owned()));
            }
            DebugCommand::Stack { .. } | DebugCommand::Frame(_) | DebugCommand::Locals
                if paused =>
            {
                return snapshot(session, debugger.frame())
                    .ok_or_else(|| "the program has no frame".to_owned())
                    .and_then(|snapshot| debugger.view(&command, &snapshot))
                    .map_err(refused);
            }
            _ => return Err(refused("the program is not paused".to_owned())),
        };
        self.unarmed = true;
        Ok(changed)
    }

    /// Whether `main` waits for its controller. Ends the control that nobody
    /// may keep any longer.
    pub(super) fn holds(&mut self, session: &mut VmSession) -> bool {
        if self.debugger.is_none() {
            return false;
        }
        if !self.server.control_allowed() {
            self.release(session, "the program withdrew it");
        } else if let Some(pause) = &self.pause {
            let limit = self.server.config().pause_limit();
            if (self.process_interrupt.as_ref()).is_some_and(|asked| asked.load(Ordering::Acquire))
            {
                self.release(session, "the program was asked to end");
            } else if pause.since.elapsed() >= limit {
                let limit = limit.as_secs();
                let why = format!("no command came for {limit} s while the program was paused");
                self.release(session, &why);
            }
        }
        self.pause.is_some()
    }

    /// Ends the control, if there is one: `main` runs on without a breakpoint.
    pub(super) fn release(&mut self, session: &mut VmSession, why: &str) {
        let Some(mut debugger) = self.debugger.take() else {
            return;
        };
        debugger.clear(session);
        self.pause = None;
        self.pausing = false;
        self.mode = StepMode::Continue;
        self.unarmed = true;
        let told = format!("the control of the program ended: {why}");
        self.lost = Some((ERR_NO_CONTROL, told));
        self.report(&AttachDiagnosticEvent::ControlEnded {
            reason: why.to_owned(),
        });
    }

    /// Ends the control with `main`.
    pub(super) fn program_ended(&mut self, session: &mut VmSession) {
        self.release(session, "the program ended");
        if let Some((code, _)) = &mut self.lost {
            *code = ERR_PROGRAM_ENDED;
        }
    }

    /// Whether the client has yet to hear why it lost control.
    pub(super) const fn has_news(&self) -> bool {
        self.lost.is_some()
    }

    /// The client has left; the next one starts without its messages.
    pub(super) fn client_left(&mut self, session: &mut VmSession) {
        self.release(session, "its client left");
        self.lost = None;
    }

    /// The loaded code changed, so the breakpoints have other places in it.
    pub(super) const fn code_changed(&mut self) {
        self.unarmed = true;
    }

    /// Gives `main` what it stops on before its next slice.
    pub(super) fn arm(&mut self, session: &mut VmSession) {
        if !self.unarmed {
            return;
        }
        let Some(mut task) = session.active_main.take() else {
            return;
        };
        if let Some(slot) = task.debug_slot() {
            // The task keeps a debugger for the slice that leaves a stop,
            // though nothing else may stop it.
            self.unarmed = slot.as_deref().is_some_and(|run| run.stop().is_some());
            *slot = session.debug_run_for(slot.take(), self.mode);
        }
        session.active_main = Some(task);
    }

    /// Pauses when the last slice ended at a stop.
    pub(super) fn after_slice(&mut self, session: &VmSession) {
        if self.debugger.is_none() {
            return;
        }
        let stop = (session.active_main.as_ref())
            .and_then(|task| task.debug_run()?.stop())
            .cloned();
        if let Some(stop) = stop {
            self.stop(session, &stop);
        }
    }

    /// Pauses a program that waits, and so gets to no line, when it is asked to.
    pub(super) fn after_wait(&mut self, session: &VmSession) {
        self.after_slice(session);
        if self.pausing {
            self.stop(session, &StopReason::Step);
        }
    }

    fn stop(&mut self, session: &VmSession, reason: &StopReason) {
        let Some(debugger) = &mut self.debugger else {
            return;
        };
        self.pausing = false;
        let snapshot = snapshot(session, 0).unwrap_or_default();
        let stop = debugger.record_stop(reason, &snapshot, "");
        let report = if snapshot.frames.is_empty() {
            "stopped while the program waits".to_owned()
        } else {
            stop.report
        };
        self.mode = StepMode::Continue;
        self.pause = Some(Pause {
            since: Instant::now(),
            report,
            step: stop.step,
        });
        self.report(&AttachDiagnosticEvent::Paused {
            location: stop.location,
        });
    }

    fn report(&self, event: &AttachDiagnosticEvent) {
        self.server.diagnostics().on_event(event);
    }
}

fn snapshot(session: &VmSession, frame: usize) -> Option<DebugSnapshot> {
    let limited = session.sandbox.limits.fuel.is_some();
    let task = session.active_main.as_ref()?;
    task.debug_snapshot(&session.heap, session.program.program(), frame, limited)
}

/// What `target` names; the client has qualified its names already.
fn resolve(
    sources: &[AttachSource],
    target: &BreakTarget,
) -> Result<Option<BreakpointSpec>, String> {
    let BreakTarget::Line { file, line } = target else {
        return resolve_qualified_break_target(target);
    };
    if sources.is_empty() {
        return Err("the program was started without its sources, so it has no lines".to_owned());
    }
    let source = (sources.iter())
        .find(|source| Path::new(&source.path).ends_with(file))
        .ok_or_else(|| format!("no module of the program was read from `{file}`"))?;
    Ok(Some(BreakpointSpec::Line {
        module: source.module.clone(),
        file: source.file,
        line: *line,
    }))
}

impl AttachSource {
    fn text_of(&self) -> AttachMachineSource {
        AttachMachineSource {
            path: self.path.clone(),
            digest: self.digest.clone(),
        }
    }

    fn info(&self) -> DebugSourceInfo {
        DebugSourceInfo {
            file: self.file,
            path: self.path.clone(),
            starts: self.starts.clone(),
            input: None,
        }
    }
}
