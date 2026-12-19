// Reference step-trace recorder and traced execution entrypoints (#979).

use crate::lean_rules::{
    ExecutionTrace, LeanRule, TraceEvent, lean_rule_for_exit, lean_rule_for_instruction,
    lean_rule_for_operation,
};

#[derive(Debug, Clone, Copy)]
struct TraceSnap {
    frame_depth: usize,
    owner: usize,
    handler_depth: usize,
    had_failure: bool,
}

#[derive(Debug, Clone, Copy)]
struct TraceAfter {
    frame: usize,
    owner: usize,
    handler: usize,
    fiber: usize,
    live: usize,
    detail: usize,
    unwinding: bool,
}

struct TraceRecorder {
    init_frame_depth: usize,
    init_owner: usize,
    init_fiber: usize,
    events: Vec<TraceEvent>,
    next_fin_id: usize,
    owner_fin_stacks: BTreeMap<usize, Vec<usize>>,
    closing_fin_stacks: BTreeMap<usize, Vec<usize>>,
    closed_owners: BTreeSet<usize>,
    /// Tracks the last committed `(frame, owner, handler, fiber)` state so
    /// composite sub-events stay strictly continuous for Lean's `checkTrace`.
    cursor_frame: usize,
    cursor_owner: usize,
    cursor_handler: usize,
    cursor_fiber: usize,
    cursor_unwinding: bool,
    step_subevent_emitted: bool,
}

impl TraceRecorder {
    fn new(init_frame_depth: usize, init_owner: usize, init_fiber: usize) -> Self {
        Self {
            init_frame_depth,
            init_owner,
            init_fiber,
            events: Vec::new(),
            next_fin_id: 1,
            owner_fin_stacks: BTreeMap::new(),
            closing_fin_stacks: BTreeMap::new(),
            closed_owners: BTreeSet::new(),
            cursor_frame: init_frame_depth,
            cursor_owner: init_owner,
            cursor_handler: 0,
            cursor_fiber: init_fiber,
            cursor_unwinding: false,
            step_subevent_emitted: false,
        }
    }

    fn emit(&mut self, rule: LeanRule, after: TraceAfter) {
        self.events.push(TraceEvent {
            rule,
            frame_before: self.cursor_frame,
            frame_after: after.frame,
            owner_before: self.cursor_owner,
            owner_after: after.owner,
            handler_before: self.cursor_handler,
            handler_after: after.handler,
            fiber_before: self.cursor_fiber,
            fiber_after: after.fiber,
            live_after: after.live,
            detail: after.detail,
        });
        self.cursor_frame = after.frame;
        self.cursor_owner = after.owner;
        self.cursor_handler = after.handler;
        self.cursor_fiber = after.fiber;
        self.cursor_unwinding = after.unwinding;
    }

    fn into_trace(self) -> ExecutionTrace {
        ExecutionTrace {
            init_frame_depth: self.init_frame_depth,
            init_owner: self.init_owner,
            init_fiber: self.init_fiber,
            events: self.events,
        }
    }
}

impl Machine<'_, '_> {
    fn trace_snap(&self) -> Option<TraceSnap> {
        self.trace.as_ref().map(|_| TraceSnap {
            frame_depth: self.frames.len(),
            owner: self.current_owner,
            handler_depth: self.activations.len(),
            had_failure: self.failure.is_some(),
        })
    }

    fn trace_after(&self, owner: usize, detail: usize, unwinding: bool) -> TraceAfter {
        TraceAfter {
            frame: self.frames.len(),
            owner,
            handler: self.activations.len(),
            fiber: self.active_fiber,
            live: self.heap.stats().live_objects,
            detail,
            unwinding,
        }
    }

    fn trace_register_finalizer(&mut self, owner: usize, rule: LeanRule) {
        let base = self.trace_after(owner, 0, false);
        if let Some(rec) = self.trace.as_mut() {
            if rec.closed_owners.contains(&owner) {
                return;
            }
            let fin_id = rec.next_fin_id;
            rec.next_fin_id += 1;
            rec.owner_fin_stacks.entry(owner).or_default().push(fin_id);
            if rec.cursor_owner == owner && !rec.cursor_unwinding {
                rec.emit(
                    rule,
                    TraceAfter {
                        detail: fin_id,
                        ..base
                    },
                );
                rec.step_subevent_emitted = true;
            }
        }
    }

    fn trace_snapshot_owner_fins(&mut self, owner: usize) {
        if let Some(rec) = self.trace.as_mut() {
            let stack = rec.owner_fin_stacks.remove(&owner).unwrap_or_default();
            rec.closing_fin_stacks.insert(owner, stack);
        }
    }

    fn trace_pop_finalizer(&mut self, owner: usize) {
        let base = self.trace_after(owner, 0, false);
        // A finalizer popped while the trace is elsewhere, as when an abort
        // discards the scope, is emitted when the owner retires instead.
        if let Some(rec) = self.trace.as_mut()
            && rec.cursor_owner == owner
            && !rec.closed_owners.contains(&owner)
            && let Some(fin_id) = rec.closing_fin_stacks.get_mut(&owner).and_then(Vec::pop)
        {
            rec.emit(
                LeanRule::ScopeCloseFinalizer,
                TraceAfter {
                    detail: fin_id,
                    ..base
                },
            );
            rec.step_subevent_emitted = true;
        }
    }

    fn trace_retire_owner(&mut self, owner: usize, next_owner: usize, resuming_unwind: bool) {
        let base_owner = self.trace_after(owner, 0, false);
        let base_next = self.trace_after(next_owner, usize::from(resuming_unwind), resuming_unwind);
        if let Some(rec) = self.trace.as_mut() {
            if rec.closed_owners.contains(&owner) {
                return;
            }
            let rem_closing = rec.closing_fin_stacks.remove(&owner).unwrap_or_default();
            for fin_id in rem_closing.into_iter().rev() {
                if rec.cursor_owner == owner {
                    rec.emit(
                        LeanRule::ScopeCloseFinalizer,
                        TraceAfter {
                            detail: fin_id,
                            ..base_owner
                        },
                    );
                }
            }
            let rem_open = rec.owner_fin_stacks.remove(&owner).unwrap_or_default();
            for fin_id in rem_open.into_iter().rev() {
                if rec.cursor_owner == owner {
                    rec.emit(
                        LeanRule::ScopeCloseFinalizer,
                        TraceAfter {
                            detail: fin_id,
                            ..base_owner
                        },
                    );
                }
            }
            if rec.cursor_owner == owner {
                rec.closed_owners.insert(owner);
                rec.emit(LeanRule::ScopeRetireArenas, base_next);
                rec.step_subevent_emitted = true;
            }
        }
    }

    fn trace_finish_step(&mut self, rule: LeanRule, snap: Option<TraceSnap>) {
        let Some(snap) = snap else {
            return;
        };
        let now_unwinding = self.failure.is_some();
        let after = self.trace_after(self.current_owner, 0, now_unwinding);
        if let Some(rec) = self.trace.as_mut() {
            if rec.step_subevent_emitted {
                rec.step_subevent_emitted = false;
                if rec.cursor_frame != after.frame
                    || rec.cursor_owner != after.owner
                    || rec.cursor_handler != after.handler
                    || rec.cursor_fiber != after.fiber
                    || rec.cursor_unwinding != now_unwinding
                {
                    let sync_rule = if now_unwinding && !rec.cursor_unwinding {
                        LeanRule::IntrinsicRaise
                    } else if !now_unwinding && rec.cursor_unwinding {
                        LeanRule::DiscardDone
                    } else if after.frame > rec.cursor_frame {
                        LeanRule::OpApply
                    } else {
                        LeanRule::DiscardFrame
                    };
                    rec.emit(
                        sync_rule,
                        TraceAfter {
                            detail: usize::from(now_unwinding),
                            ..after
                        },
                    );
                }
                return;
            }
            let effective_rule = if !snap.had_failure && now_unwinding {
                match rule {
                    LeanRule::IntrinsicRaise
                    | LeanRule::IntrinsicEffectDie
                    | LeanRule::IntrinsicFailureRethrow
                    | LeanRule::IntrinsicMatchFail
                    | LeanRule::DefectRaise
                    | LeanRule::ControlResumeTwice => rule,
                    _ => LeanRule::DefectRaise,
                }
            } else if (matches!(rule, LeanRule::OpHandle) && after.handler != snap.handler_depth + 1)
                || (matches!(
                    rule,
                    LeanRule::IntrinsicScopeRun | LeanRule::IntrinsicLayerRun
                ) && (after.owner == snap.owner || rec.closed_owners.contains(&after.owner)))
            {
                LeanRule::OpApply
            } else if is_local_same_frame_rule(rule)
                && (after.frame != snap.frame_depth || after.owner != snap.owner)
            {
                LeanRule::OpCall
            } else {
                rule
            };
            let detail = match effective_rule {
                LeanRule::UnwindScope | LeanRule::UnwindDiscontinue | LeanRule::DiscardDone => {
                    usize::from(now_unwinding)
                }
                _ => 0,
            };
            rec.emit(effective_rule, TraceAfter { detail, ..after });
        }
    }

    fn trace_finalize(&mut self, outcome: &ProgramOutcome) {
        let live_after = self.heap.stats().live_objects;
        let (rule, final_live) = match outcome {
            ProgramOutcome::Returned(val) => {
                let outcome_roots = usize::from(val.object_id().is_some());
                (LeanRule::HaltOk, live_after.saturating_sub(outcome_roots))
            }
            ProgramOutcome::Raised(_) | ProgramOutcome::Failed(_) => (LeanRule::HaltRaised, 0),
            ProgramOutcome::Fault(_) => (LeanRule::HaltFault, 0),
        };
        if let Some(rec) = self.trace.as_mut() {
            let after = TraceAfter {
                frame: 0,
                owner: rec.cursor_owner,
                handler: 0,
                fiber: rec.cursor_fiber,
                live: final_live,
                detail: 0,
                unwinding: false,
            };
            rec.emit(rule, after);
        }
    }
}

const fn is_local_same_frame_rule(rule: LeanRule) -> bool {
    matches!(
        rule,
        LeanRule::InstrDup
            | LeanRule::InstrDrop
            | LeanRule::ExitBranchTrue
            | LeanRule::ExitBranchFalse
            | LeanRule::OpLiteral
            | LeanRule::OpConstruct
            | LeanRule::OpConstructWithDicts
            | LeanRule::OpProject
            | LeanRule::OpRecord
            | LeanRule::OpMatch
            | LeanRule::OpUpdate
            | LeanRule::OpClosure
            | LeanRule::OpTask
            | LeanRule::OpReadOwnerEvidence
            | LeanRule::OpBinary
            | LeanRule::OpNot
            | LeanRule::OpNeg
            | LeanRule::OpDropReuse
            | LeanRule::OpReuse
            | LeanRule::OpReuseWithDicts
            | LeanRule::OpReuseRecord
            | LeanRule::OpBoxAggregate
            | LeanRule::OpUnboxBorrow
            | LeanRule::OpUnboxConsume
            | LeanRule::OpServiceTag
            | LeanRule::OpDictionary
            | LeanRule::OpStructure
            | LeanRule::OpRecoveryResult
            | LeanRule::OpVarMake
            | LeanRule::OpVarGet
            | LeanRule::OpVarSet
            | LeanRule::OpGenerateLazy
            | LeanRule::OpLabel
            | LeanRule::IntrinsicRefMake
            | LeanRule::IntrinsicRefGet
            | LeanRule::IntrinsicRefSet
            | LeanRule::IntrinsicRefSame
            | LeanRule::IntrinsicScopeCurrent
            | LeanRule::IntrinsicArenaMake
            | LeanRule::IntrinsicArenaAlloc
            | LeanRule::IntrinsicArenaGet
            | LeanRule::IntrinsicLazyMake
            | LeanRule::IntrinsicLayerSucceed
            | LeanRule::IntrinsicLayerMerge
            | LeanRule::IntrinsicPure
    )
}

fn execute_traced_inner(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
    main_stage: MainStage,
) -> (ExecutionReport, ExecutionTrace) {
    let arguments = match prepare_arguments(heap, program, entry, arguments) {
        Ok(arguments) => arguments,
        Err(error) => {
            let mut rec = TraceRecorder::new(0, 0, 1);
            rec.emit(
                LeanRule::HaltFault,
                TraceAfter {
                    frame: 0,
                    owner: 0,
                    handler: 0,
                    fiber: 1,
                    live: 0,
                    detail: 0,
                    unwinding: false,
                },
            );
            return (
                ExecutionReport {
                    outcome: ProgramOutcome::Fault(error),
                    stdout: String::new(),
                    stderr: String::new(),
                },
                rec.into_trace(),
            );
        }
    };
    let execution = next_execution_id();
    let mut machine = Machine::new(heap, program, execution, arguments, fuel, main_stage);
    let init_res = machine.global(entry, None);
    machine.trace = Some(TraceRecorder::new(
        machine.frames.len(),
        machine.current_owner,
        machine.active_fiber,
    ));
    let result = init_res.and_then(|()| machine.run());
    let outcome = machine.finish(result);
    machine.trace_finalize(&outcome);
    let trace = machine
        .trace
        .take()
        .expect("trace recorder installed")
        .into_trace();
    (
        ExecutionReport {
            outcome,
            stdout: machine.stdout,
            stderr: machine.stderr,
        },
        trace,
    )
}

/// Executes a memory-IR program entry point and records a Lean-checkable step trace.
pub fn execute_program_traced(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
) -> (ExecutionReport, ExecutionTrace) {
    execute_traced_inner(heap, program, entry, arguments, fuel, MainStage::Done)
}

/// Executes the main apply/await protocol and records a Lean-checkable step trace.
pub fn execute_main_program_traced(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
) -> (ExecutionReport, ExecutionTrace) {
    execute_traced_inner(heap, program, entry, vec![], fuel, MainStage::Function)
}

/// Executes a rooted main program (with `Σ₀` root layer) and records a Lean-checkable step trace.
pub fn execute_rooted_main_program_traced(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
) -> (ExecutionReport, ExecutionTrace) {
    if !program.globals.iter().any(|global| &global.name == entry) {
        let mut rec = TraceRecorder::new(0, 0, 1);
        rec.emit(
            LeanRule::HaltFault,
            TraceAfter {
                frame: 0,
                owner: 0,
                handler: 0,
                fiber: 1,
                live: 0,
                detail: 0,
                unwinding: false,
            },
        );
        return (
            ExecutionReport {
                outcome: ProgramOutcome::Fault(Error::UnknownGlobal(entry.clone())),
                stdout: String::new(),
                stderr: String::new(),
            },
            rec.into_trace(),
        );
    }
    let stage = MainStage::Root {
        main: entry.clone(),
        eager_inits: VecDeque::new(),
    };
    execute_traced_inner(heap, program, root, vec![], fuel, stage)
}
