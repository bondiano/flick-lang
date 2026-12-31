//! Stops at the steps of a `machine` block: before a step is decided, and
//! when its decision returns.
//!
//! Every step, one of an internal event too, is one call of a function the
//! block generates, `State -> input -> decision`. A stop shows what that call
//! got and gave, read from its frame.

use flick_core::ir::memory::{
    CodeId, DebugFunctionKind, Exit, Instruction, MemorySpan, Name, Operation, Program,
};
use flick_core::repl::{PrintOptions, PrintableValue, format_printable};

use super::{Armed, BreakpointId, Site, StopReason, preview};

/// The value of a block, whose type has the label `machine`: how tools name
/// it. Its code runs in no step, so the program may lack it.
const MACHINE: &str = "State$machine";

/// The functions of a block that decide a step, as `plugins/machine` names
/// them, the one that calls the others first. The label is on the value
/// above and does not lead to them.
const DECIDERS: [&str; 3] = ["State$select", "State$decide", "step"];

const MAX_VALUE_CHARS: usize = 120;

/// What asked a machine for a step.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InputKind {
    Event,
    /// The result of a command the machine asked for.
    Completion,
    /// An event the machine raised itself.
    Internal,
}

/// A state as the machine's own types write it: `Writing { bytes = 3 }`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineState {
    pub phase: String,
    /// The shared data, in a machine that has such.
    pub data: Option<String>,
}

/// What a step came to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Decision {
    Accepted {
        state: MachineState,
        commands: Vec<String>,
        /// The internal events the machine takes next, in their order.
        raised: Vec<String>,
    },
    Refused {
        reason: String,
    },
}

/// One step of a machine at a stop, its values in Flick syntax.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineStep {
    /// The value of the machine and its module.
    pub machine: Name,
    pub kind: InputKind,
    pub input: String,
    /// The state before the step; `None` when the rules do not read it.
    pub state: Option<MachineState>,
    /// `None` at the stop before the step is decided.
    pub decision: Option<Decision>,
    /// Where the block is.
    pub block: Option<MemorySpan>,
    /// The rule that decided, or the last one whose condition failed; `None`
    /// before the decision, and when no rule was for the input.
    pub rule: Option<MemorySpan>,
}

/// A value of the top frame that a machine breakpoint reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameValue {
    /// The value the closure that runs captured at this index.
    Capture(usize),
    /// Its argument.
    Argument,
    /// What the frame returns.
    Returned,
}

/// The code that decides the steps of a machine once it has both arguments.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Decider {
    pub code: CodeId,
    /// Which capture is the state.
    state: Option<usize>,
}

impl Decider {
    /// The decider of the block in `module`, which has at most one.
    ///
    /// # Errors
    /// `program` has no such code, or no debug names for `module`.
    pub fn of(program: &Program, module: &str) -> Result<Self, String> {
        let functions = &program.debug.functions;
        if !functions.values().any(|f| f.name.module == module)
            && program.globals.iter().any(|g| g.name.module == module)
        {
            return Err(format!("the code of `{module}` has no debug names"));
        }
        // `step` may be any function where there is no block. The compiler in
        // the browser keeps no types to tell by.
        let decides = |ty: &str| ty.contains("-> Machine.");
        (DECIDERS.iter())
            .find_map(|decider| {
                functions.iter().find(|(_, function)| {
                    function.kind == DebugFunctionKind::Entry
                        && function.name.module == module
                        && function.name.name == *decider
                        && function.result.as_deref().is_none_or(decides)
                })
            })
            .and_then(|(code, _)| Self::applied(program, *code))
            .ok_or_else(|| format!("no code in `{module}` decides the steps of a machine"))
    }

    /// The closure `entry` returns for its first argument, the state.
    fn applied(program: &Program, entry: CodeId) -> Option<Self> {
        let function = program.functions.get(&entry)?;
        let Exit::Return(result) = &function.body.exit else {
            return None;
        };
        let state = function.params.get(1)?;
        (function.body.instructions.iter()).find_map(|instruction| match instruction {
            Instruction::Let {
                binding,
                value: Operation::Closure { code, captures },
            } if binding == result => Some(Self {
                code: *code,
                state: captures.iter().position(|captured| captured == state),
            }),
            _ => None,
        })
    }
}

/// A step that has begun and not returned.
#[derive(Debug)]
struct Pending {
    breakpoint: BreakpointId,
    refused: bool,
    fiber: usize,
    /// The frame that returns the decision: a tail call keeps its depth.
    depth: usize,
    /// A failure unwound the fiber since its last instruction.
    unwound: bool,
    step: MachineStep,
}

/// The steps of machines that run in an evaluation.
#[derive(Debug, Default)]
pub(super) struct Steps(Vec<Pending>);

impl Steps {
    /// Forgets the steps of breakpoints that are gone.
    pub(super) fn retain(&mut self, armed: &[Armed]) {
        self.0.retain(|pending| {
            (armed.iter())
                .any(|a| matches!(a, Armed::Machine { id, .. } if *id == pending.breakpoint))
        });
    }

    pub(super) fn unwound(&mut self, fiber: usize) {
        for pending in self.0.iter_mut().filter(|p| p.fiber == fiber) {
            pending.unwound = true;
        }
    }

    /// The stop before the instruction at `site`, if a step begins or ends
    /// there. `span` is the source it runs, `None` for generated code.
    pub(super) fn before(
        &mut self,
        armed: &[Armed],
        site: &Site<'_>,
        span: Option<MemorySpan>,
        read: impl Fn(FrameValue) -> Option<PrintableValue>,
    ) -> Option<StopReason> {
        self.0.retain_mut(|pending| {
            if pending.fiber != site.fiber {
                return true;
            }
            // Where nothing unwound, a function that begins at the depth of
            // the step is a tail call of it, whose result is the decision.
            let replaced = pending.depth == site.depth && site.entry && pending.unwound;
            pending.unwound = false;
            if let (Some(span), Some(block)) = (span, pending.step.block)
                && span != block
                && span.file == block.file
                && (block.start..block.end).contains(&span.start)
            {
                pending.step.rule = Some(span);
            }
            pending.depth <= site.depth && !replaced
        });
        if site.entry
            && let Some(stop) = self.begin(armed, site, &read)
        {
            return Some(stop);
        }
        // A function the step ends with may only return, at its first instruction.
        if !site.returning || !(self.0.iter()).any(|p| p.ends_at(site)) {
            return None;
        }
        let decision = read(FrameValue::Returned).and_then(|value| Decision::read(&value));
        let refused = matches!(decision, Some(Decision::Refused { .. }));
        // No rule was for an input that is unhandled or came to a terminal state.
        let ruled = !matches!(&decision, Some(Decision::Refused { reason })
            if reason == "Unhandled" || reason == "Terminal");
        let ended: Vec<_> = self.0.extract_if(.., |p| p.ends_at(site)).collect();
        let at = ended.into_iter().find(|p| refused || !p.refused)?;
        Some(StopReason::Machine {
            breakpoint: at.breakpoint,
            step: Box::new(MachineStep {
                rule: at.step.rule.filter(|_| ruled),
                decision: Some(decision?),
                ..at.step
            }),
        })
    }

    fn begin(
        &mut self,
        armed: &[Armed],
        site: &Site<'_>,
        read: impl Fn(FrameValue) -> Option<PrintableValue>,
    ) -> Option<StopReason> {
        let mut first = None;
        for armed in armed {
            let Armed::Machine {
                id,
                module,
                decider,
                refused,
            } = armed
            else {
                continue;
            };
            if decider.code != site.code {
                continue;
            }
            let input = read(FrameValue::Argument)?;
            let (kind, input) = asked(&input);
            let state = decider.state.map(FrameValue::Capture).and_then(&read);
            let step = MachineStep {
                machine: Name::new(module, MACHINE),
                kind,
                input: shown(input),
                state: state.as_ref().map(MachineState::read),
                decision: None,
                block: site.prologue,
                rule: None,
            };
            if !refused && first.is_none() {
                first = Some(StopReason::Machine {
                    breakpoint: *id,
                    step: Box::new(step.clone()),
                });
            }
            self.0.push(Pending {
                breakpoint: *id,
                refused: *refused,
                fiber: site.fiber,
                depth: site.depth,
                unwound: false,
                step,
            });
        }
        first
    }
}

impl Pending {
    fn ends_at(&self, site: &Site<'_>) -> bool {
        self.fiber == site.fiber && self.depth == site.depth
    }
}

fn shown(value: &PrintableValue) -> String {
    let line = PrintOptions {
        width: usize::MAX,
        ..PrintOptions::plain()
    };
    preview(&format_printable(value, &line), MAX_VALUE_CHARS)
}

fn shown_items(value: &PrintableValue) -> Vec<String> {
    let PrintableValue::List { items, truncated } = value else {
        return Vec::new();
    };
    let more = (*truncated > 0).then(|| format!("… {truncated} more"));
    items.iter().map(shown).chain(more).collect()
}

/// The input of a step. A block with one kind of input has no wrapper.
fn asked(value: &PrintableValue) -> (InputKind, &PrintableValue) {
    if let PrintableValue::Constructor { name, fields } = value
        && let [input] = fields.as_slice()
    {
        match name.as_str() {
            "State$Asked" => return (InputKind::Event, input),
            "State$Done" => return (InputKind::Completion, input),
            "State$Told" => return (InputKind::Internal, input),
            _ => {}
        }
    }
    (InputKind::Event, value)
}

impl MachineState {
    fn read(value: &PrintableValue) -> Self {
        match value {
            PrintableValue::Constructor { name, fields } if name == "State$Make" => Self {
                phase: fields.first().map_or_default(shown),
                data: fields.get(1).map(shown),
            },
            _ => Self {
                phase: shown(value),
                data: None,
            },
        }
    }

    fn describe(&self) -> String {
        match &self.data {
            Some(data) => format!("{} {data}", self.phase),
            None => self.phase.clone(),
        }
    }
}

impl Decision {
    /// Reads a `Machine.Decision`, or the `Machine.Move` around one.
    fn read(value: &PrintableValue) -> Option<Self> {
        let PrintableValue::Constructor { name, fields } = value else {
            return None;
        };
        Some(match (name.as_str(), fields.as_slice()) {
            ("Moved", [decision, more]) => match Self::read(decision)? {
                Self::Accepted {
                    state, commands, ..
                } => Self::Accepted {
                    state,
                    commands,
                    raised: shown_items(more),
                },
                refused @ Self::Refused { .. } => refused,
            },
            ("Passed", [decision]) => Self::read(decision)?,
            ("Accepted", [state, commands]) => Self::Accepted {
                state: MachineState::read(state),
                commands: shown_items(commands),
                raised: Vec::new(),
            },
            ("Rejected", [reason]) => Self::Refused {
                reason: shown(reason),
            },
            _ => return None,
        })
    }
}

impl MachineStep {
    /// The step as a REPL prints it below `stopped at breakpoint 1`, with
    /// `block` and `rule` the places it shows for those.
    pub(super) fn describe(&self, block: Option<&str>, rule: Option<&str>) -> Vec<String> {
        let kind = match self.kind {
            InputKind::Event => "event",
            InputKind::Completion => "completion",
            InputKind::Internal => "internal event",
        };
        let moment = if self.decision.is_some() {
            "after"
        } else {
            "before"
        };
        let place = block.map_or_else(String::new, |place| format!(" ({place})"));
        let mut lines = vec![
            format!("{moment} a step of {}{place}", self.machine.module),
            format!("  {kind} {}", self.input),
        ];
        lines.extend((self.state.as_ref()).map(|state| format!("  state {}", state.describe())));
        match &self.decision {
            None => {}
            Some(Decision::Accepted {
                state,
                commands,
                raised,
            }) => {
                lines.push(format!("  accepted {}", state.describe()));
                for (what, items) in [("commands", commands), ("raised", raised)] {
                    if !items.is_empty() {
                        lines.push(format!("  {what} {}", items.join(", ")));
                    }
                }
            }
            Some(Decision::Refused { reason }) => lines.push(format!("  refused {reason}")),
        }
        lines.extend(rule.map(|rule| format!("  by the rule at {rule}")));
        lines
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const STEP: CodeId = 7;

    fn site(
        fiber: usize,
        depth: usize,
        code: CodeId,
        entry: bool,
        returning: bool,
    ) -> Site<'static> {
        Site {
            code,
            helper: false,
            entry,
            returning,
            span: None,
            prologue: None,
            fiber,
            depth,
            operation: None,
        }
    }

    fn con(name: &str, fields: Vec<PrintableValue>) -> PrintableValue {
        PrintableValue::Constructor {
            name: name.to_owned(),
            fields,
        }
    }

    /// Whether the run stops at `site`, in a program that only refuses.
    fn stops(steps: &mut Steps, site: &Site<'_>) -> bool {
        let armed = [Armed::Machine {
            id: 1,
            module: "Main".to_owned(),
            decider: Decider {
                code: STEP,
                state: None,
            },
            refused: true,
        }];
        let read = |value| {
            Some(match value {
                FrameValue::Returned => con("Rejected", vec![con("Unhandled", vec![])]),
                _ => con("Push", vec![]),
            })
        };
        steps.before(&armed, site, None, read).is_some()
    }

    #[test]
    fn a_decision_is_what_the_frame_of_the_step_returns() {
        let mut steps = Steps::default();
        assert!(!stops(&mut steps, &site(1, 2, STEP, true, false)));
        assert!(
            !stops(&mut steps, &site(1, 3, 8, false, true)),
            "a call in it"
        );
        assert!(
            !stops(&mut steps, &site(2, 2, 8, false, true)),
            "another fiber"
        );
        assert!(
            stops(&mut steps, &site(1, 2, 9, true, true)),
            "a tail call returns for the step"
        );
        assert!(!stops(&mut steps, &site(1, 2, 9, false, true)), "once");
    }

    #[test]
    fn a_step_a_failure_unwound_has_no_decision() {
        let mut steps = Steps::default();
        assert!(!stops(&mut steps, &site(1, 2, STEP, true, false)));
        steps.unwound(2);
        assert!(
            !stops(&mut steps, &site(1, 2, 8, true, false)),
            "a tail call"
        );
        steps.unwound(1);
        assert!(
            !stops(&mut steps, &site(1, 3, 8, true, true)),
            "caught in it"
        );
        steps.unwound(1);
        assert!(
            !stops(&mut steps, &site(1, 2, 8, true, false)),
            "caught around it"
        );
        assert!(!stops(&mut steps, &site(1, 2, 8, false, true)));
    }
}
