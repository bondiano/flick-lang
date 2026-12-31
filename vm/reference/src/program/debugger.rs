// The debugger's checks inside the Reference slice loop, and read-only
// snapshots of a suspended Reference evaluation with named locals.

/// Instructions of `block` and its branches, in the pre-order `op_spans` uses.
fn preorder_len(block: &Block) -> usize {
    block.instructions.len()
        + match &block.exit {
            Exit::Branch { then_, else_, .. } => preorder_len(then_) + preorder_len(else_),
            Exit::Return(_) => 0,
        }
}

impl BlockLoc {
    fn branches(&self) -> impl Iterator<Item = bool> + '_ {
        (0..self.path.len)
            .map(|idx| ((self.path.bits >> idx) & 1) != 0)
            .chain(self.path.overflow.iter().copied())
    }

    fn is_root(&self) -> bool {
        self.path.len == 0
    }

    /// Visits the blocks from the function body to this one, with the
    /// pre-order index of each block's first instruction.
    fn walk<'p>(&self, program: &'p Program, mut visit: impl FnMut(&'p Block, usize)) {
        let Some(function) = program.functions.get(&self.code) else {
            return;
        };
        let mut block = &function.body;
        let mut base = 0;
        for take_then in self.branches() {
            visit(block, base);
            let Exit::Branch { then_, else_, .. } = &block.exit else {
                return;
            };
            base += block.instructions.len();
            block = if take_then {
                then_
            } else {
                base += preorder_len(then_);
                else_
            };
        }
        visit(block, base);
    }

    /// The pre-order index of instruction `at` of this block.
    fn preorder(&self, program: &Program, at: usize) -> usize {
        let mut index = at;
        self.walk(program, |_, base| index = base + at);
        index
    }
}

use flick_vm_kernel::debug::{
    DebugHost, debug_saw_failure, debug_stops_before_with, debug_stops_on_failure,
};

impl DebugHost for Machine<'_, '_> {
    type Id = ObjectId;
    type Val = Value;
    type Cause = CauseToken;
    type Heap = Heap;

    fn take_debug_run(&mut self) -> Option<Box<DebugRun>> {
        self.debug.take()
    }

    fn set_debug_run(&mut self, run: Option<Box<DebugRun>>) {
        self.debug = run;
    }

    fn debug_run(&self) -> Option<&DebugRun> {
        self.debug.as_deref()
    }

    fn debug_run_mut(&mut self) -> Option<&mut DebugRun> {
        self.debug.as_deref_mut()
    }

    fn failure_cause(&self) -> Option<&CauseToken> {
        self.failure.as_ref()
    }

    fn debug_heap(&self) -> &Heap {
        self.heap
    }

    fn debug_fiber(&self) -> usize {
        self.active_fiber
    }
}

impl Machine<'_, '_> {
    /// Whether the attached debugger stops before the top frame's next
    /// instruction, which has not run then.
    #[inline(never)]
    fn debug_stops_before(&mut self) -> bool {
        debug_stops_before_with(self, |run, this| {
            let program = this.program;
            let frame = this.frames.last().expect("running frame");
            let block = frame.block.resolve(program).ok();
            let instruction = block.and_then(|block| block.instructions.get(frame.at));
            let operation = match instruction {
                Some(Instruction::Let {
                    value: Operation::Perform { effect, op, .. },
                    ..
                }) => Some((effect.as_str(), op.as_str())),
                _ => None,
            };
            let span = instruction.and_then(|_| {
                let index = frame.block.preorder(program, frame.at);
                program.op_spans.get(&(frame.block.code, index)).copied()
            });
            let function = program.debug.functions.get(&frame.block.code);
            let returned = match block.map(|block| &block.exit) {
                Some(Exit::Return(local)) if instruction.is_none() => {
                    frame.locals.peek(*local).ok()
                }
                _ => None,
            };
            let site = Site {
                code: frame.block.code,
                helper: program.debug.is_helper(frame.block.code),
                prologue: function.and_then(|function| function.span),
                entry: frame.block.is_root() && frame.at == 0,
                returning: returned.is_some(),
                span,
                fiber: this.active_fiber,
                depth: this.frames.len(),
                operation,
            };
            let read = |value| {
                let parameter = |at: usize| {
                    let params = &program.functions.get(&frame.block.code)?.params;
                    frame.locals.peek(*params.get(at)?).ok()
                };
                let value = match value {
                    FrameValue::Capture(index) => this.heap.field(parameter(0)?, index).ok()?,
                    FrameValue::Argument => parameter(1)?,
                    FrameValue::Returned => returned?,
                };
                view_value(this.heap, value).ok()
            };
            let frames = &this.frames;
            let stops = run.before(
                &site,
                |depth| program.debug.is_helper(frames[depth].block.code),
                read,
            );
            if run.wants_return()
                && let Some(value) = returned
            {
                run.set_returned(render_value(this.heap, value).ok());
            }
            stops
        })
    }

    /// Tells the attached debugger the cause a failure was elected to.
    fn debug_saw_failure(&mut self) {
        debug_saw_failure(self);
    }

    /// Whether the attached debugger stops on the failure raised since the
    /// last step, before it is elected and frames unwind for it.
    #[inline(never)]
    fn debug_stops_on_failure(&mut self) -> Result<bool, Error> {
        debug_stops_on_failure(self)
    }
}

/// The values a frame binds to source names, with their types, in binding
/// order: the parameters, then the `Let`s on the path to its next instruction.
fn named_values<'f>(
    program: &'f Program,
    frame: &'f Frame,
) -> Vec<(&'f str, Option<&'f str>, &'f Value)> {
    let names = FrameNames {
        debug: &program.debug,
    };
    let code = frame.block.code;
    let mut sites = Vec::new();
    if let Some(function) = program.functions.get(&code) {
        sites.extend(function.params.iter().map(|&p| (p, DebugSite::Param(p))));
    }
    let mut path = Vec::new();
    frame.block.walk(program, |block, base| path.push((block, base)));
    let last = path.len().saturating_sub(1);
    for (step, &(block, base)) in path.iter().enumerate() {
        let len = block.instructions.len();
        let bound = if step == last { frame.at.min(len) } else { len };
        for (index, instruction) in block.instructions[..bound].iter().enumerate() {
            if let Instruction::Let { binding, .. } = instruction {
                sites.push((*binding, DebugSite::Let(base + index)));
            }
        }
    }
    (sites.into_iter())
        .filter_map(move |(local, site)| {
            let (name, ty) = names.local(code, site)?;
            Some((name, ty, frame.locals.peek(local).ok()?))
        })
        .collect()
}

const MAX_DEBUG_FRAMES: usize = 256;
const MAX_VALUE_CHARS: usize = 120;
const MAX_OUTPUT_CHARS: usize = 8192;

/// The view of one frame; `past` when it is past its next instruction, as a
/// caller is past its call and a raising frame past the raise.
fn debug_frame(
    heap: &Heap,
    program: &Program,
    activations: &flick_vm_core::IdMap<Activation>,
    frame: &Frame,
    past: bool,
) -> DebugFrame {
    let names = FrameNames {
        debug: &program.debug,
    };
    let code = frame.block.code;
    let at = if past { frame.at.saturating_sub(1) } else { frame.at };
    let mut path = Vec::new();
    frame.block.walk(program, |block, base| path.push((block, base)));
    let span = path.last().and_then(|&(block, base)| {
        (at..preorder_len(block).max(at + 1))
            .find_map(|i| program.op_spans.get(&(code, base + i)).copied())
    });
    let locals = (named_values(program, frame).into_iter().enumerate())
        .map(|(order, (name, ty, value))| {
            let text = render_value(heap, value).map_or_else(
                |_| "<unavailable>".to_owned(),
                |t| preview(&t, MAX_VALUE_CHARS),
            );
            let value = DebugValue {
                name: name.to_owned(),
                ty: ty.map(str::to_owned),
                value: text,
            };
            (order, value)
        })
        .collect();
    let handlers = match &frame.destination {
        Destination::Handle { activation, .. } => (activations.get(activation))
            .map(|activation| DebugHandler {
                operations: (activation.operations.iter())
                    .map(|op| format!("{}.{}", op.key.effect, op.key.name))
                    .collect(),
            })
            .into_iter()
            .collect(),
        _ => Vec::new(),
    };
    let (function, helper) = names
        .function(code)
        .unwrap_or_else(|| (format!("f{code}"), false));
    DebugFrame {
        function,
        next_pc: frame.at,
        span,
        helper,
        locals: FrameNames::dedup(locals),
        handlers,
        result: names.result(code),
    }
}

/// The continuation a `perform` captured, read from its top frame, which
/// is just past that `perform`.
fn debug_continuation(program: &Program, continuation: &CapturedContinuation) -> DebugContinuation {
    let perform = continuation.frames.last().and_then(|frame| {
        let at = frame.at.checked_sub(1)?;
        let block = frame.block.resolve(program).ok()?;
        let Instruction::Let {
            value: Operation::Perform { effect, op, .. },
            ..
        } = block.instructions.get(at)?
        else {
            return None;
        };
        let index = frame.block.preorder(program, at);
        let span = program.op_spans.get(&(frame.block.code, index)).copied();
        Some((format!("{effect}.{op}"), span))
    });
    DebugContinuation {
        operation: perform.as_ref().map(|(op, _)| op.clone()),
        perform: perform.and_then(|(_, span)| span),
        frames: continuation.frames.len(),
    }
}

impl SuspendedSessionEval {
    /// Lends this paused evaluation's globals, cells and lazies, which it took
    /// from `persistent` when it started, back to it, so an evaluation in
    /// between sees them; [`Self::reclaim_persistent`] takes them back.
    pub fn lend_persistent(&mut self, persistent: &mut SessionPersistentState) {
        for (name, value) in mem::take(&mut self.globals) {
            match value {
                Some(value) => {
                    persistent.globals.insert(name, value);
                }
                // A global still initializing stays with the evaluation.
                None => {
                    self.globals.insert(name, None);
                }
            }
        }
        persistent.cells = mem::take(&mut self.cells);
        persistent.lazies = mem::take(&mut self.lazies);
    }

    /// The globals this paused evaluation is still initializing.
    pub fn initializing(&self) -> impl Iterator<Item = &Name> {
        (self.globals.iter()).filter_map(|(name, value)| value.is_none().then_some(name))
    }

    pub fn reclaim_persistent(&mut self, persistent: &mut SessionPersistentState) {
        for (name, value) in mem::take(&mut persistent.globals) {
            self.globals.insert(name, Some(value));
        }
        self.cells = mem::take(&mut persistent.cells);
        self.lazies = mem::take(&mut persistent.lazies);
    }

    /// The value `name` has in frame `frame` (innermost first), the one bound
    /// last when several are.
    pub fn frame_value<'s>(
        &'s self,
        program: &'s Program,
        frame: usize,
        name: &str,
    ) -> Option<&'s Value> {
        let frame = self.frames.iter().rev().nth(frame)?;
        (named_values(program, frame).into_iter())
            .rev()
            .find_map(|(bound, _, value)| (bound == name).then_some(value))
    }

    /// Reads the frames of this paused evaluation without stepping it.
    pub fn debug_snapshot(
        &self,
        heap: &Heap,
        program: &Program,
        selected_frame: usize,
        limited_fuel: bool,
    ) -> DebugSnapshot {
        let stop = self.debug.as_deref().and_then(|run| run.stop().cloned());
        let raised = matches!(stop, Some(StopReason::Failure { .. }));
        let frames: Vec<DebugFrame> = (self.frames.iter().rev().take(MAX_DEBUG_FRAMES))
            .enumerate()
            .map(|(depth, frame)| {
                debug_frame(heap, program, &self.activations, frame, depth > 0 || raised)
            })
            .collect();
        let continuations = (self.continuations.values())
            .filter_map(|slot| slot.continuation.as_ref())
            .map(|continuation| debug_continuation(program, continuation))
            .collect();
        DebugSnapshot {
            fiber: self.active_fiber,
            fuel: limited_fuel.then_some(self.fuel),
            selected_frame: selected_frame.min(frames.len().saturating_sub(1)),
            frames,
            total_frames: self.frames.len(),
            instructions: Vec::new(),
            registers: Vec::new(),
            stdout: preview(&self.stdout, MAX_OUTPUT_CHARS),
            stderr: preview(&self.stderr, MAX_OUTPUT_CHARS),
            returned: (self.debug.as_deref()).and_then(|run| run.returned().map(str::to_owned)),
            stop,
            continuations,
        }
    }
}
