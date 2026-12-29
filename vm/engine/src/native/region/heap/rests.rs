//! What functions still have to do after a call that was suspended.
//!
//! When an operation suspends the functions between it and its handler, each of them
//! keeps what its slots hold. To go on, native code runs another function: the part
//! after the call, which gets those values and the result of the call. This finds out
//! which calls can be suspended and makes these parts.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::cut::Cut;
use super::direct::{Origins, origin};
use super::exits::MOST_HELD;
use super::handlers::{At, Handlers, Site, called_slot, made_in, unknown_closures};
use super::linear::{left_over, reached};
use super::operations::performed;
use crate::opcode::{CompiledFunction, FunctionDebug, Instr, Prepared as EnginePrepared};
use crate::opt_pc::{compact_reachable, rewrite_with_pc_map};
use crate::opt_slots::collect_branch_targets;

/// The most instructions in the parts of one function, and in those of all. A function
/// has a part for each call, so without a limit they grow with its square.
const MOST_IN_FUNCTION: usize = 1 << 12;
const MOST_IN_PROGRAM: usize = 1 << 14;

/// These parts, which are the last functions of the program.
#[derive(Default)]
pub(crate) struct Rests {
    first: usize,
    /// The functions they are parts of.
    bases: Vec<usize>,
    /// Their numbers by the call before them, that of the first one after a loop.
    by_call: BTreeMap<At, usize>,
}

impl Rests {
    /// The function that `code` is a part of, or `code` itself.
    pub(super) fn base(&self, code: usize) -> usize {
        code.checked_sub(self.first)
            .map_or(code, |at| self.bases.get(at).copied().unwrap_or(code))
    }

    pub(in super::super) fn contains(&self, code: usize) -> bool {
        self.base(code) != code
    }

    /// The part after the call that was at `place` of the function `base`.
    pub(super) fn after(&self, base: usize, place: usize) -> Option<usize> {
        self.by_call.get(&(base, place)).copied()
    }

    /// The parts of the function `base`.
    pub(in super::super) fn of(&self, base: usize) -> impl Iterator<Item = usize> {
        // those of a function come after each other
        let first = self.bases.partition_point(|&other| other < base);
        let own = self.bases[first..]
            .iter()
            .take_while(move |&&other| other == base);
        own.zip(self.first + first..).map(|(_, rest)| rest)
    }

    pub(in super::super) fn all(&self) -> impl Iterator<Item = usize> {
        self.first..self.first + self.bases.len()
    }

    /// The places of the instructions of `code` that can be suspended.
    pub(super) fn stops(
        &self,
        bytecode: &EnginePrepared,
        origins: &Origins,
        code: usize,
    ) -> BTreeSet<usize> {
        let base = self.base(code);
        if self.of(base).next().is_none() {
            return BTreeSet::new();
        }
        (0..bytecode.functions[code].instructions.len())
            .filter(|&pc| self.after(base, origin(origins, code, pc)).is_some())
            .collect()
    }

    /// Adds the parts that `handlers` need to `bytecode`, which runs from `roots` and whose
    /// other closures have the functions `closures`.
    ///
    /// # Errors
    ///
    /// The handlers that cannot do with these, as something else would have to go on.
    pub(super) fn add(
        bytecode: &mut Arc<EnginePrepared>,
        origins: &mut Origins,
        cut: &Cut,
        handlers: &Handlers,
        closures: &BTreeSet<usize>,
        roots: &[usize],
    ) -> Result<Self, BTreeSet<At>> {
        let lost = lost(bytecode, origins, cut, handlers);
        if !lost.is_empty() {
            return Err(lost);
        }
        let mut rests = Self {
            first: bytecode.functions.len(),
            ..Self::default()
        };
        if handlers.is_empty() {
            return Ok(rests);
        }
        let unknown = unknown_closures(bytecode, roots);
        let closures = closures.intersection(&unknown).copied().collect();
        let suspended = Suspended::of(bytecode, origins, handlers, &closures);
        let mut added = Vec::new();
        let mut failed = BTreeSet::new();
        for (&code, calls) in &suspended.calls {
            let calls = || calls.iter().filter(|(_, ops)| !ops.is_empty());
            if calls().next().is_none() {
                continue;
            }
            let function = &bytecode.functions[code];
            let left_over = left_over(function);
            let mut size = 0;
            for (&pc, ops) in calls() {
                let held: Vec<_> = left_over.get(&pc).into_iter().flatten().copied().collect();
                match rests_of(function, pc, &held) {
                    Some(made) if size <= MOST_IN_FUNCTION => {
                        if !made.is_empty() {
                            let first = rests.first + added.len();
                            rests
                                .by_call
                                .insert((code, origin(origins, code, pc)), first);
                        }
                        for (rest, kept) in made {
                            size += kept.len();
                            rests.bases.push(code);
                            let places = kept.into_iter().map(|pc| origin(origins, code, pc));
                            added.push((rest, places.collect()));
                        }
                    }
                    _ => failed.extend(suspended.waiting(code, ops)),
                }
            }
        }
        if added
            .iter()
            .map(|(_, kept): &(_, Vec<_>)| kept.len())
            .sum::<usize>()
            > MOST_IN_PROGRAM
        {
            failed.extend(handlers.sites.keys());
        }
        if !failed.is_empty() {
            return Err(failed);
        }
        let functions = &mut Arc::make_mut(bytecode).functions;
        for (rest, places) in added {
            origins.insert(functions.len(), places);
            functions.push(rest);
        }
        Ok(rests)
    }
}

/// The handlers that lost their place or one of their functions.
fn lost(
    bytecode: &EnginePrepared,
    origins: &Origins,
    cut: &Cut,
    handlers: &Handlers,
) -> BTreeSet<At> {
    let is_there = |code: usize, place: usize| {
        let instructions = &bytecode.functions[code].instructions;
        (instructions.iter().enumerate()).any(|(pc, instr)| {
            matches!(instr, Instr::Handle { .. }) && origin(origins, code, pc) == place
        })
    };
    (handlers.sites.iter())
        .filter(|&(&(code, place), site)| {
            let mut runs = site.after().chain([site.body]);
            runs.any(|code| cut.at_start.contains(&code)) || !is_there(code, place)
        })
        .map(|(&at, _)| at)
        .collect()
}

/// What a function still does after the call at `pc`, when `held` slots hold something
/// besides the result: a function for that and where its instructions were. Nothing when
/// the call ends the function. After a turn of a loop there are two: one goes on with the
/// loop, and the next one leaves it with a value. `None` when only the interpreter can
/// go on there.
fn rests_of(
    function: &CompiledFunction,
    pc: usize,
    held: &[usize],
) -> Option<Vec<(CompiledFunction, Vec<usize>)>> {
    let of = |held: &[usize], result, before: Vec<Instr>, to| {
        rest_of(
            function,
            held.iter().copied().chain([result]).collect(),
            before,
            to,
        )
    };
    // no other instruction has this slot
    let extra = function.slots;
    let starts_again = collect_branch_targets(&function.instructions).contains(&0);
    let rests = match &function.instructions[pc] {
        Instr::TailCall { .. } | Instr::TailApply { .. } => return Some(Vec::new()),
        _ if starts_again || held.len() >= MOST_HELD => return None,
        Instr::Call { dst, .. }
        | Instr::Apply { dst, .. }
        | Instr::Handle { dst, .. }
        | Instr::Perform { dst, .. }
        | Instr::PerformScalar { dst, .. }
        | Instr::PerformUnitMemo { dst, .. } => vec![of(held, *dst, Vec::new(), pc + 1)],
        Instr::Loop { dst, args, .. } => {
            let held: Vec<_> = held.iter().chain(args).copied().collect();
            if held.len() >= MOST_HELD {
                return None;
            }
            let mut leave: Vec<_> = args.iter().map(|&src| Instr::Drop { src }).collect();
            leave.push(Instr::Move {
                dst: *dst,
                src: extra,
            });
            vec![
                of(&held, extra, vec![Instr::Drop { src: extra }], pc),
                of(&held, extra, leave, pc + 1),
            ]
        }
        _ => return None,
    };
    Some(rests)
}

/// The part of `function` from `to` on, which runs `before` first and gets `params`.
fn rest_of(
    function: &CompiledFunction,
    params: Vec<usize>,
    before: Vec<Instr>,
    to: usize,
) -> (CompiledFunction, Vec<usize>) {
    let mut parts: Vec<_> = (function.instructions.iter().zip(&function.spans))
        .map(|(instr, &span)| vec![(instr.clone(), span)])
        .collect();
    let jump = before.len();
    let added = before.into_iter().chain([Instr::Jump { target: 0 }]);
    parts[0].splice(0..0, added.map(|instr| (instr, None)));
    let (instructions, spans) = rewrite_with_pc_map(parts, &[(jump, to)]);
    let mut rest = CompiledFunction {
        params,
        slots: function.slots + 1,
        instructions,
        spans,
        reserve: None,
        block_len: Box::default(),
        debug: FunctionDebug::default(),
    };
    let kept = (compact_reachable(&mut rest).into_iter())
        // what was added stands for where it goes
        .map(|at| at.checked_sub(jump + 1).unwrap_or(to))
        .collect();
    (rest, kept)
}

/// Which operations can suspend the functions that run inside of handlers.
struct Suspended<'a> {
    bytecode: &'a EnginePrepared,
    origins: &'a Origins,
    handlers: &'a Handlers,
    /// What runs in the place of a handler or in its body.
    inside: BTreeMap<At, BTreeSet<usize>>,
    /// The operations that suspend each function, all closures, and each handler.
    functions: BTreeMap<usize, BTreeSet<usize>>,
    closures: BTreeSet<usize>,
    sites: BTreeMap<At, BTreeSet<usize>>,
    /// Those that suspend each instruction that can be, by function.
    calls: BTreeMap<usize, BTreeMap<usize, BTreeSet<usize>>>,
}

/// What an instruction runs that can be suspended.
enum Runs {
    Nothing,
    Operation(usize),
    Function(usize),
    AnyClosure,
    Handler(At),
    /// What a continuation of one of these handlers has left to do.
    Continuation(Vec<At>),
}

impl<'a> Suspended<'a> {
    fn of(
        bytecode: &'a EnginePrepared,
        origins: &'a Origins,
        handlers: &'a Handlers,
        closures: &BTreeSet<usize>,
    ) -> Self {
        let mut suspended = Self {
            bytecode,
            origins,
            handlers,
            inside: BTreeMap::new(),
            functions: BTreeMap::new(),
            closures: BTreeSet::new(),
            sites: BTreeMap::new(),
            calls: BTreeMap::new(),
        };
        let mut runs = BTreeMap::new();
        for (&at, site) in &handlers.sites {
            let inside = suspended.reached(site, closures, &mut runs);
            suspended.inside.insert(at, inside);
        }
        loop {
            let mut has_changed = false;
            for (&at, site) in &handlers.sites {
                let own = |op: &usize| site.arms.iter().any(|arm| arm.op == *op);
                let body = suspended.function(site.body);
                let mut ops: BTreeSet<_> = body.iter().copied().filter(|op| !own(op)).collect();
                for code in site.after() {
                    ops.extend(suspended.function(code));
                }
                has_changed |= grow(suspended.sites.entry(at).or_default(), ops);
            }
            for (&code, runs) in &runs {
                let mut ops = BTreeSet::new();
                for (_, runs) in runs {
                    ops.extend(suspended.by(runs));
                }
                if closures.contains(&code) {
                    has_changed |= grow(&mut suspended.closures, ops.clone());
                }
                has_changed |= grow(suspended.functions.entry(code).or_default(), ops);
            }
            if !has_changed {
                break;
            }
        }
        suspended.calls = (runs.iter())
            .map(|(&code, runs)| {
                let calls = runs.iter().map(|(pc, runs)| (*pc, suspended.by(runs)));
                (code, calls.collect())
            })
            .collect();
        suspended
    }

    /// The functions that can run in the body of `site` or in its place. `runs` gets
    /// what each instruction of theirs runs.
    fn reached(
        &self,
        site: &Site,
        closures: &BTreeSet<usize>,
        runs: &mut BTreeMap<usize, Vec<(usize, Runs)>>,
    ) -> BTreeSet<usize> {
        let mut reached: BTreeSet<_> = site.after().chain([site.body]).collect();
        let mut work: Vec<_> = reached.iter().copied().collect();
        let mut has_any = false;
        while let Some(code) = work.pop() {
            let mut found = Vec::new();
            for instr in &self.bytecode.functions[code].instructions {
                instr.for_each_code_ref(|code| found.push(code));
            }
            let runs = runs.entry(code).or_insert_with(|| self.runs(code));
            if !has_any
                && runs
                    .iter()
                    .any(|(_, runs)| matches!(runs, Runs::AnyClosure))
            {
                has_any = true;
                found.extend(closures);
            }
            work.extend(found.into_iter().filter(|&code| reached.insert(code)));
        }
        reached
    }

    fn runs(&self, code: usize) -> Vec<(usize, Runs)> {
        let function = &self.bytecode.functions[code];
        (reached(function).into_iter())
            .map(|pc| {
                let instr = &function.instructions[pc];
                (pc, self.run(code, function, pc, instr))
            })
            .filter(|(_, runs)| !matches!(runs, Runs::Nothing))
            .collect()
    }

    fn run(&self, code: usize, function: &CompiledFunction, pc: usize, instr: &Instr) -> Runs {
        if let Some((_, op, _)) = performed(instr) {
            return if self.handlers.suspend_for(op) {
                Runs::Operation(op)
            } else {
                Runs::Nothing
            };
        }
        if self.handlers.resumes(code, instr) {
            let sites = (self.handlers.sites.iter())
                .filter(|(_, site)| site.arms.iter().any(|arm| arm.last == Some(code)));
            return Runs::Continuation(sites.map(|(&at, _)| at).collect());
        }
        match instr {
            Instr::Call { code, .. }
            | Instr::TailCall { code, .. }
            | Instr::Loop { code, .. }
            | Instr::GenerateStrict { code, .. } => Runs::Function(*code),
            Instr::Try { .. } => Runs::AnyClosure,
            Instr::Handle { .. } => Runs::Handler((code, origin(self.origins, code, pc))),
            _ => called_slot(instr).map_or(Runs::Nothing, |slot| {
                made_in(function, slot).map_or(Runs::AnyClosure, Runs::Function)
            }),
        }
    }

    fn function(&self, code: usize) -> &BTreeSet<usize> {
        const NONE: &BTreeSet<usize> = &BTreeSet::new();
        self.functions.get(&code).unwrap_or(NONE)
    }

    /// The operations that can suspend what `runs`.
    fn by(&self, runs: &Runs) -> BTreeSet<usize> {
        match runs {
            Runs::Nothing => BTreeSet::new(),
            Runs::Operation(op) => BTreeSet::from([*op]),
            Runs::Function(code) => self.function(*code).clone(),
            Runs::AnyClosure => self.closures.clone(),
            Runs::Handler(at) => self.sites.get(at).cloned().unwrap_or_default(),
            Runs::Continuation(sites) => (sites.iter())
                .flat_map(|at| self.sites.get(at).into_iter().flatten().copied())
                .collect(),
        }
    }

    /// The handlers of `ops` that the function `code` can run inside of.
    fn waiting(&self, code: usize, ops: &BTreeSet<usize>) -> Vec<At> {
        (self.handlers.sites.iter())
            .filter(|(at, site)| {
                self.inside[at].contains(&code) && site.suspending().any(|op| ops.contains(&op))
            })
            .map(|(&at, _)| at)
            .collect()
    }
}

/// Adds `more` to `ops` and tells whether that is something new.
fn grow(ops: &mut BTreeSet<usize>, more: BTreeSet<usize>) -> bool {
    let before = ops.len();
    ops.extend(more);
    ops.len() > before
}
