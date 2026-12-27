//! Functions that end where the interpreter has to go on.
//!
//! That is where something comes that native code does not cover. A function that
//! comes to it on every path is not worth entering, so it ends at its start. Calling
//! it is a call like any other, and it leaves the native code.

use std::collections::BTreeSet;
use std::sync::Arc;

use super::cells::without_value;
use super::direct::Origins;
use super::exits::MOST_HELD;
use super::linear::{held_before, is_linear, reached};
use crate::opcode::{CompiledFunction, FunctionDebug, Instr, Prepared as EnginePrepared};
use crate::opt_pc::compact_reachable;

/// The functions that end early.
#[derive(Default)]
pub(in super::super) struct Cut {
    /// Those that end at their start.
    pub(in super::super) at_start: BTreeSet<usize>,
    /// Those that end later on some path.
    pub(in super::super) inside: BTreeSet<usize>,
}

impl Cut {
    pub(in super::super) fn contains(&self, code: usize) -> bool {
        self.at_start.contains(&code) || self.inside.contains(&code)
    }

    /// Ends `code` at `places`, or at its start when the interpreter cannot go on
    /// at one of them.
    fn end(
        &mut self,
        bytecode: &mut Arc<EnginePrepared>,
        origins: &mut Origins,
        code: usize,
        places: Option<&[usize]>,
    ) {
        let function = &bytecode.functions[code];
        let ended = places.and_then(|places| end_at(function, places));
        let (ended, origin) = if let Some((ended, kept)) = ended {
            self.inside.insert(code);
            let origin = match origins.get(&code) {
                Some(before) => kept.into_iter().map(|pc| before[pc]).collect(),
                None => kept,
            };
            (ended, origin)
        } else {
            self.inside.remove(&code);
            self.at_start.insert(code);
            let start = CompiledFunction {
                params: function.params.clone(),
                slots: function.slots,
                instructions: vec![Instr::MatchFail],
                spans: vec![None],
                reserve: None,
                block_len: Box::default(),
                debug: FunctionDebug::default(),
            };
            (start, vec![0])
        };
        origins.insert(code, origin);
        Arc::make_mut(bytecode).functions[code] = ended;
    }
}

/// Ends the functions of `bytecode` where `covers` says no.
pub(super) fn cut(
    bytecode: &mut Arc<EnginePrepared>,
    origins: &mut Origins,
    covers: impl Fn(&EnginePrepared, &Instr) -> bool,
) -> Cut {
    let mut cut = Cut::default();
    for code in 0..bytecode.functions.len() {
        let function = &bytecode.functions[code];
        // native code is made while the program runs, which takes memory
        if function.reserve.is_some() {
            cut.end(bytecode, origins, code, None);
            continue;
        }
        let uncovered = places(function, |instr| !covers(bytecode, instr));
        if !uncovered.is_empty() || !is_linear(function) {
            cut.end(bytecode, origins, code, Some(&uncovered));
        }
    }
    loop {
        let left = with_callers(bytecode, &cut);
        let mut has_changed = false;
        for code in 0..bytecode.functions.len() {
            let runs_one = places_that_run(&bytecode.functions[code], &left);
            if !runs_one.is_empty() {
                cut.end(bytecode, origins, code, Some(&runs_one));
                has_changed = true;
            }
        }
        for code in 0..bytecode.functions.len() {
            if !cut.at_start.contains(&code) && !can_end(bytecode, code, &cut) {
                cut.end(bytecode, origins, code, None);
                has_changed = true;
            }
        }
        if !has_changed {
            return cut;
        }
    }
}

/// Whether some path through the function `code` comes to its end without what is
/// left out.
fn can_end(bytecode: &EnginePrepared, code: usize, cut: &Cut) -> bool {
    let mut changed = bytecode.functions[code].clone();
    let closures = closures_of(&changed, &cut.at_start);
    // the code of a global runs once, mostly before that of the ones it needs
    let is_global = bytecode.globals.contains(&code);
    for instr in &mut changed.instructions {
        let is_left = match instr {
            Instr::Call { code, .. }
            | Instr::TailCall { code, .. }
            | Instr::Loop { code, .. }
            | Instr::GenerateStrict { code, .. } => cut.at_start.contains(code),
            Instr::Apply { function, .. } | Instr::TailApply { function, .. } => {
                closures.contains(function)
            }
            Instr::Global { global, .. } => {
                is_global && cut.at_start.contains(&bytecode.globals[*global])
            }
            _ => false,
        };
        if is_left {
            *instr = Instr::MatchFail;
        }
    }
    reached(&changed).into_iter().any(|pc| {
        matches!(
            changed.instructions[pc],
            Instr::Return { .. }
                | Instr::ReturnUnit
                | Instr::TailCall { .. }
                | Instr::TailApply { .. }
                | Instr::LoopExit { .. }
                | Instr::Raise { .. }
        )
    })
}

fn places(function: &CompiledFunction, is_one: impl Fn(&Instr) -> bool) -> Vec<usize> {
    (function.instructions.iter().enumerate())
        .filter_map(|(pc, instr)| is_one(instr).then_some(pc))
        .collect()
}

/// The slots where `function` has closures of its own with code of `left`.
fn closures_of(function: &CompiledFunction, left: &BTreeSet<usize>) -> BTreeSet<usize> {
    let mut closures = BTreeSet::new();
    for instr in &function.instructions {
        match instr {
            Instr::Closure { dst, code, .. } if left.contains(code) => {
                closures.insert(*dst);
            }
            Instr::ClosureSpec(op) if left.contains(&op.base_code) => {
                closures.insert(op.dst);
            }
            Instr::Move { dst, src } | Instr::Dup { dst, src } if closures.contains(src) => {
                closures.insert(*dst);
            }
            _ => {}
        }
    }
    closures
}

/// Where `function` runs such a closure, and native code cannot be left while it
/// runs.
fn places_that_run(function: &CompiledFunction, left: &BTreeSet<usize>) -> Vec<usize> {
    let closures = closures_of(function, left);
    if closures.is_empty() {
        return Vec::new();
    }
    places(function, |instr| match instr {
        Instr::Try { body, .. } => closures.contains(body),
        Instr::RefModify { func, .. } => closures.contains(func),
        Instr::ListCb { args, .. } => args.first().is_some_and(|run| closures.contains(run)),
        _ => false,
    })
}

/// The functions of `cut` and those that call them.
fn with_callers(bytecode: &EnginePrepared, cut: &Cut) -> BTreeSet<usize> {
    let mut found: BTreeSet<_> = cut.at_start.union(&cut.inside).copied().collect();
    loop {
        let before = found.len();
        for (code, function) in bytecode.functions.iter().enumerate() {
            let closures = closures_of(function, &found);
            let calls_one = function.instructions.iter().any(|instr| match instr {
                Instr::Call { code, .. }
                | Instr::TailCall { code, .. }
                | Instr::Loop { code, .. }
                | Instr::GenerateStrict { code, .. } => found.contains(code),
                Instr::Global { global, .. } => found.contains(&bytecode.globals[*global]),
                Instr::Apply { function, .. } | Instr::TailApply { function, .. } => {
                    closures.contains(function)
                }
                _ => false,
            });
            if calls_one {
                found.insert(code);
            }
        }
        if found.len() == before {
            return found;
        }
    }
}

/// `function` without what comes after `places`, and where its instructions
/// were. `None` when the interpreter cannot go on at one of them.
fn end_at(function: &CompiledFunction, places: &[usize]) -> Option<(CompiledFunction, Vec<usize>)> {
    let mut changed = function.clone();
    for &pc in places {
        changed.instructions[pc] = Instr::MatchFail;
    }
    if !is_linear(&changed) || matches!(changed.instructions[0], Instr::MatchFail) {
        return None;
    }
    let held = held_before(&changed, usize::MAX);
    let without_value = without_value(&changed);
    let can_be_left = places.iter().all(|pc| {
        held.get(pc)
            .is_none_or(|held| held.len() <= MOST_HELD && !without_value.contains(pc))
    });
    can_be_left.then(|| {
        let kept = compact_reachable(&mut changed);
        (changed, kept)
    })
}
