//! The proof behind `@no_alloc`: the bytecode of a marked function, with all
//! it calls, takes no memory once its stack is there. It reads the instructions
//! that run, so whatever a pass added or removed is covered.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use flick_core::ir::memory::{DebugFunction, MemorySpan, NoAllocCode, Program};

use super::flat_tables::sole_tags;
use super::no_alloc_steps::{Refusal, Step, steps};
use super::opcode::{Instr, PrepareError, Prepared, StackNeed};
use super::verify_bytecode::BytecodeVerifyError;

/// The calls of each function that a marked one reaches.
type Calls = BTreeMap<usize, Vec<(Option<MemorySpan>, Step)>>;

/// How the walk came to a function: its caller, and the place in the marked
/// function the way starts at.
type Reached = BTreeMap<usize, (usize, Option<MemorySpan>)>;

/// Confirms every `@no_alloc` of `program` in its bytecode and notes the stack
/// each function under one needs, or names the first call chain that may
/// allocate.
///
/// # Errors
/// [`PrepareError::NoAlloc`] at the place that may allocate.
pub fn confirm_no_alloc(program: &Program, prepared: &mut Prepared) -> Result<(), PrepareError> {
    for function in &mut prepared.functions {
        function.reserve = None;
    }
    let mut calls = Calls::new();
    for demand in &program.no_alloc {
        let Some(&code) = prepared.code_indices.get(&demand.code) else {
            continue;
        };
        let copies = (prepared.spec_origins.iter())
            .filter(|&(_, &origin)| origin == code)
            .map(|(&copy, _)| copy);
        for root in [code].into_iter().chain(copies) {
            walk(program, prepared, demand, root, &mut calls)?;
        }
    }
    note_stack(prepared, &calls);
    Ok(())
}

/// The most functions under the promise that a file may have: the proof follows
/// their calls from each of them, one frame a call.
const MOST_CONFIRMED: usize = 4096;

/// Confirms that `functions` still keep the promise in bytecode read from a
/// file, and notes the stack that each of them needs.
///
/// # Errors
/// Names the function whose code does not keep it.
pub(super) fn confirm_again(
    prepared: &mut Prepared,
    functions: &[usize],
) -> Result<(), BytecodeVerifyError> {
    let broken = |code: usize| {
        BytecodeVerifyError::func(
            code,
            "is marked `@no_alloc`, but its code does not keep that",
        )
    };
    let mut calls = Calls::new();
    let mut pending = functions.to_vec();
    while let Some(code) = pending.pop() {
        if calls.contains_key(&code) {
            continue;
        }
        if code >= prepared.functions.len() || calls.len() == MOST_CONFIRMED {
            return Err(broken(code));
        }
        let found = steps(prepared, code, None).map_err(|_| broken(code))?;
        pending.extend(found.iter().map(|(_, step)| step.target()));
        calls.insert(code, found);
    }
    for (&code, found) in &calls {
        if (found.iter()).any(|&(_, step)| comes_back(&calls, step, code)) {
            return Err(broken(code));
        }
    }
    note_stack(prepared, &calls);
    Ok(())
}

/// Notes the stack that each function of `calls` needs, once all of them are
/// known not to allocate.
fn note_stack(prepared: &mut Prepared, calls: &Calls) {
    let mut needs = BTreeMap::new();
    for &code in calls.keys() {
        stack_need(prepared, calls, code, &mut needs);
    }
    for (code, need) in needs {
        prepared.functions[code].reserve = Some(need);
    }
    prepared.flat_tables.sole_tags = sole_tags(prepared);
}

/// Whether a function is still running when `step` of it reaches it again.
fn comes_back(calls: &Calls, step: Step, code: usize) -> bool {
    matches!(step, Step::Call { .. }) && reaches(calls, step.target(), code)
}

/// Whether a confirmed function reads an item of a list as a value. A list that
/// keeps the fields of its items side by side would need an object for that, so no
/// list of such a program does.
pub(super) fn reads_items(prepared: &Prepared) -> bool {
    (prepared.functions.in_memory().flatten())
        .filter(|function| function.reserve.is_some())
        .flat_map(|function| &function.instructions)
        .any(|instr| matches!(instr, Instr::ListGetBranch { dst: Some(_), .. }))
}

fn walk(
    program: &Program,
    prepared: &Prepared,
    demand: &NoAllocCode,
    root: usize,
    calls: &mut Calls,
) -> Result<(), PrepareError> {
    let mut reached = Reached::from([(root, (root, None))]);
    let mut pending = VecDeque::from([root]);
    let refuse = |reached: &Reached, code: usize, at: Option<MemorySpan>, why: &str| {
        let entered = if code == root { at } else { reached[&code].1 };
        let chain = chain(program, prepared, reached, demand, code);
        PrepareError::NoAlloc {
            message: format!(
                "`{}` is marked `@no_alloc`, but {chain} {why}",
                written(&demand.name.name)
            ),
            span: entered.unwrap_or(demand.span),
        }
    };
    while let Some(code) = pending.pop_front() {
        let source = debug(program, prepared, code).and_then(|function| function.span);
        let found = steps(prepared, code, source)
            .map_err(|Refusal { at, why }| refuse(&reached, code, at, why))?;
        for &(at, step) in &found {
            let site = if code == root { at } else { reached[&code].1 };
            reached.entry(step.target()).or_insert_with(|| {
                pending.push_back(step.target());
                (code, site)
            });
        }
        calls.insert(code, found);
    }
    for &code in reached.keys() {
        for &(at, step) in &calls[&code] {
            if comes_back(calls, step, code) {
                let why = "calls itself before its last step, so its stack has no bound";
                return Err(refuse(&reached, code, at, why));
            }
        }
    }
    Ok(())
}

/// What is known of the source of `code`, also when a pass made it from another.
fn debug<'p>(program: &'p Program, prepared: &Prepared, code: usize) -> Option<&'p DebugFunction> {
    let origin = prepared.spec_origins.get(&code).copied().unwrap_or(code);
    program.debug.functions.get(&prepared.ir_codes[origin])
}

fn reaches(calls: &Calls, from: usize, to: usize) -> bool {
    let mut seen = BTreeSet::from([from]);
    let mut pending = vec![from];
    while let Some(code) = pending.pop() {
        if code == to {
            return true;
        }
        let next = calls[&code].iter().map(|(_, step)| step.target());
        pending.extend(next.filter(|&code| seen.insert(code)));
    }
    false
}

/// The stack from the frame of `code` on. Its last calls take over the frame,
/// and no other call comes back to a function that is still running.
fn stack_need(
    prepared: &Prepared,
    calls: &Calls,
    code: usize,
    needs: &mut BTreeMap<usize, StackNeed>,
) -> StackNeed {
    if let Some(&need) = needs.get(&code) {
        return need;
    }
    let mut need = StackNeed::default();
    let mut seen = BTreeSet::from([code]);
    let mut pending = vec![code];
    while let Some(code) = pending.pop() {
        let slots = prepared.functions[code].slots;
        need.frames = need.frames.max(1);
        need.registers = need.registers.max(slots);
        for &(_, step) in &calls[&code] {
            match step {
                Step::Tail(target) => {
                    if seen.insert(target) {
                        pending.push(target);
                    }
                }
                Step::Call { code, results } => {
                    let mut inner = stack_need(prepared, calls, code, needs);
                    if results > 1 {
                        // the first last call of such a frame leaves it in place
                        inner.frames += 1;
                        inner.registers += prepared.functions[code].slots;
                    }
                    need.frames = need.frames.max(1 + inner.frames);
                    need.registers = need.registers.max(slots + inner.registers);
                }
            }
        }
    }
    needs.insert(code, need);
    need
}

/// The name in the source: a method is named after its instance, and a copy
/// for known instances after its function and a `$`.
fn written(name: &str) -> &str {
    let name = name.rsplit('.').next().unwrap_or(name);
    match name.split_once('$') {
        Some((source, _)) if !source.is_empty() => source,
        _ => name,
    }
}

/// The Flick functions on the way from the marked one to `last`.
fn chain(
    program: &Program,
    prepared: &Prepared,
    reached: &Reached,
    demand: &NoAllocCode,
    last: usize,
) -> String {
    let name = |code: usize| {
        let function = debug(program, prepared, code);
        written(function.map_or(&demand.name.name, |function| &function.name.name))
    };
    let mut at = last;
    let mut names = vec![name(at)];
    while reached[&at].0 != at {
        at = reached[&at].0;
        names.push(name(at));
    }
    names.reverse();
    names.dedup();
    let which = if names.len() > 1 { ", which" } else { "" };
    let names: Vec<String> = names.iter().map(|name| format!("`{name}`")).collect();
    format!("{}{which}", names.join(" calls "))
}
