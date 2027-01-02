//! Which functions run as native code.

use std::collections::BTreeSet;
use std::sync::Arc;

use flick_core::ir::BinOp;
use flick_core::ir::memory::{DebugIntrinsic, Intrinsic, ListIntrinsic, ValueRep};

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::super::hot::HotSet;
use super::super::select::RegionPlan;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::super::select::hot_call;
use super::callees::callee;
use super::cells::split;
use super::comparers::{Comparer, comparers};
use super::cut::{Cut, cut};
use super::dictionaries::getters;
use super::direct::{Origins, take_direct_calls};
use super::generators::yielding;
use super::handlers::Handlers;
use super::loop_entries::{LoopEntries, add_loops};
use super::loops::leaving;
use super::make::{is_nominal, makes_object};
use super::operations::{Operations, performed};
use super::raise::raising;
use super::rests::Rests;
use super::{bigs, numbers, pattern_facts, wide};
use crate::opcode::{Instr, Prepared as EnginePrepared, ValueSource};
use crate::opt_pc::compute_live_ref_counts;

/// The regions of a program.
pub(crate) struct HeapPlan {
    pub(super) program: Arc<EnginePrepared>,
    /// The program with its direct calls taken and some functions ended early.
    pub(super) bytecode: Arc<EnginePrepared>,
    pub(super) origins: Origins,
    pub(crate) regions: RegionPlan,
    pub(crate) loops: LoopEntries,
    /// The first of the functions for `loops`.
    pub(super) first_loop: usize,
    /// The entries whose calls can make objects.
    pub(super) makers: BTreeSet<usize>,
    /// The entries whose calls can make a `Ref`.
    pub(super) ref_makers: BTreeSet<usize>,
    /// The functions that can meet new objects: those a maker can run.
    pub(super) counting: BTreeSet<usize>,
    /// The functions with an instruction that makes them a maker.
    pub(super) making: BTreeSet<usize>,
    /// The functions that can leave a loop they do not run.
    pub(super) leaving: BTreeSet<usize>,
    /// The functions that add items to a list they do not make.
    pub(super) yielding: BTreeSet<usize>,
    /// The functions that an error can leave.
    pub(super) raising: BTreeSet<usize>,
    /// The fields of dictionaries that can have a getter.
    pub(super) getters: BTreeSet<usize>,
    /// The functions that a sort can call.
    pub(super) comparers: Vec<Comparer>,
    /// The operations whose arm it can run.
    pub(super) operations: Operations,
    pub(super) handlers: Handlers,
    pub(super) rests: Rests,
    pub(super) cut: Cut,
    /// The functions that a run still calls.
    pub(super) called: BTreeSet<usize>,
}

impl HeapPlan {
    /// The plan without the hot intrinsics of plugins.
    pub(crate) fn plain(program: &Arc<EnginePrepared>) -> Self {
        Self::analyze(
            program,
            #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
            &[],
        )
    }

    pub(crate) fn analyze(
        program: &Arc<EnginePrepared>,
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))] hot: &HotSet,
    ) -> Self {
        let (mut taken, mut origins) = take_direct_calls(program);
        let first_loop = taken.functions.len();
        let loops = add_loops(&mut taken);
        let covers = |bytecode: &EnginePrepared, instr: &Instr| {
            #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
            if hot_call(instr, hot).is_some() {
                return true;
            }
            admits(bytecode, instr)
        };
        let operations = Operations::of(&taken, covers);
        let mut handlers = Handlers::of(&taken, &origins, covers);
        let roots = roots(program);
        let called = called(program, &loops, roots.clone());
        let (whole, whole_origins) = (Arc::clone(&taken), origins.clone());
        let (cut, closures, entries, rests) = loop {
            let cut = cut(&mut taken, &mut origins, |bytecode, at, instr| {
                covers(bytecode, instr)
                    || operations.covers(instr)
                    || handlers.covers(&whole_origins, at, instr)
            });
            let can_enter = |code: usize| called.contains(&code) && !cut.at_start.contains(&code);
            let closures = closures_of(&taken, can_enter);
            let entries = RegionPlan::entries(&taken, first_loop, can_enter);
            match Rests::add(&mut taken, &mut origins, &cut, &handlers, &closures, &roots) {
                Ok(rests) => break (cut, closures, entries, rests),
                Err(uncovered) => {
                    handlers = handlers.without(&uncovered);
                    (taken, origins) = (Arc::clone(&whole), whole_origins.clone());
                }
            }
        };
        let bytecode = &*taken;
        // others make dictionaries as well
        let getters = getters(program);
        let mut needed = BTreeSet::new();
        let mut makers = BTreeSet::new();
        let mut ref_makers = BTreeSet::new();
        let mut counting = BTreeSet::new();
        let mut comparers = comparers(bytecode, &cut);
        comparers.retain(|comparer| called.contains(&comparer.direct));
        let directs: Vec<_> = comparers.iter().map(|comparer| comparer.direct).collect();
        for entry in &entries {
            let runs = |op| operations.runs(op);
            let is_own = |op| handlers.answers(op).next().is_some();
            let reached = reachable(
                bytecode,
                (&closures, &directs, &getters),
                (&runs, &is_own),
                (&rests, &cut),
                entry.code,
            );
            let has = |is_wanted: &dyn Fn(&Instr) -> bool| any(bytecode, &reached, is_wanted);
            // the state of a call also has the share of the fuel a loop may take
            if entry.code >= first_loop
                || has(&|instr| makes(bytecode, instr) || handlers.runs(instr))
            {
                makers.insert(entry.code);
                counting.extend(reached.iter().copied());
            }
            if has(&|instr| matches!(instr, Instr::RefMake { .. })) {
                ref_makers.insert(entry.code);
            }
            needed.extend(reached);
        }
        let regions = RegionPlan::new(
            bytecode,
            entries,
            needed,
            #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
            hot,
        );
        let is_making = |code: &usize| any(bytecode, [code], |instr| makes(bytecode, instr));
        let making = regions.functions.iter().copied().filter(is_making);
        let making = making.collect();
        let leaving = leaving(bytecode, &regions.functions);
        let yielding = yielding(bytecode, &regions.functions);
        let raising = raising(bytecode, &regions.functions);
        Self {
            program: Arc::clone(program),
            bytecode: taken,
            origins,
            regions,
            loops,
            first_loop,
            makers,
            ref_makers,
            counting,
            making,
            leaving,
            yielding,
            raising,
            getters,
            comparers,
            operations,
            handlers,
            rests,
            cut,
            called,
        }
    }

    /// How many functions the program has with those for its loops.
    pub(crate) fn functions(&self) -> usize {
        self.bytecode.functions.len()
    }
}

/// The functions that a closure can have, of those that a run `can_enter`.
fn closures_of(bytecode: &EnginePrepared, can_enter: impl Fn(usize) -> bool) -> BTreeSet<usize> {
    (0..bytecode.functions.len())
        .filter(|&code| bytecode.functions[code].params.len() == 2 && can_enter(code))
        .collect()
}

/// Whether the functions `codes` have an instruction that `is_wanted`.
fn any<'a>(
    bytecode: &EnginePrepared,
    codes: impl IntoIterator<Item = &'a usize>,
    is_wanted: impl Fn(&Instr) -> bool,
) -> bool {
    (codes.into_iter()).any(|&code| {
        let instructions = &bytecode.functions[code].instructions;
        instructions.iter().any(&is_wanted)
    })
}

/// Whether `instr` needs the state the heap keeps for a call: it can make an
/// object or write to a cell. An item of a list can be an object made for the
/// reader, and other code reads one only after a test for its place.
fn makes(bytecode: &EnginePrepared, instr: &Instr) -> bool {
    if let Some(split) = split(instr, 0) {
        return split.updated.is_some() || makes(bytecode, &split.instr);
    }
    makes_object(bytecode, instr)
        || matches!(
            instr,
            Instr::VarMake { .. }
                | Instr::VarSet { .. }
                | Instr::WriteCell { .. }
                | Instr::RefMake { .. }
                | Instr::RefSet { .. }
                | Instr::RefModify { .. }
                | Instr::SeqOpen { .. }
                | Instr::SeqNext { .. }
                | Instr::SeqNextBranch { .. }
                | Instr::GenerateStrict { .. }
                | Instr::Yield { .. }
                | Instr::ListGetBranch { dst: Some(_), .. }
                | Instr::Primitive {
                    kind: Intrinsic::List(ListIntrinsic::Get),
                    ..
                }
        )
        || matches!(
            instr,
            Instr::MatchFlag { pattern, .. } | Instr::MatchBranch { pattern, .. }
                if pattern_facts::finds_items(pattern)
        )
}

/// Whether there is native code for `instr`.
fn admits(bytecode: &EnginePrepared, instr: &Instr) -> bool {
    if let Some(split) = split(instr, 0) {
        return admits(bytecode, &split.instr);
    }
    match instr {
        Instr::Dup { .. }
        | Instr::Move { .. }
        | Instr::Literal { .. }
        | Instr::Drop { .. }
        | Instr::UnpackOwned { .. }
        | Instr::Not { .. }
        | Instr::Branch { .. }
        | Instr::Jump { .. }
        | Instr::GuardInlined { .. }
        | Instr::Return { .. }
        | Instr::ReturnUnit
        | Instr::MatchFail
        | Instr::Call { .. }
        | Instr::TailCall { .. }
        | Instr::Apply { .. }
        | Instr::TailApply { .. }
        | Instr::Global { .. }
        | Instr::Method { .. }
        | Instr::LoadPool { .. }
        | Instr::Loop { .. }
        | Instr::LoopExit { .. }
        | Instr::GenerateStrict { .. }
        | Instr::Yield { .. }
        | Instr::Try { .. }
        | Instr::Recovery { .. }
        | Instr::Raise { .. }
        | Instr::FromResult { .. }
        | Instr::VarMake { .. }
        | Instr::VarGet { .. }
        | Instr::VarSet { .. }
        | Instr::ReadCell { .. }
        | Instr::WriteCell { .. }
        | Instr::RefMake { .. }
        | Instr::RefGet { .. }
        | Instr::RefSet { .. }
        | Instr::RefModify { .. }
        | Instr::RefSame { .. }
        | Instr::SeqOpen { .. }
        | Instr::SeqNext { .. }
        | Instr::SeqNextBranch { .. }
        | Instr::DropReuse { .. }
        | Instr::Project { .. }
        | Instr::ProjectOwned { .. }
        | Instr::Field { .. }
        | Instr::FieldSlot { .. }
        | Instr::SwitchTag(_)
        | Instr::ListGetBranch { .. }
        | Instr::StringCharCodeAtBranch { .. }
        | Instr::CompareOrdBranch { .. }
        | Instr::StringPredicate { .. }
        | Instr::Primitive {
            kind:
                Intrinsic::StringLength
                | Intrinsic::PrimitiveCompare
                | Intrinsic::Debug(DebugIntrinsic::Todo | DebugIntrinsic::Assert)
                | Intrinsic::List(ListIntrinsic::Length | ListIntrinsic::Get),
            ..
        } => true,
        Instr::Binary { op, .. } if is_inline_op(*op) => true,
        Instr::Compute {
            op, left, right, ..
        }
        | Instr::CompareBranch {
            op, left, right, ..
        } if is_inline_op(*op) => is_plain(*left) && is_plain(*right),
        Instr::IntBit { left, right, .. } => is_plain(*left) && right.is_none_or(is_plain),
        Instr::MatchFlag { pattern, .. } | Instr::MatchBranch { pattern, .. } => {
            pattern_facts::is_covered(pattern)
        }
        Instr::Closure { captures, .. } if captures.is_empty() => true,
        Instr::ClosureSpec(op) if op.hit_pc != 0 || op.captures.is_empty() => true,
        Instr::Construct {
            tag,
            fields,
            dicts,
            rep: ValueRep::Cell,
            layout: None,
            ..
        }
        | Instr::Reuse {
            tag,
            fields,
            dicts,
            layout: None,
            ..
        } if is_nominal(&bytecode.tags[*tag], fields.len() + dicts.len()) => true,
        _ => numbers::is_covered(instr) || makes_object(bytecode, instr),
    }
}

const fn is_plain(source: ValueSource) -> bool {
    matches!(source, ValueSource::Slot(_) | ValueSource::Immediate(_))
}

const fn is_inline_op(op: BinOp) -> bool {
    match op {
        BinOp::And
        | BinOp::Or
        | BinOp::Eq
        | BinOp::NotEq
        | BinOp::Same
        | BinOp::NotSame
        | BinOp::Lt
        | BinOp::Le
        | BinOp::Gt
        | BinOp::Ge => true,
        _ => numbers::is_number_op(op) || wide::is_covered_op(op) || bigs::is_covered_op(op),
    }
}

/// The functions that a run starts with.
fn roots(program: &EnginePrepared) -> Vec<usize> {
    (program.root.iter().chain([&program.entry]))
        .map(|&global| program.globals[global])
        .chain(program.held.iter().copied())
        .collect()
}

/// The functions that a run from `roots` still calls, and those of `loops` that it
/// runs. A function that became a part of all its callers stays in the program, and
/// so does a global that no code reads.
fn called(program: &EnginePrepared, loops: &LoopEntries, mut roots: Vec<usize>) -> BTreeSet<usize> {
    let counts = loop {
        let counts = compute_live_ref_counts(program, &roots);
        let before = roots.len();
        // a sort or a fold calls the direct code of a closure, which no code names
        for (&(closure, _), &direct) in &program.binary_closures {
            if counts[closure] > 0 && counts[direct] == 0 {
                roots.push(direct);
            }
        }
        if roots.len() == before {
            break counts;
        }
    };
    let is_called = |code: &usize| counts[*code] > 0;
    let mut called: BTreeSet<_> = (0..counts.len()).filter(is_called).collect();
    let loops = loops.iter().filter(|((code, _), _)| is_called(code));
    called.extend(loops.map(|(_, entry)| entry));
    called
}

/// The functions `code` can run, itself included, when a closure can be any of
/// `closures`, a sort calls any of `comparers` and an operation those of `performs`, or
/// any closure if native code can answer it itself, as `is_own` says.
fn reachable<Runs: Iterator<Item = usize>>(
    bytecode: &EnginePrepared,
    (closures, comparers, getters): (&BTreeSet<usize>, &[usize], &BTreeSet<usize>),
    (performs, is_own): (impl Fn(usize) -> Runs, impl Fn(usize) -> bool),
    (rests, cut): (&Rests, &Cut),
    code: usize,
) -> BTreeSet<usize> {
    let mut reached = BTreeSet::from([code]);
    let mut work = vec![code];
    let mut any_closure = false;
    while let Some(code) = work.pop() {
        let mut found: Vec<_> = rests.of(code).collect();
        let function = &bytecode.functions[code];
        for instr in &function.instructions {
            if let Instr::ListCb { op, args, .. } = instr
                && let Some(callee) = callee(bytecode, function, *op, args[0])
                && !cut.at_start.contains(&callee.code)
            {
                found.push(callee.code);
                continue;
            }
            let applies = match instr {
                Instr::Apply { .. }
                | Instr::TailApply { .. }
                | Instr::ListCb { .. }
                | Instr::ListSortBy { .. }
                | Instr::RefModify { .. }
                | Instr::Handle { .. }
                | Instr::Try { .. } => true,
                Instr::Method { field, .. } => getters.contains(field),
                _ => performed(instr).is_some_and(|(_, op, _)| is_own(op)),
            };
            match instr {
                Instr::Call { code, .. }
                | Instr::TailCall { code, .. }
                | Instr::Loop { code, .. }
                | Instr::GenerateStrict { code, .. } => found.push(*code),
                Instr::Global { global, .. } => found.push(bytecode.globals[*global]),
                Instr::ListSortBy { .. } => found.extend(comparers),
                _ => {}
            }
            if let Some((_, op, _)) = performed(instr) {
                found.extend(performs(op));
            }
            if applies && !any_closure {
                any_closure = true;
                found.extend(closures);
            }
        }
        work.extend(found.into_iter().filter(|&code| reached.insert(code)));
    }
    reached
}
