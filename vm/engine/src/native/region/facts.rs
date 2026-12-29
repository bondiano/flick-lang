//! Sound intra- and inter-procedural CFG value-fact propagation and curried
//! application devirtualization for native pure regions.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::BinOp;
use flick_core::ir::memory::{FixedWidthIntrinsic as Fw, Intrinsic, ListIntrinsic};
use flick_core::numeric::Num;

use super::facts_helpers::{
    build_cfg_blocks, closures_made, collect_escaping_closures, specialized,
};
use super::heap::cut::Cut;
use super::heap::rests::Rests;
use super::heap::sorts::sorting;
use super::select::RegionPlan;
use super::select_pure::{compute_unboxed_i64, is_unboxed_i64_producer_fw};
use crate::opcode::{Immediate, Instr, Prepared as EnginePrepared};

/// Abstract value summary tracked across pure functions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ValueFact {
    Unknown,
    Unit,
    Bool,
    Int,
    Int64,
    Float,
    Closure { code: usize },
    Tagged { tag: usize, fields: Vec<ValueFact> },
    Record(Vec<(String, ValueFact)>),
    Dict(BTreeMap<usize, (bool, ValueFact)>),
}

impl ValueFact {
    /// Forgets what is not so when the interpreter made the value.
    fn forget_closures(&mut self, specialized: &BTreeSet<usize>) {
        match self {
            Self::Closure { code } if specialized.contains(code) => *self = Self::Unknown,
            Self::Tagged { fields, .. } => {
                for fact in fields {
                    fact.forget_closures(specialized);
                }
            }
            Self::Record(fields) => {
                for (_, fact) in fields {
                    fact.forget_closures(specialized);
                }
            }
            Self::Dict(entries) => {
                for (_, fact) in entries.values_mut() {
                    fact.forget_closures(specialized);
                }
            }
            _ => {}
        }
    }
}

type FactOpt = Option<ValueFact>;

fn join_opt(a: &FactOpt, b: &FactOpt) -> FactOpt {
    match (a, b) {
        (None, x) | (x, None) => x.clone(),
        (Some(x), Some(y)) => Some(if x == y {
            x.clone()
        } else {
            ValueFact::Unknown
        }),
    }
}

/// Devirtualization and layout facts computed over `RegionPlan::functions`.
#[derive(Debug, Default)]
pub(crate) struct RegionFacts {
    pub(crate) devirtualized_apply: BTreeMap<(usize, usize), usize>,
    pub(crate) param_facts: BTreeMap<usize, Vec<FactOpt>>,
    pub(crate) return_facts: BTreeMap<usize, FactOpt>,
    pub(crate) unboxed_i64: BTreeMap<usize, Vec<bool>>,
    /// The functions whose closures the interpreter gives other code.
    specialized: BTreeSet<usize>,
}

impl RegionFacts {
    pub(crate) fn is_unboxed_i64(&self, code: usize, slot: usize) -> bool {
        self.unboxed_i64
            .get(&code)
            .and_then(|slots| slots.get(slot))
            .copied()
            .unwrap_or(false)
    }

    /// `bytecode` has the functions of `program`, but some of them end early, as
    /// `cut` says. The interpreter runs what they leave out. The last ones are `rests`.
    pub(super) fn analyze(
        program: &EnginePrepared,
        bytecode: &EnginePrepared,
        plan: &RegionPlan,
        cut: &Cut,
        rests: &Rests,
    ) -> Self {
        let mut facts = Self {
            specialized: specialized(program),
            ..Self::default()
        };
        let mut unknown = collect_escaping_closures(bytecode, plan);
        for &code in cut.at_start.iter().chain(&cut.inside) {
            // `program` has no functions for loops
            if let Some(function) = program.functions.get(code) {
                unknown.extend(closures_made(function));
            }
        }
        // a list function applies them to its items
        unknown.extend(bytecode.binary_closures.values());
        unknown.extend(plan.entries.iter().map(|entry| entry.code));
        // the part after a call that was suspended knows nothing of what came before
        let is_suspended = |code: &usize| rests.contains(*code) || rests.of(*code).next().is_some();
        for &code in plan.functions.iter().filter(|code| is_suspended(code)) {
            unknown.extend(closures_made(&bytecode.functions[code]));
        }
        unknown.extend(rests.all());
        if sorting(bytecode, &plan.functions).is_some() {
            unknown.extend(bytecode.binary_closures.values());
        }

        for &code in &plan.functions {
            let nparams = bytecode.functions[code].params.len();
            let init = if bytecode.globals.contains(&code) || unknown.contains(&code) {
                vec![Some(ValueFact::Unknown); nparams]
            } else {
                vec![None; nparams]
            };
            facts.param_facts.insert(code, init);
            // the interpreter can return anything else from it
            let returned = cut.contains(code).then_some(ValueFact::Unknown);
            facts.return_facts.insert(code, returned);
        }

        // a fact can be wrong until none changes, and each changes twice at most
        loop {
            let mut changed = false;
            for &code in &plan.functions {
                changed |= analyze_function(bytecode, plan, code, &mut facts, false);
            }
            if !changed {
                break;
            }
        }

        for &code in &plan.functions {
            let _ = analyze_function(bytecode, plan, code, &mut facts, true);
            let function = &bytecode.functions[code];
            let unboxed = if is_suspended(&code) {
                vec![false; function.slots]
            } else {
                compute_unboxed_i64(function)
            };
            facts.unboxed_i64.insert(code, unboxed);
        }
        facts
    }
}

fn analyze_function(
    bytecode: &EnginePrepared,
    plan: &RegionPlan,
    code: usize,
    facts: &mut RegionFacts,
    record_apply: bool,
) -> bool {
    let func = &bytecode.functions[code];
    let (blocks, bb_of_pc) = build_cfg_blocks(&func.instructions);
    let mut bb_in: Vec<Option<Vec<FactOpt>>> = vec![None; blocks.len()];

    let mut entry_slots = vec![None; func.slots];
    if let Some(pf) = facts.param_facts.get(&code) {
        for (&slot, fact) in func.params.iter().zip(pf) {
            if slot < entry_slots.len() {
                entry_slots[slot].clone_from(fact);
            }
        }
    }
    bb_in[0] = Some(entry_slots);

    let mut work: Vec<usize> = vec![0];
    let mut ret_fact: FactOpt = None;
    let mut changed = false;

    while let Some(bb) = work.pop() {
        let Some(mut slots) = bb_in[bb].clone() else {
            continue;
        };
        let (start, end) = blocks[bb];
        let mut falls_through = true;
        for (pc, instr) in func.instructions.iter().enumerate().take(end).skip(start) {
            let step = step_instr(
                code,
                pc,
                instr,
                bytecode,
                plan,
                &mut slots,
                facts,
                record_apply,
            );
            changed |= step.changed;
            if let Some(rf) = step.ret_fact {
                ret_fact = join_opt(&ret_fact, &Some(rf));
            }
            for target_pc in step.succ_pcs {
                if let Some(&tbb) = bb_of_pc.get(&target_pc)
                    && merge_bb_in(&mut bb_in[tbb], &slots)
                {
                    work.push(tbb);
                }
            }
            if step.terminates {
                falls_through = false;
                break;
            }
        }
        if falls_through && bb + 1 < blocks.len() && merge_bb_in(&mut bb_in[bb + 1], &slots) {
            work.push(bb + 1);
        }
    }

    if let Some(rf) = ret_fact {
        let prev = facts.return_facts.get(&code).cloned().flatten();
        let next = join_opt(&prev, &Some(rf));
        if next != prev {
            facts.return_facts.insert(code, next);
            changed = true;
        }
    }
    changed
}

struct StepResult {
    changed: bool,
    terminates: bool,
    succ_pcs: Vec<usize>,
    ret_fact: Option<ValueFact>,
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn step_instr(
    code: usize,
    pc: usize,
    instr: &Instr,
    bytecode: &EnginePrepared,
    plan: &RegionPlan,
    slots: &mut [FactOpt],
    facts: &mut RegionFacts,
    record_apply: bool,
) -> StepResult {
    let mut changed = false;
    let mut terminates = false;
    let mut succ_pcs = Vec::new();
    let mut ret_fact = None;

    match instr {
        Instr::Literal { dst, value } => {
            slots[*dst] = Some(match value {
                Immediate::Unit => ValueFact::Unit,
                Immediate::Bool(_) => ValueFact::Bool,
                Immediate::Int(_) => ValueFact::Int,
                Immediate::Int64(_) => ValueFact::Int64,
                Immediate::Float(_) => ValueFact::Float,
                _ => ValueFact::Unknown,
            });
        }
        Instr::Binary { dst, op, .. } | Instr::Compute { dst, op, .. } => {
            slots[*dst] = Some(match op {
                BinOp::Arith(_, Num::Int) => ValueFact::Int,
                BinOp::Arith(_, Num::Int64) => ValueFact::Int64,
                BinOp::Arith(_, Num::Float) => ValueFact::Float,
                BinOp::Eq
                | BinOp::NotEq
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or
                | BinOp::Same
                | BinOp::NotSame => ValueFact::Bool,
                _ => ValueFact::Unknown,
            });
        }
        Instr::Neg { dst, num, .. } => {
            slots[*dst] = Some(match num {
                Num::Int => ValueFact::Int,
                Num::Int64 => ValueFact::Int64,
                Num::Float => ValueFact::Float,
                _ => ValueFact::Unknown,
            });
        }
        Instr::IntBit { dst, op, .. } => {
            slots[*dst] = Some(if op.is_int64() {
                ValueFact::Int64
            } else {
                ValueFact::Int
            });
        }
        Instr::Primitive { dst, kind, .. } => {
            slots[*dst] = Some(match kind {
                Intrinsic::FixedWidth(fw) if is_unboxed_i64_producer_fw(*fw) => ValueFact::Int64,
                Intrinsic::FixedWidth(Fw::ToInt32)
                | Intrinsic::Int(_)
                | Intrinsic::IntUnsafeDiv
                | Intrinsic::IntUnsafeRem
                | Intrinsic::StringLength
                | Intrinsic::List(ListIntrinsic::Length) => ValueFact::Int,
                Intrinsic::FixedWidth(Fw::ToFloat64)
                | Intrinsic::NumberToFloat
                | Intrinsic::FloatMin
                | Intrinsic::FloatMax => ValueFact::Float,
                Intrinsic::StringStartsWith | Intrinsic::StringIncludes => ValueFact::Bool,
                _ => ValueFact::Unknown,
            });
        }
        Instr::Dup { src, dst } | Instr::Move { src, dst } => {
            let f = slots[*src].clone();
            slots[*dst] = f;
        }
        Instr::Drop { .. }
        | Instr::LoadPool { .. }
        | Instr::UnpackOwned { .. }
        | Instr::CallDirect(_)
        | Instr::TailCallDirect(_) => {}
        Instr::Closure { dst, code: t, .. } => {
            slots[*dst] = Some(ValueFact::Closure { code: *t });
        }
        Instr::ClosureSpec(op) => {
            slots[op.dst] = Some(ValueFact::Closure { code: op.base_code });
        }
        Instr::Construct {
            dst,
            tag,
            fields,
            dicts,
            ..
        }
        | Instr::Reuse {
            dst,
            tag,
            fields,
            dicts,
            ..
        } => {
            let f = fields
                .iter()
                .chain(dicts.iter())
                .map(|&s| slots[s].clone().unwrap_or(ValueFact::Unknown))
                .collect();
            slots[*dst] = Some(ValueFact::Tagged {
                tag: *tag,
                fields: f,
            });
        }
        Instr::Project { dst, object, field } | Instr::ProjectOwned { dst, object, field } => {
            slots[*dst] = Some(match &slots[*object] {
                Some(ValueFact::Tagged { fields, .. }) => {
                    fields.get(*field).cloned().unwrap_or(ValueFact::Unknown)
                }
                _ => ValueFact::Unknown,
            });
        }
        Instr::Record { dst, fields, .. } | Instr::ReuseRecord { dst, fields, .. } => {
            let pairs = fields
                .iter()
                .map(|(k, s)| (k.clone(), slots[*s].clone().unwrap_or(ValueFact::Unknown)))
                .collect();
            slots[*dst] = Some(ValueFact::Record(pairs));
        }
        Instr::Field {
            dst, object, field, ..
        }
        | Instr::FieldSlot {
            dst, object, field, ..
        } => {
            slots[*dst] = Some(match &slots[*object] {
                Some(ValueFact::Record(pairs)) => pairs
                    .iter()
                    .find(|(k, _)| k == field)
                    .map_or(ValueFact::Unknown, |(_, v)| v.clone()),
                _ => ValueFact::Unknown,
            });
        }
        Instr::Dictionary { dst, entries } => {
            let mut map = BTreeMap::new();
            for &(fid, slot, is_getter) in entries {
                map.insert(
                    fid,
                    (is_getter, slots[slot].clone().unwrap_or(ValueFact::Unknown)),
                );
            }
            slots[*dst] = Some(ValueFact::Dict(map));
        }
        Instr::Method {
            dst,
            dictionary,
            field,
        } => {
            slots[*dst] = Some(match &slots[*dictionary] {
                Some(ValueFact::Dict(map)) => match map.get(field) {
                    Some((false, vf)) => vf.clone(),
                    _ => ValueFact::Unknown,
                },
                _ => ValueFact::Unknown,
            });
        }
        Instr::Global { dst, global } => {
            let init = bytecode.globals.get(*global);
            let mut fact = init
                .and_then(|init| facts.return_facts.get(init).cloned().flatten())
                .unwrap_or(ValueFact::Unknown);
            fact.forget_closures(&facts.specialized);
            slots[*dst] = Some(fact);
        }
        Instr::Call {
            dst,
            code: target,
            args,
        }
        | Instr::TailCall {
            dst,
            code: target,
            args,
        } => {
            if plan.functions.contains(target) {
                let arg_facts: Vec<FactOpt> = args.iter().map(|&s| slots[s].clone()).collect();
                changed |= merge_param_facts(facts, *target, &arg_facts);
                slots[*dst] = facts.return_facts.get(target).cloned().flatten();
            } else {
                slots[*dst] = Some(ValueFact::Unknown);
            }
        }
        Instr::Loop {
            dst,
            code: target,
            args,
            ..
        }
        | Instr::GenerateStrict {
            dst,
            code: target,
            args,
        } => {
            let arg_facts: Vec<FactOpt> = args.iter().map(|&s| slots[s].clone()).collect();
            changed |= merge_param_facts(facts, *target, &arg_facts);
            slots[*dst] = Some(ValueFact::Unknown);
        }
        Instr::Apply {
            dst,
            function,
            argument,
        }
        | Instr::TailApply {
            dst,
            function,
            argument,
        } => {
            if let Some(ValueFact::Closure { code: target }) = slots[*function]
                && plan.functions.contains(&target)
                && bytecode.functions[target].params.len() == 2
            {
                if record_apply {
                    facts.devirtualized_apply.insert((code, pc), target);
                }
                let arg_facts = [slots[*function].clone(), slots[*argument].clone()];
                changed |= merge_param_facts(facts, target, &arg_facts);
                slots[*dst] = facts.return_facts.get(&target).cloned().flatten();
            } else {
                slots[*dst] = Some(ValueFact::Unknown);
            }
        }
        Instr::MatchFlag { dst, .. } | Instr::Not { dst, .. } | Instr::RefSame { dst, .. } => {
            slots[*dst] = Some(ValueFact::Bool);
        }
        Instr::Return { value } => {
            ret_fact.clone_from(&slots[*value]);
            terminates = true;
        }
        Instr::ReturnUnit => {
            ret_fact = Some(ValueFact::Unit);
            terminates = true;
        }
        Instr::MatchFail => terminates = true,
        Instr::Jump { target }
        | Instr::GuardInlined {
            miss_pc: target, ..
        } => {
            succ_pcs.push(*target);
            terminates = true;
        }
        Instr::Branch { .. }
        | Instr::CompareBranch { .. }
        | Instr::MatchBranch { .. }
        | Instr::CompareOrdBranch { .. }
        | Instr::SwitchTag(_) => {
            instr.for_each_pc_target(|pc| succ_pcs.push(pc));
            terminates = true;
        }
        Instr::ListGetBranch {
            dst,
            some_pc,
            none_pc,
            ..
        }
        | Instr::StringCharCodeAtBranch {
            dst,
            some_pc,
            none_pc,
            ..
        }
        | Instr::SeqNextBranch {
            dst,
            some_pc,
            none_pc,
            ..
        } => {
            if let Some(d) = *dst {
                slots[d] = Some(ValueFact::Unknown);
            }
            succ_pcs.extend([*some_pc, *none_pc]);
            terminates = true;
        }
        _ => {
            instr.for_each_write_slot(|dst| {
                slots[dst] = Some(ValueFact::Unknown);
            });
        }
    }

    StepResult {
        changed,
        terminates,
        succ_pcs,
        ret_fact,
    }
}

fn merge_bb_in(target: &mut Option<Vec<FactOpt>>, incoming: &[FactOpt]) -> bool {
    match target {
        None => {
            *target = Some(incoming.to_vec());
            true
        }
        Some(existing) => {
            let mut changed = false;
            for (d, s) in existing.iter_mut().zip(incoming) {
                let next = join_opt(d, s);
                if next != *d {
                    *d = next;
                    changed = true;
                }
            }
            changed
        }
    }
}

fn merge_param_facts(facts: &mut RegionFacts, target: usize, incoming: &[FactOpt]) -> bool {
    let Some(existing) = facts.param_facts.get_mut(&target) else {
        return false;
    };
    let mut changed = false;
    for (dst, src) in existing.iter_mut().zip(incoming) {
        let next = join_opt(dst, src);
        if next != *dst {
            *dst = next;
            changed = true;
        }
    }
    changed
}
