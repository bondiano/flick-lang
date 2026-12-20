//! Structured inspection model for prepared Engine VM bytecode images.
//!
//! Pairs exact CLI disassembly text (`PhraseOnly` and `All`) with per-function
//! metadata, instruction families, peephole fusion tags, Perceus ownership
//! markers, native-region classifications, jump targets, and image pools.

use std::collections::BTreeSet;

use serde::Serialize;

use super::disasm::{
    DisasmScope, NativeRegion, classify_native_region, collect_global_owners, collect_phrase_codes,
    count_folded_lines, direct_code_ref, disassemble, format_function,
};
use super::disasm_instr::format_instr;
use super::opcode::{CompiledFunction, Instr, Prepared};

/// Complete structured and textual disassembly report for a [`Prepared`] image.
#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct DisasmView {
    pub phrase_module: String,
    pub entry: usize,
    pub root: Option<usize>,
    pub stats: DisasmStats,
    pub functions: Vec<DisasmFunction>,
    pub pools: DisasmPools,
    pub text_phrase: String,
    pub text_all: String,
}

/// Aggregate telemetry for a prepared Engine bytecode image.
#[derive(Debug, Clone, Default, Serialize, PartialEq, Eq)]
pub struct DisasmStats {
    pub phrase_functions: usize,
    pub session_functions: usize,
    pub folded_session_lines: usize,
    pub phrase_instructions: usize,
    pub total_instructions: usize,
    pub max_slots: usize,
    pub phrase_fused: usize,
    pub total_fused: usize,
    pub fused_compute: usize,
    pub fused_compare_branch: usize,
    pub fused_match: usize,
    pub fused_tail: usize,
    pub fused_cell: usize,
    pub fused_other: usize,
    pub perceus_dups: usize,
    pub perceus_drops: usize,
    pub perceus_reuses: usize,
    pub candidate_functions: usize,
    pub loop_candidate_functions: usize,
    pub vm_only_functions: usize,
}

/// One compiled register-VM function in a [`DisasmView`].
#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct DisasmFunction {
    pub index: usize,
    pub ir_code: u32,
    pub in_phrase: bool,
    pub is_entry: bool,
    pub is_root: bool,
    pub symbol: Option<String>,
    pub params: Vec<usize>,
    pub slots: usize,
    pub native_region: &'static str,
    pub vm_only_reason: Option<&'static str>,
    pub fused_count: usize,
    pub jump_targets: Vec<usize>,
    pub instructions: Vec<DisasmInstr>,
}

/// One register-VM bytecode instruction with decoded metadata.
#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct DisasmInstr {
    pub pc: usize,
    pub opcode: String,
    pub family: &'static str,
    pub operands: String,
    pub fused: Option<&'static str>,
    pub loop_region: bool,
    pub perceus: Option<&'static str>,
    /// Referenced function code, including the initializer of a global read.
    pub target_fn: Option<usize>,
    pub jumps: Vec<usize>,
}

/// Constant, constructor, effect, dictionary, and loop tables of a [`Prepared`] image.
#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct DisasmPools {
    pub globals: Vec<DisasmGlobal>,
    pub tags: Vec<String>,
    pub operations: Vec<DisasmOp>,
    pub dictionary_fields: Vec<String>,
    pub loops: Vec<String>,
}

/// One entry in the prepared image's global table.
#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct DisasmGlobal {
    pub index: usize,
    pub code: usize,
    pub module: String,
    pub name: String,
    pub in_phrase: bool,
}

/// One interned algebraic-effect / service operation in the prepared image.
#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct DisasmOp {
    pub index: usize,
    pub effect: String,
    pub op: String,
    pub console_fallback: bool,
}

impl Prepared {
    /// Builds a structured + textual [`DisasmView`] for `phrase_module`.
    #[must_use]
    pub fn inspect(&self, phrase_module: &str) -> DisasmView {
        inspect_disassembly(self, phrase_module)
    }
}

/// Builds a structured + textual [`DisasmView`] for `prepared` and `phrase_module`.
#[must_use]
pub fn inspect_disassembly(prepared: &Prepared, phrase_module: &str) -> DisasmView {
    let global_owners = collect_global_owners(prepared);
    let phrase_codes = collect_phrase_codes(prepared, phrase_module, &global_owners);
    let regions: Vec<NativeRegion> = prepared
        .functions
        .iter()
        .map(classify_native_region)
        .collect();

    let mut stats = DisasmStats::default();
    let mut session_blocks = Vec::new();
    let mut functions = Vec::with_capacity(prepared.functions.len());

    for (idx, func) in prepared.functions.iter().enumerate() {
        let in_phrase = phrase_codes.contains(&idx);
        if in_phrase {
            stats.phrase_functions += 1;
        } else {
            stats.session_functions += 1;
            session_blocks.push(format_function(
                prepared,
                idx,
                func,
                global_owners.get(&idx).copied(),
                &regions,
            ));
        }
        match regions[idx] {
            NativeRegion::Candidate => stats.candidate_functions += 1,
            NativeRegion::LoopCandidate => stats.loop_candidate_functions += 1,
            NativeRegion::VmOnly(_) => stats.vm_only_functions += 1,
        }
        stats.max_slots = stats.max_slots.max(func.slots);
        let owner = global_owners
            .get(&idx)
            .map(|n| format!("{}.{}", n.module, n.name));
        functions.push(inspect_function(
            prepared, idx, func, in_phrase, owner, &regions, &mut stats,
        ));
    }

    stats.folded_session_lines = count_folded_lines(&session_blocks);
    let pools = inspect_pools(prepared, &phrase_codes);

    DisasmView {
        phrase_module: phrase_module.to_owned(),
        entry: prepared.entry_code(),
        root: prepared.root_code(),
        stats,
        functions,
        pools,
        text_phrase: disassemble(prepared, phrase_module, DisasmScope::PhraseOnly),
        text_all: disassemble(prepared, phrase_module, DisasmScope::All),
    }
}

fn inspect_function(
    prepared: &Prepared,
    idx: usize,
    func: &CompiledFunction,
    in_phrase: bool,
    symbol: Option<String>,
    regions: &[NativeRegion],
    stats: &mut DisasmStats,
) -> DisasmFunction {
    let (native_region, vm_only_reason) = match regions[idx] {
        NativeRegion::Candidate => ("candidate", None),
        NativeRegion::LoopCandidate => ("loop-candidate", None),
        NativeRegion::VmOnly(reason) => ("vm-only", Some(reason)),
    };
    let mut jump_set = BTreeSet::new();
    let mut fused_count = 0;
    let mut instructions = Vec::with_capacity(func.instructions.len());

    for (pc, instr) in func.instructions.iter().enumerate() {
        let decoded = inspect_instr(prepared, pc, instr, regions, in_phrase, stats);
        if decoded.fused.is_some() {
            fused_count += 1;
        }
        for &target_pc in &decoded.jumps {
            jump_set.insert(target_pc);
        }
        instructions.push(decoded);
    }

    stats.total_instructions += instructions.len();
    if in_phrase {
        stats.phrase_instructions += instructions.len();
    }

    let ir_code = prepared.ir_codes.get(idx).copied().unwrap_or(0);

    DisasmFunction {
        index: idx,
        ir_code,
        in_phrase,
        is_entry: idx == prepared.entry_code(),
        is_root: prepared.root_code() == Some(idx),
        symbol,
        params: func.params.clone(),
        slots: func.slots,
        native_region,
        vm_only_reason,
        fused_count,
        jump_targets: jump_set.into_iter().collect(),
        instructions,
    }
}

fn inspect_instr(
    prepared: &Prepared,
    pc: usize,
    instr: &Instr,
    regions: &[NativeRegion],
    in_phrase: bool,
    stats: &mut DisasmStats,
) -> DisasmInstr {
    let raw = format_instr(prepared, instr, regions);
    let fused = fused_kind(instr);
    let loop_region = is_loop_region(instr, regions);
    let stripped = strip_annotation(&raw, fused, loop_region);
    let (opcode, operands) = match stripped.split_once(' ') {
        Some((op, rest)) => (op.to_owned(), rest.to_owned()),
        None => (stripped.to_owned(), String::new()),
    };

    if let Some(kind) = fused {
        stats.total_fused += 1;
        if in_phrase {
            stats.phrase_fused += 1;
        }
        match kind {
            "compute" => stats.fused_compute += 1,
            "compare-branch" => stats.fused_compare_branch += 1,
            "match-flag" | "match-branch" => stats.fused_match += 1,
            "tail-call" | "tail-apply" => stats.fused_tail += 1,
            "read-cell" | "write-cell" | "update-cell" => stats.fused_cell += 1,
            _ => stats.fused_other += 1,
        }
    }

    let perceus = perceus_kind(instr);
    if in_phrase {
        match perceus {
            Some("dup") => stats.perceus_dups += 1,
            Some("drop") => stats.perceus_drops += 1,
            Some("reuse") => stats.perceus_reuses += 1,
            _ => {}
        }
    }

    DisasmInstr {
        pc,
        opcode,
        family: instr_family(instr),
        operands,
        fused,
        loop_region,
        perceus,
        target_fn: match instr {
            Instr::Global { global, .. } => prepared.globals.get(*global).copied(),
            _ => direct_code_ref(instr),
        },
        jumps: instr_jumps(instr),
    }
}

fn strip_annotation<'a>(raw: &'a str, fused: Option<&str>, loop_region: bool) -> &'a str {
    if let Some(kind) = fused {
        let suffix = format!(" ; [fused: {kind}]");
        if let Some(prefix) = raw.strip_suffix(&suffix) {
            return prefix;
        }
    }
    if loop_region && let Some(prefix) = raw.strip_suffix(" ; [native-region: loop]") {
        return prefix;
    }
    raw
}

const fn fused_kind(instr: &Instr) -> Option<&'static str> {
    match instr {
        Instr::Compute { .. } => Some("compute"),
        Instr::CompareBranch { .. } => Some("compare-branch"),
        Instr::MatchFlag { .. } => Some("match-flag"),
        Instr::MatchBranch { .. } => Some("match-branch"),
        Instr::TailCall { .. } => Some("tail-call"),
        Instr::TailApply { .. } => Some("tail-apply"),
        Instr::ProjectOwned { .. } => Some("project-owned"),
        Instr::ReadCell { .. } => Some("read-cell"),
        Instr::WriteCell { .. } => Some("write-cell"),
        Instr::UpdateCell { .. } => Some("update-cell"),
        Instr::ReturnUnit => Some("return-unit"),
        Instr::LoadPool { .. } => Some("closed-dict"),
        Instr::ClosureSpec(_) => Some("closure-spec"),
        Instr::GuardInlined { .. } | Instr::Move { .. } => Some("short-apply"),
        Instr::UnpackOwned { .. } => Some("owned-proj"),
        Instr::PerformScalar { .. } => Some("scalar-handler"),
        Instr::PerformUnitMemo { .. } => Some("unit-memo"),
        Instr::TryCall(_) => Some("try-call"),
        Instr::CallDirect(op) | Instr::TailCallDirect(op) => {
            if op.dsts.len() > 1 {
                Some("scalar-call")
            } else {
                Some("direct-call")
            }
        }
        Instr::ReturnMulti { .. } => Some("scalar-return"),
        Instr::ListGetBranch { .. } => Some("list-get"),
        Instr::StringCharCodeAtBranch { kind, .. } => Some(kind.fusion_tag()),
        Instr::CompareOrdBranch { .. } => Some("compare-ord"),
        Instr::SeqNextBranch { .. } => Some("seq-next"),
        Instr::HamtGetBranch { .. } => Some("hamt-get"),
        Instr::SwitchTag(_) => Some("switch-tag"),
        _ => None,
    }
}

fn is_loop_region(instr: &Instr, regions: &[NativeRegion]) -> bool {
    match instr {
        Instr::Loop { code, .. } => matches!(
            regions.get(*code),
            Some(NativeRegion::Candidate | NativeRegion::LoopCandidate)
        ),
        _ => false,
    }
}

const fn perceus_kind(instr: &Instr) -> Option<&'static str> {
    match instr {
        Instr::Dup { .. } => Some("dup"),
        Instr::Drop { .. } => Some("drop"),
        Instr::DropReuse { .. } | Instr::Reuse { .. } | Instr::ReuseRecord { .. } => Some("reuse"),
        _ => None,
    }
}

fn instr_jumps(instr: &Instr) -> Vec<usize> {
    let mut jumps = Vec::new();
    instr.for_each_pc_target(|pc| jumps.push(pc));
    jumps
}

const fn instr_family(instr: &Instr) -> &'static str {
    if let Some(family) = value_instr_family(instr) {
        return family;
    }
    match instr {
        Instr::Closure { .. }
        | Instr::ClosureSpec(_)
        | Instr::Apply { .. }
        | Instr::TailApply { .. }
        | Instr::Call { .. }
        | Instr::TailCall { .. }
        | Instr::CallDirect(_)
        | Instr::TailCallDirect(_)
        | Instr::FunctionBoundary { .. } => "call",
        Instr::Return { .. }
        | Instr::ReturnUnit
        | Instr::ReturnMulti { .. }
        | Instr::Jump { .. }
        | Instr::GuardInlined { .. }
        | Instr::Branch { .. }
        | Instr::CompareBranch { .. }
        | Instr::ListGetBranch { .. }
        | Instr::StringCharCodeAtBranch { .. }
        | Instr::CompareOrdBranch { .. }
        | Instr::SeqNextBranch { .. }
        | Instr::HamtGetBranch { .. }
        | Instr::SwitchTag(_)
        | Instr::Match { .. }
        | Instr::MatchFlag { .. }
        | Instr::MatchBranch { .. }
        | Instr::MatchFail
        | Instr::Loop { .. }
        | Instr::LoopExit { .. }
        | Instr::Raise { .. }
        | Instr::Die { .. }
        | Instr::FailureRethrow { .. }
        | Instr::Recovery { .. } => "ctrl",
        _ => "eff",
    }
}

const fn value_instr_family(instr: &Instr) -> Option<&'static str> {
    match instr {
        Instr::Literal { .. }
        | Instr::String { .. }
        | Instr::BigInt { .. }
        | Instr::Label { .. }
        | Instr::ServiceTag { .. }
        | Instr::Global { .. } => Some("const"),
        Instr::Binary { .. }
        | Instr::Compute { .. }
        | Instr::Not { .. }
        | Instr::Neg { .. }
        | Instr::IntBit { .. }
        | Instr::Primitive { .. }
        | Instr::StringPredicate { .. } => Some("alu"),
        Instr::Dup { .. }
        | Instr::Move { .. }
        | Instr::Drop { .. }
        | Instr::DropReuse { .. }
        | Instr::Reuse { .. }
        | Instr::ReuseRecord { .. }
        | Instr::BoxAggregate { .. }
        | Instr::UnboxBorrow { .. }
        | Instr::UnboxConsume { .. }
        | Instr::ArenaMake { .. }
        | Instr::ArenaAlloc { .. }
        | Instr::ArenaGet { .. }
        | Instr::Within { .. }
        | Instr::WithOwnerEvidence { .. }
        | Instr::ReadOwnerEvidence { .. } => Some("mem"),
        Instr::Construct { .. }
        | Instr::Project { .. }
        | Instr::ProjectOwned { .. }
        | Instr::UnpackOwned { .. }
        | Instr::Record { .. }
        | Instr::Field { .. }
        | Instr::FieldSlot { .. }
        | Instr::Update { .. }
        | Instr::Dictionary { .. }
        | Instr::Method { .. }
        | Instr::Structure { .. }
        | Instr::LoadPool { .. }
        | Instr::UnwrapOption { .. }
        | Instr::FromResult { .. } => Some("data"),
        Instr::VarMake { .. }
        | Instr::VarGet { .. }
        | Instr::VarSet { .. }
        | Instr::ReadCell { .. }
        | Instr::WriteCell { .. }
        | Instr::UpdateCell { .. }
        | Instr::RefMake { .. }
        | Instr::RefGet { .. }
        | Instr::RefSet { .. }
        | Instr::RefModify { .. }
        | Instr::RefSame { .. }
        | Instr::LazyMake { .. }
        | Instr::LazyForce { .. } => Some("cell"),
        _ => None,
    }
}

fn inspect_pools(prepared: &Prepared, phrase_codes: &BTreeSet<usize>) -> DisasmPools {
    let globals = prepared
        .globals
        .iter()
        .enumerate()
        .map(|(idx, &code)| {
            let (module, name) = prepared.global_names.get(idx).map_or_else(
                || (String::new(), format!("g{idx}")),
                |n| (n.module.clone(), n.name.clone()),
            );
            DisasmGlobal {
                index: idx,
                code,
                module,
                name,
                in_phrase: phrase_codes.contains(&code),
            }
        })
        .collect();

    let operations = prepared
        .operations
        .iter()
        .enumerate()
        .map(|(idx, op)| DisasmOp {
            index: idx,
            effect: op.effect.clone(),
            op: op.op.clone(),
            console_fallback: op.console_fallback.is_some(),
        })
        .collect();

    DisasmPools {
        globals,
        tags: prepared.tags.clone(),
        operations,
        dictionary_fields: prepared.dictionary_fields.clone(),
        loops: prepared.loops.clone(),
    }
}
