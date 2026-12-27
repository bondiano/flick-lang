//! Bytecode scanning, disallowed-op filtering, and callee parameter-borrowing
//! summary for Engine bounded scratch-arena placement (`#2564`).

use std::collections::BTreeSet;

use flick_core::ir::memory::{BytesIntrinsic, Intrinsic, ListIntrinsic};
use flick_core::ir::{BinOp, Pat};

use super::opcode::{CompiledFunction, Instr, Prepared, ValueSource};

/// Identifies instructions in `(pc + 1)..op.hit_pc` strictly dominated by a
/// guarded `CallDirect` / `TailCallDirect` guard-miss fallthrough, along with
/// the `(global_idx, init_code)` guards required to stay on the fast path.
pub(super) fn guarded_fallback_map(func: &CompiledFunction) -> (Vec<bool>, Vec<(usize, usize)>) {
    let len = func.instructions.len();
    let mut jump_targets = BTreeSet::new();
    for instr in &func.instructions {
        match instr {
            Instr::Jump { target } => {
                jump_targets.insert(*target);
            }
            Instr::Branch {
                then_pc, else_pc, ..
            }
            | Instr::CompareBranch {
                then_pc, else_pc, ..
            }
            | Instr::MatchBranch {
                then_pc, else_pc, ..
            } => {
                jump_targets.insert(*then_pc);
                jump_targets.insert(*else_pc);
            }
            Instr::GuardInlined { miss_pc, .. } => {
                jump_targets.insert(*miss_pc);
            }
            Instr::ListGetBranch {
                some_pc, none_pc, ..
            }
            | Instr::StringCharCodeAtBranch {
                some_pc, none_pc, ..
            } => {
                jump_targets.insert(*some_pc);
                jump_targets.insert(*none_pc);
            }
            Instr::SeqNextBranch {
                some_pc,
                none_pc,
                fallback_pc,
                ..
            }
            | Instr::HamtGetBranch {
                some_pc,
                none_pc,
                fallback_pc,
                ..
            } => {
                jump_targets.insert(*some_pc);
                jump_targets.insert(*none_pc);
                jump_targets.insert(*fallback_pc);
            }
            Instr::CompareOrdBranch {
                lt_pc,
                eq_pc,
                gt_pc,
                ..
            } => {
                jump_targets.insert(*lt_pc);
                jump_targets.insert(*eq_pc);
                jump_targets.insert(*gt_pc);
            }
            Instr::SwitchTag(op) => {
                jump_targets.insert(op.default_pc);
                for arm in &op.arms {
                    jump_targets.insert(arm.target_pc);
                }
            }
            _ => {}
        }
    }

    let mut is_fallback = vec![false; len];
    let mut guards = Vec::new();
    let mut seen_guards = BTreeSet::new();
    for (pc, instr) in func.instructions.iter().enumerate() {
        let (Instr::CallDirect(op) | Instr::TailCallDirect(op)) = instr else {
            continue;
        };
        if op.hit_pc > pc + 1
            && op.hit_pc <= len
            && ((pc + 1)..op.hit_pc).all(|k| !jump_targets.contains(&k))
        {
            is_fallback[(pc + 1)..op.hit_pc].fill(true);
            for &g in &op.guard_globals {
                if seen_guards.insert(g) {
                    guards.push(g);
                }
            }
        }
    }
    (is_fallback, guards)
}

pub(super) struct Candidate {
    pub(super) pc: usize,
    pub(super) dst: usize,
    pub(super) fields: Vec<usize>,
}

pub(super) fn collect_loop_body_codes(prepared: &Prepared) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    for func in &prepared.functions {
        for instr in &func.instructions {
            if let Instr::Loop { code, .. } = instr {
                out.insert(*code);
            }
        }
    }
    out
}

pub(super) fn has_self_tail_call(self_code: usize, func: &CompiledFunction) -> bool {
    func.instructions.iter().any(|i| match i {
        Instr::TailCall { code, .. } => *code == self_code,
        Instr::TailCallDirect(op) => op.code == self_code,
        _ => false,
    })
}

pub(super) fn scan_candidates(func: &CompiledFunction) -> Option<Vec<Candidate>> {
    let mut cands = Vec::new();
    for (pc, instr) in func.instructions.iter().enumerate() {
        match instr {
            Instr::Construct {
                dst,
                fields,
                dicts,
                rep,
                layout,
                ..
            } if !fields.is_empty()
                && dicts.is_empty()
                && rep.c_struct().is_none()
                && layout.is_none() =>
            {
                cands.push(Candidate {
                    pc,
                    dst: *dst,
                    fields: fields.clone(),
                });
            }
            Instr::Record { dst, fields, rep }
                if !fields.is_empty() && rep.c_struct().is_none() =>
            {
                cands.push(Candidate {
                    pc,
                    dst: *dst,
                    fields: fields.iter().map(|(_, s)| *s).collect(),
                });
            }
            _ => {}
        }
    }
    (!cands.is_empty()).then_some(cands)
}

pub(super) fn func_has_disallowed_ops(func: &CompiledFunction) -> bool {
    func.instructions.iter().any(|instr| {
        matches!(
            instr,
            Instr::Perform { .. }
                | Instr::PerformScalar { .. }
                | Instr::PerformUnitMemo { .. }
                | Instr::Handle { .. }
                | Instr::Try { .. }
                | Instr::TryCall(_)
                | Instr::ScopeRun { .. }
                | Instr::ScopeCurrent { .. }
                | Instr::ScopeAddFinalizer { .. }
                | Instr::ScopeAddFinalizerExit { .. }
                | Instr::ScopeAddClose { .. }
                | Instr::AcquireRelease { .. }
                | Instr::Bracket { .. }
                | Instr::Uninterruptible { .. }
                | Instr::Task { .. }
                | Instr::Await { .. }
                | Instr::Within { .. }
                | Instr::WithOwnerEvidence { .. }
                | Instr::GenerateStrict { .. }
                | Instr::GenerateLazy { .. }
                | Instr::Yield { .. }
                | Instr::ArenaMake { .. }
                | Instr::ArenaAlloc { .. }
                | Instr::ArenaGet { .. }
                | Instr::Arena { .. }
                | Instr::LazyMake { .. }
                | Instr::LazyForce { .. }
                | Instr::EffectExit { .. }
                | Instr::EffectCatchDefect { .. }
                | Instr::LayerSucceed { .. }
                | Instr::LayerMerge { .. }
                | Instr::LayerRun { .. }
                | Instr::LayerOp { .. }
                | Instr::AsyncOp { .. }
                | Instr::LocalArray { .. }
                | Instr::RefMake { .. }
                | Instr::RefSet { .. }
                | Instr::RefModify { .. }
                | Instr::HostIntrinsic { .. }
                | Instr::HostService { .. }
                | Instr::Cli { .. }
                | Instr::FunctionBoundary { .. }
        ) || is_ffi_or_plugin(instr)
    })
}

#[cfg(not(target_arch = "wasm32"))]
fn is_ffi_or_plugin(instr: &Instr) -> bool {
    #[cfg(feature = "vm-plugins")]
    if matches!(instr, Instr::Plugin { .. }) {
        return true;
    }
    matches!(instr, Instr::NativeFfi { .. })
}

#[cfg(target_arch = "wasm32")]
fn is_ffi_or_plugin(instr: &Instr) -> bool {
    #[cfg(feature = "vm-plugins")]
    if matches!(instr, Instr::Plugin { .. }) {
        return true;
    }
    let _ = instr;
    false
}

pub(super) const fn is_borrowing_primitive(kind: Intrinsic) -> bool {
    matches!(
        kind,
        Intrinsic::StringLength
            | Intrinsic::StringStartsWith
            | Intrinsic::StringIncludes
            | Intrinsic::String(_)
            | Intrinsic::Bytes(
                BytesIntrinsic::Length
                    | BytesIntrinsic::At
                    | BytesIntrinsic::Get
                    | BytesIntrinsic::Slice
                    | BytesIntrinsic::EqualConstantTime
                    | BytesIntrinsic::EncodeUtf8
                    | BytesIntrinsic::DecodeUtf8
                    | BytesIntrinsic::ToList
            )
            | Intrinsic::List(ListIntrinsic::Length)
            | Intrinsic::PrimitiveCompare
            | Intrinsic::Int(_)
            | Intrinsic::Float(_)
            | Intrinsic::FixedWidth(_)
            | Intrinsic::Show
    )
}

pub(super) fn pat_has_list_rest(pat: &Pat) -> bool {
    match pat {
        Pat::List(items, rest) => rest.is_some() || items.iter().any(pat_has_list_rest),
        Pat::Tuple(ps) | Pat::Con(_, ps) | Pat::Or(ps) => ps.iter().any(pat_has_list_rest),
        Pat::Record(fields) => fields.iter().any(|(_, p)| pat_has_list_rest(p)),
        Pat::As(inner, _) => pat_has_list_rest(inner),
        Pat::Wild | Pat::Bind(_) | Pat::Lit(_) => false,
    }
}

/// Computes monotone fixpoint callee parameter-borrowing summary (`true` = param
/// never escapes or gets stored into an escaping value).
pub(super) fn compute_param_borrows(prepared: &Prepared) -> Vec<Vec<bool>> {
    let n = prepared.functions.len();
    let mut borrows: Vec<Vec<bool>> = prepared
        .functions
        .iter()
        .enumerate()
        .map(|(code, f)| {
            if prepared.held.contains(&code) || func_has_disallowed_ops(f) {
                vec![false; f.params.len()]
            } else {
                vec![true; f.params.len()]
            }
        })
        .collect();

    let max_rounds = n.saturating_add(1).min(32);
    let mut converged = false;
    for _ in 0..max_rounds {
        let prev = borrows.clone();
        let mut changed = false;
        for (code, func) in prepared.functions.iter().enumerate() {
            if func.params.is_empty() || prev[code].iter().all(|&b| !b) {
                continue;
            }
            let mut next = vec![false; func.params.len()];
            for (idx, &param_slot) in func.params.iter().enumerate() {
                if prev[code][idx] && !slot_may_escape(func, param_slot, &prev) {
                    next[idx] = true;
                }
            }
            if next != prev[code] {
                changed = true;
                borrows[code] = next;
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }
    if !converged {
        for v in &mut borrows {
            v.fill(false);
        }
    }
    borrows
}

fn slot_may_escape(func: &CompiledFunction, start_slot: usize, borrows: &[Vec<bool>]) -> bool {
    let (is_fallback, _) = guarded_fallback_map(func);
    let mut tainted = BTreeSet::new();
    tainted.insert(start_slot);

    for _ in 0..8 {
        let before = tainted.len();
        for (pc, instr) in func.instructions.iter().enumerate() {
            if is_fallback[pc] {
                continue;
            }
            match instr {
                Instr::Move { dst, src }
                | Instr::Dup { src, dst }
                | Instr::Project {
                    dst, object: src, ..
                }
                | Instr::ProjectOwned {
                    dst, object: src, ..
                }
                | Instr::Field {
                    dst, object: src, ..
                }
                | Instr::FieldSlot {
                    dst, object: src, ..
                }
                | Instr::UnwrapOption {
                    dst, option: src, ..
                }
                | Instr::FromResult { dst, src }
                | Instr::UnboxBorrow { dst, object: src }
                | Instr::UnboxConsume { dst, object: src }
                | Instr::Match {
                    dst, object: src, ..
                } => {
                    if tainted.contains(src) {
                        tainted.insert(*dst);
                    }
                }
                Instr::UnpackOwned { object, dsts, .. } => {
                    if tainted.contains(object) {
                        for &(_, dst) in dsts {
                            tainted.insert(dst);
                        }
                    }
                }
                Instr::Construct { dst, fields, .. } => {
                    if fields.iter().any(|s| tainted.contains(s)) {
                        tainted.insert(*dst);
                    }
                }
                Instr::Record { dst, fields, .. }
                    if fields.iter().any(|(_, s)| tainted.contains(s)) =>
                {
                    tainted.insert(*dst);
                }
                _ => {}
            }
        }
        if tainted.len() == before {
            break;
        }
    }

    func.instructions
        .iter()
        .enumerate()
        .any(|(pc, instr)| !is_fallback[pc] && instr_escapes_tainted(instr, &tainted, borrows))
}

// Concatenation can return either input unchanged. Fusing a cell read
// into the operation does not shorten the lifetime of the other input.
pub(super) fn is_list_concat(instr: &Instr) -> bool {
    matches!(
        instr,
        Instr::Binary {
            op: BinOp::ListConcat,
            ..
        } | Instr::Compute {
            op: BinOp::ListConcat,
            ..
        }
    )
}

fn instr_escapes_tainted(instr: &Instr, tainted: &BTreeSet<usize>, borrows: &[Vec<bool>]) -> bool {
    let hit = |s: &usize| tainted.contains(s);
    match instr {
        Instr::Return { value }
        | Instr::Raise { src: value }
        | Instr::Die { src: value }
        | Instr::FailureRethrow { src: value }
        | Instr::VarMake { src: value, .. }
        | Instr::VarSet { value, .. }
        | Instr::WriteCell { value, .. }
        | Instr::BoxAggregate { value, .. } => hit(value),
        Instr::LoopExit { value: Some(v), .. } => hit(v),
        Instr::ReturnMulti { values } => values.iter().any(hit),
        Instr::Closure { captures, .. } => captures.iter().any(hit),
        Instr::ClosureSpec(op) => op.captures.iter().any(hit),
        Instr::Apply {
            function, argument, ..
        }
        | Instr::TailApply {
            function, argument, ..
        } => hit(function) || hit(argument),
        Instr::Call { code, args, .. } => args_escape_callee(*code, args, tainted, borrows),
        Instr::CallDirect(op) => args_escape_callee(op.code, &op.args, tainted, borrows),
        Instr::TailCall { args, .. } | Instr::Loop { args, .. } | Instr::ListCb { args, .. } => {
            args.iter().any(hit)
        }
        Instr::TailCallDirect(op) => op.args.iter().any(hit),
        Instr::Dictionary { entries, .. } => entries.iter().any(|(_, s, _)| hit(s)),
        Instr::Update { object, values, .. } => hit(object) || values.iter().any(hit),
        Instr::Reuse {
            object,
            fields,
            dicts,
            ..
        } => hit(object) || fields.iter().any(hit) || dicts.iter().any(hit),
        Instr::ReuseRecord { object, fields, .. } => {
            hit(object) || fields.iter().any(|(_, s)| hit(s))
        }
        Instr::UpdateCell {
            right: ValueSource::Slot(s),
            ..
        } => hit(s),
        instr if is_list_concat(instr) => {
            let mut escapes = false;
            instr.for_each_read_slot(|s| escapes |= tainted.contains(&s));
            escapes
        }
        Instr::Primitive { kind, args, .. } => {
            !is_borrowing_primitive(*kind) && args.iter().any(hit)
        }
        Instr::ListSortBy { cmp, list, .. } => hit(cmp) || hit(list),
        Instr::SeqOpen { source, .. }
        | Instr::SeqOfList { list: source, .. }
        | Instr::SeqToList { seq: source, .. } => hit(source),
        _ => false,
    }
}

fn args_escape_callee(
    callee: usize,
    args: &[usize],
    tainted: &BTreeSet<usize>,
    borrows: &[Vec<bool>],
) -> bool {
    let summary = borrows.get(callee);
    for (idx, s) in args.iter().enumerate() {
        let is_borrowed = summary.and_then(|v| v.get(idx)).copied().unwrap_or(false);
        if !is_borrowed && tainted.contains(s) {
            return true;
        }
    }
    false
}
