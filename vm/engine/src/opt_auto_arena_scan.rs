//! What the instructions of a function do with the values they read, for the
//! placement of objects in the scratch arena of a frame.

use std::collections::BTreeSet;
use std::mem;

use flick_core::ir::BinOp;
use flick_core::ir::memory::{BytesIntrinsic, Intrinsic, ListIntrinsic};

use super::opcode::{CompiledFunction, Instr, Prepared};

/// Identifies instructions in `(pc + 1)..op.hit_pc` strictly dominated by a
/// guarded `CallDirect` / `TailCallDirect` guard-miss fallthrough, along with
/// the `(global_idx, init_code)` guards required to stay on the fast path.
pub(super) fn guarded_fallback_map(func: &CompiledFunction) -> (Vec<bool>, Vec<(usize, usize)>) {
    let len = func.instructions.len();
    let mut jump_targets = BTreeSet::new();
    for instr in &func.instructions {
        instr.for_each_pc_target(|pc| {
            jump_targets.insert(pc);
        });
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

/// What the placement asks of all functions, found in one look at each.
#[derive(Default)]
pub(super) struct Summary {
    /// The functions that are the body of a loop.
    pub(super) loop_bodies: BTreeSet<usize>,
    /// Whether each parameter may turn out to be borrowed.
    borrows: Vec<Vec<bool>>,
    /// Both answers of [`guarded_fallback_map`].
    fallbacks: Vec<Vec<bool>>,
    pub(super) guards: Vec<Vec<(usize, usize)>>,
}

impl Summary {
    pub(super) fn of(prepared: &Prepared) -> Self {
        let mut all = Self::default();
        for (code, func) in prepared.functions.looks().enumerate() {
            for instr in &func.instructions {
                if let Instr::Loop { code, .. } = instr {
                    all.loop_bodies.insert(*code);
                }
            }
            let may_borrow = !prepared.held.contains(&code) && !func_has_disallowed_ops(&func);
            all.borrows.push(vec![may_borrow; func.params.len()]);
            let (is_fallback, guards) = guarded_fallback_map(&func);
            all.fallbacks.push(is_fallback);
            all.guards.push(guards);
        }
        all
    }
}

pub(super) fn has_self_tail_call(self_code: usize, func: &CompiledFunction) -> bool {
    func.instructions.iter().any(|i| match i {
        Instr::TailCall { code, .. } => *code == self_code,
        Instr::TailCallDirect(op) => op.code == self_code,
        _ => false,
    })
}

/// The object of `instr` that an arena may hold.
fn candidate(pc: usize, instr: &Instr) -> Option<Candidate> {
    let (dst, fields) = match instr {
        Instr::Construct {
            dst,
            fields,
            dicts,
            rep,
            layout,
            ..
        } if dicts.is_empty() && rep.c_struct().is_none() && layout.is_none() => {
            (*dst, fields.clone())
        }
        Instr::Record { dst, fields, rep } if rep.c_struct().is_none() => {
            (*dst, fields.iter().map(|&(_, slot)| slot).collect())
        }
        _ => return None,
    };
    (!fields.is_empty()).then_some(Candidate { pc, dst, fields })
}

pub(super) fn scan_candidates(func: &CompiledFunction) -> Option<Vec<Candidate>> {
    let cands: Vec<Candidate> = func
        .instructions
        .iter()
        .enumerate()
        .filter_map(|(pc, instr)| candidate(pc, instr))
        .collect();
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

const fn is_borrowing_primitive(kind: Intrinsic) -> bool {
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

/// Where the values of a function can go.
#[derive(Default)]
pub(super) struct Flows {
    /// Slots whose value may outlive the frame, or get into an object that is
    /// counted: such an object can wait for its release longer than an arena lives.
    pub(super) escapes: Vec<usize>,
    /// `(to, from, part)`: `to` is what `from` is, or a part of it.
    aliases: Vec<(usize, usize, bool)>,
    /// `(field, object)` of the objects an arena may hold.
    fields: Vec<(usize, usize)>,
}

impl Flows {
    /// Reads the instructions that are not a guarded fallback. One that is not
    /// named here lets everything it reads escape.
    pub(super) fn of(func: &CompiledFunction, is_fallback: &[bool], borrows: &[Vec<bool>]) -> Self {
        let mut flows = Self::default();
        for (pc, instr) in func.instructions.iter().enumerate() {
            if !is_fallback[pc] {
                flows.add(pc, instr, borrows);
            }
        }
        flows
    }

    fn add(&mut self, pc: usize, instr: &Instr, borrows: &[Vec<bool>]) {
        match instr {
            Instr::Move { dst, src } | Instr::Dup { src, dst } => {
                self.aliases.push((*dst, *src, false));
            }
            Instr::Project {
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
            | Instr::UnboxBorrow { dst, object: src }
            | Instr::UnboxConsume { dst, object: src }
            | Instr::ListGetBranch {
                dst: Some(dst),
                list: src,
                ..
            }
            | Instr::HamtGetBranch {
                dst: Some(dst),
                map: src,
                ..
            } => self.aliases.push((*dst, *src, true)),
            Instr::UnpackOwned {
                object,
                reuse_dst: None,
                dsts,
                ..
            } => {
                for &(_, dst) in dsts {
                    self.aliases.push((dst, *object, true));
                }
            }
            Instr::Call { code, args, .. } => self.add_call(&borrows[*code], args),
            Instr::CallDirect(op) => self.add_call(&borrows[op.code], &op.args),
            Instr::Binary { op, .. } | Instr::Compute { op, .. } if *op != BinOp::ListConcat => {}
            Instr::Primitive { kind, .. } if is_borrowing_primitive(*kind) => {}
            Instr::Drop { .. }
            | Instr::DropReuse { .. }
            | Instr::Not { .. }
            | Instr::Neg { .. }
            | Instr::IntBit { .. }
            | Instr::StringPredicate { .. }
            | Instr::MatchFlag { .. }
            | Instr::MatchBranch { .. }
            | Instr::SwitchTag(_)
            | Instr::RefSame { .. }
            | Instr::Branch { .. }
            | Instr::CompareBranch { .. }
            | Instr::CompareOrdBranch { .. }
            | Instr::ListGetBranch { dst: None, .. }
            | Instr::HamtGetBranch { dst: None, .. }
            | Instr::StringCharCodeAtBranch { .. } => {}
            _ => {
                if let Some(object) = candidate(pc, instr) {
                    for field in object.fields {
                        self.fields.push((field, object.dst));
                    }
                } else {
                    instr.for_each_read_slot(|slot| self.escapes.push(slot));
                }
            }
        }
    }

    fn add_call(&mut self, borrowed: &[bool], args: &[usize]) {
        for (at, &arg) in args.iter().enumerate() {
            if borrowed.get(at) != Some(&true) {
                self.escapes.push(arg);
            }
        }
    }

    /// The slots whose value escapes, and those a part of whose value does.
    pub(super) fn escaping(&self, slots: usize) -> (Vec<bool>, Vec<bool>) {
        let mut whole = vec![false; slots];
        let mut parts = vec![false; slots];
        for &slot in &self.escapes {
            whole[slot] = true;
        }
        let mut changed = true;
        while mem::take(&mut changed) {
            for &(to, from, part) in &self.aliases {
                let (is_whole, is_part) = (whole[to], parts[to]);
                changed |= raise(&mut parts[from], is_part || (part && is_whole));
                changed |= raise(&mut whole[from], is_whole && !part);
            }
            for &(field, object) in &self.fields {
                let escapes = whole[object] || parts[object];
                changed |= raise(&mut whole[field], escapes);
            }
        }
        (whole, parts)
    }
}

fn raise(flag: &mut bool, to: bool) -> bool {
    let raised = to && !*flag;
    *flag |= to;
    raised
}

/// Computes monotone fixpoint callee parameter-borrowing summary (`true` = param
/// never escapes or gets stored into an escaping value).
pub(super) fn compute_param_borrows(prepared: &Prepared, all: &Summary) -> Vec<Vec<bool>> {
    let n = prepared.functions.len();
    let mut borrows = all.borrows.clone();
    let max_rounds = n.saturating_add(1).min(32);
    let mut converged = false;
    for _ in 0..max_rounds {
        let prev = borrows.clone();
        let mut changed = false;
        for code in 0..n {
            if prev[code].iter().all(|&b| !b) {
                continue;
            }
            let func = prepared.functions.look(code);
            let mut flows = Flows::of(&func, &all.fallbacks[code], &prev);
            // an object of the callee is counted when the callee has no arena
            flows
                .escapes
                .extend(flows.fields.iter().map(|&(field, _)| field));
            let (whole, parts) = flows.escaping(func.slots);
            let next: Vec<bool> = func
                .params
                .iter()
                .zip(&prev[code])
                .map(|(&param, &before)| before && !whole[param] && !parts[param])
                .collect();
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
