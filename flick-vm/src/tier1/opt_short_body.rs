//! Short pure function template analysis, linear-slot verification, and
//! caller-register splicing helpers (`#981` Commit 3).

use std::collections::{BTreeSet, VecDeque};
use std::mem;

use flick_core::ir::memory::MemorySpan;

use super::opcode::{
    CompiledFunction, Immediate, Instr, MAX_TAIL_ARGS, PoolNodeKind, PoolVal, Prepared, ValueSource,
};
use super::opt_remap::remap_tpl_instr;
use super::opt_slots::{instr_dst, instr_reads_slot, instr_writes_slot};

const MAX_INLINE_INSTRS: usize = 14;

#[derive(Clone)]
pub(super) struct ShortPureTemplate {
    pub(super) params: Vec<usize>,
    pub(super) slots: usize,
    pub(super) instructions: Vec<Instr>,
    pub(super) spans: Vec<Option<MemorySpan>>,
    pub(super) has_trailing_call: bool,
    pub(super) has_inner_call: bool,
}

pub(super) struct SpliceEmit {
    pub(super) items: Vec<(Instr, Option<MemorySpan>, bool)>,
    pub(super) jump_after_rel: Option<usize>,
    pub(super) needed_slots: usize,
}

/// Returns the set of function indices that can reach themselves via static or
/// closure code references.
pub(super) fn compute_recursive_codes(prepared: &Prepared) -> BTreeSet<usize> {
    let n = prepared.functions.len();
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    for (u, func) in prepared.functions.iter().enumerate() {
        for instr in &func.instructions {
            match instr {
                Instr::Call { code, .. }
                | Instr::TailCall { code, .. }
                | Instr::Closure { code, .. }
                | Instr::Loop { code, .. } => {
                    if *code < n {
                        adj[u].insert(*code);
                    }
                }
                Instr::ClosureSpec {
                    base_code,
                    spec_code,
                    ..
                } => {
                    for c in [*base_code, *spec_code] {
                        if c < n {
                            adj[u].insert(c);
                        }
                    }
                }
                Instr::LoadPool { pool_id, .. } => {
                    collect_pool_codes(prepared, *pool_id, &mut adj[u]);
                }
                Instr::Global { global, .. } => {
                    if let Some(&init_c) = prepared.globals.get(*global)
                        && init_c < n
                    {
                        adj[u].insert(init_c);
                    }
                }
                _ => {}
            }
        }
    }

    let mut recursive = BTreeSet::new();
    for start in 0..n {
        let mut visited = vec![false; n];
        let mut queue: VecDeque<usize> = adj[start].iter().copied().collect();
        for &v in &adj[start] {
            visited[v] = true;
        }
        while let Some(cur) = queue.pop_front() {
            if cur == start {
                recursive.insert(start);
                break;
            }
            for &nxt in &adj[cur] {
                if !visited[nxt] {
                    visited[nxt] = true;
                    queue.push_back(nxt);
                }
            }
        }
    }
    recursive
}

fn push_pool_val_code(v: &PoolVal, n: usize, out: &mut BTreeSet<usize>, stack: &mut Vec<usize>) {
    match v {
        PoolVal::StaticClosure(c) if *c < n => {
            out.insert(*c);
        }
        PoolVal::Node(child) => stack.push(*child),
        _ => {}
    }
}

fn collect_pool_codes(prepared: &Prepared, root_id: usize, out: &mut BTreeSet<usize>) {
    let mut stack = vec![root_id];
    let n = prepared.functions.len();
    while let Some(id) = stack.pop() {
        let Some(entry) = prepared.dict_pool.get(id) else {
            continue;
        };
        match &entry.kind {
            PoolNodeKind::Closure { code, captures } => {
                if *code < n {
                    out.insert(*code);
                }
                for c in captures {
                    push_pool_val_code(c, n, out, &mut stack);
                }
            }
            PoolNodeKind::Dictionary { entries } => {
                for (_, _, v) in entries {
                    push_pool_val_code(v, n, out, &mut stack);
                }
            }
            PoolNodeKind::Tagged { fields, dicts, .. } => {
                for v in fields.iter().chain(dicts.iter()) {
                    push_pool_val_code(v, n, out, &mut stack);
                }
            }
            PoolNodeKind::Record { fields } => {
                for (_, v) in fields {
                    push_pool_val_code(v, n, out, &mut stack);
                }
            }
        }
    }
}

pub(super) fn analyze_short_pure(func: &CompiledFunction) -> Option<ShortPureTemplate> {
    let len = func.instructions.len();
    if len == 0 || len > MAX_INLINE_INSTRS {
        return None;
    }
    let mut param_set = BTreeSet::new();
    for &p in &func.params {
        if p >= func.slots || !param_set.insert(p) {
            return None;
        }
    }
    for instr in &func.instructions {
        if func.params.iter().any(|&p| instr_writes_slot(instr, p)) {
            return None;
        }
    }

    let body_start = match &func.instructions[0] {
        Instr::MatchBranch {
            then_pc,
            else_pc: 1,
            ..
        } if *then_pc >= 2 && *then_pc < len => {
            if !matches!(func.instructions[*then_pc - 1], Instr::MatchFail) {
                return None;
            }
            if !func.instructions[1..*then_pc - 1]
                .iter()
                .all(|ins| matches!(ins, Instr::Drop { .. }))
            {
                return None;
            }
            *then_pc
        }
        _ => 0,
    };

    let ret_opt = match &func.instructions[len - 1] {
        Instr::Return { value } => Some(*value),
        Instr::ReturnUnit => None,
        _ => return None,
    };

    let mut has_trailing_call = false;
    let mut has_inner_call = false;
    let mut pc = body_start;
    while pc < len - 1 {
        if let Instr::LoadPool { hit_pc, .. } = &func.instructions[pc] {
            if *hit_pc <= pc || *hit_pc >= len {
                return None;
            }
            for sub in &func.instructions[pc + 1..*hit_pc] {
                if !is_pure_local_op(sub) {
                    return None;
                }
            }
            pc = *hit_pc;
            continue;
        }
        if matches!(
            func.instructions[pc],
            Instr::Call { .. }
                | Instr::TailCall { .. }
                | Instr::Apply { .. }
                | Instr::TailApply { .. }
        ) {
            has_inner_call = true;
            if pc == len - 2
                && let Some(ret_v) = ret_opt
                && is_trailing_call(&func.instructions[pc], ret_v)
            {
                has_trailing_call = true;
                pc += 1;
                continue;
            }
            if matches!(
                func.instructions[pc],
                Instr::TailCall { .. } | Instr::TailApply { .. }
            ) {
                return None;
            }
            pc += 1;
            continue;
        }
        if !is_pure_local_op(&func.instructions[pc]) {
            return None;
        }
        pc += 1;
    }

    if !verify_linear_cleanup(func, body_start, ret_opt) {
        return None;
    }

    Some(ShortPureTemplate {
        params: func.params.clone(),
        slots: func.slots,
        instructions: func.instructions.clone(),
        spans: func.spans.clone(),
        has_trailing_call,
        has_inner_call,
    })
}

fn is_trailing_call(instr: &Instr, ret_val: usize) -> bool {
    match instr {
        Instr::Call { dst, .. }
        | Instr::TailCall { dst, .. }
        | Instr::Apply { dst, .. }
        | Instr::TailApply { dst, .. } => *dst == ret_val,
        _ => false,
    }
}

fn is_pure_local_op(instr: &Instr) -> bool {
    match instr {
        Instr::Literal { .. }
        | Instr::String { .. }
        | Instr::BigInt { .. }
        | Instr::Label { .. }
        | Instr::ServiceTag { .. }
        | Instr::Dup { .. }
        | Instr::Move { .. }
        | Instr::Drop { .. }
        | Instr::Binary { .. }
        | Instr::Not { .. }
        | Instr::Neg { .. }
        | Instr::StringPredicate { .. }
        | Instr::Construct { .. }
        | Instr::DropReuse { .. }
        | Instr::Reuse { .. }
        | Instr::ReuseRecord { .. }
        | Instr::BoxAggregate { .. }
        | Instr::UnboxBorrow { .. }
        | Instr::UnboxConsume { .. }
        | Instr::Project { .. }
        | Instr::ProjectOwned { .. }
        | Instr::Record { .. }
        | Instr::Field { .. }
        | Instr::FieldSlot { .. }
        | Instr::Update { .. }
        | Instr::Match { .. }
        | Instr::MatchFlag { .. }
        | Instr::Closure { .. }
        | Instr::Dictionary { .. }
        | Instr::Method { .. }
        | Instr::Structure { .. } => true,
        Instr::Compute { left, right, .. } => {
            !matches!(left, ValueSource::Cell(_)) && !matches!(right, ValueSource::Cell(_))
        }
        Instr::ClosureSpec { hit_pc, .. } => *hit_pc == 0,
        _ => false,
    }
}

fn verify_linear_cleanup(
    func: &CompiledFunction,
    body_start: usize,
    ret_opt: Option<usize>,
) -> bool {
    let mut live: BTreeSet<usize> = func.params.iter().copied().collect();
    if body_start > 0 {
        let Instr::MatchBranch { object, .. } = &func.instructions[0] else {
            return false;
        };
        if !live.contains(object) {
            return false;
        }
        let mut else_live = live.clone();
        for ins in &func.instructions[1..body_start - 1] {
            let Instr::Drop { src } = ins else {
                return false;
            };
            if !else_live.remove(src) {
                return false;
            }
        }
    }

    let len = func.instructions.len();
    let mut pc = body_start;
    while pc < len - 1 {
        if let Instr::LoadPool { dst, hit_pc, .. } = &func.instructions[pc] {
            if live.contains(dst) {
                return false;
            }
            let mut fb_live = live.clone();
            for sub in &func.instructions[pc + 1..*hit_pc] {
                if !step_linear_op(sub, func.slots, &mut fb_live) {
                    return false;
                }
            }
            live.insert(*dst);
            if fb_live != live {
                return false;
            }
            pc = *hit_pc;
            continue;
        }
        if !step_linear_op(&func.instructions[pc], func.slots, &mut live) {
            return false;
        }
        pc += 1;
    }

    match ret_opt {
        Some(v) => live.len() == 1 && live.contains(&v),
        None => live.is_empty(),
    }
}

#[allow(clippy::too_many_lines)]
fn step_linear_op(instr: &Instr, max_slots: usize, live: &mut BTreeSet<usize>) -> bool {
    let take = |s: usize, lv: &mut BTreeSet<usize>| s < max_slots && lv.remove(&s);
    let borrow = |s: usize, lv: &BTreeSet<usize>| s < max_slots && lv.contains(&s);

    let inputs_ok = match instr {
        Instr::Literal { .. }
        | Instr::String { .. }
        | Instr::BigInt { .. }
        | Instr::Label { .. }
        | Instr::ServiceTag { .. } => true,
        Instr::Dup { src, .. }
        | Instr::UnboxBorrow { object: src, .. }
        | Instr::Project { object: src, .. }
        | Instr::Field { object: src, .. }
        | Instr::FieldSlot { object: src, .. }
        | Instr::Match { object: src, .. }
        | Instr::MatchFlag { object: src, .. }
        | Instr::Method {
            dictionary: src, ..
        }
        | Instr::Structure { object: src, .. } => borrow(*src, live),
        Instr::Move { src, .. }
        | Instr::Drop { src }
        | Instr::Not { src, .. }
        | Instr::Neg { src, .. }
        | Instr::DropReuse { object: src, .. }
        | Instr::BoxAggregate { value: src, .. }
        | Instr::UnboxConsume { object: src, .. }
        | Instr::ProjectOwned { object: src, .. } => take(*src, live),
        Instr::Binary { left, right, .. }
        | Instr::StringPredicate {
            needle: left,
            subject: right,
            ..
        }
        | Instr::Apply {
            function: left,
            argument: right,
            ..
        }
        | Instr::TailApply {
            function: left,
            argument: right,
            ..
        } => take(*left, live) && take(*right, live),
        Instr::Compute { left, right, .. } => {
            let l_ok = match left {
                ValueSource::Slot(s) => take(*s, live),
                ValueSource::Immediate(_) => true,
                ValueSource::Cell(_) => false,
            };
            l_ok && match right {
                ValueSource::Slot(s) => take(*s, live),
                ValueSource::Immediate(_) => true,
                ValueSource::Cell(_) => false,
            }
        }
        Instr::Construct { fields, dicts, .. } => {
            fields.iter().chain(dicts.iter()).all(|&s| take(s, live))
        }
        Instr::Reuse {
            object,
            fields,
            dicts,
            ..
        } => take(*object, live) && fields.iter().chain(dicts.iter()).all(|&s| take(s, live)),
        Instr::ReuseRecord { object, fields, .. } => {
            take(*object, live) && fields.iter().all(|&(_, s)| take(s, live))
        }
        Instr::Record { fields, .. } => fields.iter().all(|&(_, s)| take(s, live)),
        Instr::Update { object, values, .. } => {
            take(*object, live) && values.iter().all(|&s| take(s, live))
        }
        Instr::Closure { captures, .. } | Instr::ClosureSpec { captures, .. } => {
            captures.iter().all(|&s| take(s, live))
        }
        Instr::Dictionary { entries, .. } => entries.iter().all(|&(_, s, _)| take(s, live)),
        Instr::Call { args, .. } | Instr::TailCall { args, .. } => {
            args.iter().all(|&s| take(s, live))
        }
        _ => false,
    };
    if !inputs_ok {
        return false;
    }
    if let Some(d) = instr_dst(instr)
        && (d >= max_slots || !live.insert(d))
    {
        return false;
    }
    true
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
pub(super) fn build_spliced_chunk(
    tpl: &ShortPureTemplate,
    caller_args: &[usize],
    caller_dst: usize,
    scratch_base: usize,
    is_tail_site: bool,
    guard_callee: Option<(usize, usize)>,
    fallback: Vec<(Instr, Option<MemorySpan>)>,
    site_span: Option<MemorySpan>,
) -> Option<SpliceEmit> {
    if caller_args.len() != tpl.params.len() {
        return None;
    }
    let mut arg_set = BTreeSet::new();
    for &a in caller_args {
        if !arg_set.insert(a) {
            return None;
        }
    }

    let len = tpl.instructions.len();
    let ret_opt = match &tpl.instructions[len - 1] {
        Instr::Return { value } => Some(*value),
        Instr::ReturnUnit => None,
        _ => return None,
    };

    let mut slot_map: Vec<usize> = (0..tpl.slots).map(|s| scratch_base + s).collect();
    for (&p, &a) in tpl.params.iter().zip(caller_args) {
        slot_map[p] = a;
    }

    let direct_ret = if let Some(ret_s) = ret_opt {
        !tpl.params.contains(&ret_s)
            && !arg_set.contains(&caller_dst)
            && len >= 2
            && instr_dst(&tpl.instructions[len - 2]) == Some(ret_s)
            && !instr_reads_slot(&tpl.instructions[len - 2], ret_s)
            && !tpl.instructions[..len - 1]
                .iter()
                .any(|ins| matches!(ins, Instr::LoadPool { hit_pc, .. } if *hit_pc == len - 1))
    } else {
        false
    };
    if !is_tail_site && !direct_ret && !tpl.has_inner_call {
        return None;
    }
    if let (true, Some(ret_s)) = (direct_ret, ret_opt) {
        slot_map[ret_s] = caller_dst;
    }

    let mut items: Vec<(Instr, Option<MemorySpan>, bool)> = Vec::new();
    // Placeholder `miss_pc` at index 0; patched to `miss_rel` below.
    items.push((
        Instr::GuardInlined {
            callee: guard_callee,
            miss_pc: 0,
        },
        site_span,
        false,
    ));

    let body_offset = 1usize;
    for (k, (ins, sp)) in tpl.instructions[..len - 1]
        .iter()
        .zip(&tpl.spans[..len - 1])
        .enumerate()
    {
        let mut mapped = remap_tpl_instr(ins, &slot_map, body_offset);
        if k == len - 2 && tpl.has_trailing_call {
            adjust_trailing_call_mode(&mut mapped, is_tail_site);
        }
        items.push((mapped, sp.or(site_span), false));
    }

    let mut jump_after_rel = None;
    if is_tail_site {
        let ret_instr = match ret_opt {
            Some(ret_s) => Instr::Return {
                value: slot_map[ret_s],
            },
            None => Instr::ReturnUnit,
        };
        items.push((ret_instr, tpl.spans[len - 1].or(site_span), false));
    } else {
        match ret_opt {
            Some(ret_s) => {
                let mapped_ret = slot_map[ret_s];
                if mapped_ret != caller_dst {
                    items.push((
                        Instr::Move {
                            dst: caller_dst,
                            src: mapped_ret,
                        },
                        site_span,
                        false,
                    ));
                }
            }
            None => {
                items.push((
                    Instr::Literal {
                        dst: caller_dst,
                        value: Immediate::Unit,
                    },
                    site_span,
                    false,
                ));
            }
        }
        let j_rel = items.len();
        items.push((Instr::Jump { target: 0 }, site_span, false));
        jump_after_rel = Some(j_rel);
    }

    let miss_rel = items.len();
    if let Instr::GuardInlined { miss_pc, .. } = &mut items[0].0 {
        *miss_pc = miss_rel;
    }
    for (fb_ins, fb_sp) in fallback {
        items.push((fb_ins, fb_sp, true));
    }

    Some(SpliceEmit {
        items,
        jump_after_rel,
        needed_slots: scratch_base + tpl.slots,
    })
}

fn adjust_trailing_call_mode(instr: &mut Instr, is_tail_site: bool) {
    if is_tail_site {
        match instr {
            Instr::Call { dst, code, args } if args.len() <= MAX_TAIL_ARGS => {
                *instr = Instr::TailCall {
                    dst: *dst,
                    code: *code,
                    args: mem::take(args),
                };
            }
            Instr::Apply {
                dst,
                function,
                argument,
            } => {
                *instr = Instr::TailApply {
                    dst: *dst,
                    function: *function,
                    argument: *argument,
                };
            }
            _ => {}
        }
    } else {
        match instr {
            Instr::TailCall { dst, code, args } => {
                *instr = Instr::Call {
                    dst: *dst,
                    code: *code,
                    args: mem::take(args),
                };
            }
            Instr::TailApply {
                dst,
                function,
                argument,
            } => {
                *instr = Instr::Apply {
                    dst: *dst,
                    function: *function,
                    argument: *argument,
                };
            }
            _ => {}
        }
    }
}

pub(super) fn shift_rel_targets(instr: &mut Instr, base_pc: usize) {
    match instr {
        Instr::GuardInlined { miss_pc, .. } => *miss_pc += base_pc,
        Instr::MatchBranch {
            then_pc, else_pc, ..
        } => {
            *then_pc += base_pc;
            *else_pc += base_pc;
        }
        Instr::LoadPool { hit_pc, .. } | Instr::UnpackOwned { hit_pc, .. } => *hit_pc += base_pc,
        _ => {}
    }
}
