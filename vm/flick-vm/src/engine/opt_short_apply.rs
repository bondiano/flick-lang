//! Short pure call/application splicing onto caller scratch registers and tail
//! application forwarding (`#981` Commit 3).
//!
//! Soundness of guarded short-application splicing is proved in Lean in
//! `formal/Formal/Bytecode/Opt/ShortApply.lean` (`Flick.Bytecode.shortApply_sim`
//! and `Flick.Bytecode.shortApply_translate_correct`).

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::MemorySpan;

use super::opcode::{CompiledFunction, Instr, PoolNodeKind, PoolVal, Prepared};
use super::opt_pc::{
    collect_jump_targets, compute_fallback_pcs, is_block_end, remap_instr_targets,
};
use super::opt_short_body::{
    ShortPureTemplate, SpliceEmit, analyze_short_pure, build_spliced_chunk,
    compute_recursive_codes, shift_rel_targets,
};
use super::opt_slots::{collect_branch_targets, instr_dst};
use super::opt_tail_fwd::{elide_local_inlined_closures, forward_tail_calls};

const MAX_CALLER_INSTRS: usize = 160;

#[derive(Default)]
struct SlotEnv {
    closure: BTreeMap<usize, usize>,
    pool: BTreeMap<usize, usize>,
    tagged_closures: BTreeMap<usize, Vec<Option<usize>>>,
}

impl SlotEnv {
    fn clear(&mut self) {
        self.closure.clear();
        self.pool.clear();
        self.tagged_closures.clear();
    }

    fn kill(&mut self, slot: usize) {
        self.closure.remove(&slot);
        self.pool.remove(&slot);
        self.tagged_closures.remove(&slot);
    }

    fn copy_slot(&mut self, src: usize, dst: usize) {
        self.kill(dst);
        if let Some(&c) = self.closure.get(&src) {
            self.closure.insert(dst, c);
        }
        if let Some(&p) = self.pool.get(&src) {
            self.pool.insert(dst, p);
        }
        if let Some(fs) = self.tagged_closures.get(&src).cloned() {
            self.tagged_closures.insert(dst, fs);
        }
    }

    fn set_pool(&mut self, prepared: &Prepared, dst: usize, pool_id: usize) {
        self.kill(dst);
        let Some(entry) = prepared.dict_pool.get(pool_id) else {
            return;
        };
        self.pool.insert(dst, pool_id);
        match &entry.kind {
            PoolNodeKind::Closure { code, .. } => {
                self.closure.insert(dst, *code);
            }
            PoolNodeKind::Tagged { fields, .. } => {
                let f_codes = fields
                    .iter()
                    .map(|pv| pool_val_closure_code(prepared, pv))
                    .collect();
                self.tagged_closures.insert(dst, f_codes);
            }
            _ => {}
        }
    }

    fn apply_pool_val(&mut self, prepared: &Prepared, dst: usize, pv: &PoolVal) {
        self.kill(dst);
        match pv {
            PoolVal::StaticClosure(code) => {
                self.closure.insert(dst, *code);
            }
            PoolVal::Node(pid) => self.set_pool(prepared, dst, *pid),
            PoolVal::Immediate(_) | PoolVal::String(_) => {}
        }
    }
}

fn pool_val_closure_code(prepared: &Prepared, pv: &PoolVal) -> Option<usize> {
    match pv {
        PoolVal::StaticClosure(c) => Some(*c),
        PoolVal::Node(pid) => match &prepared.dict_pool.get(*pid)?.kind {
            PoolNodeKind::Closure { code, .. } => Some(*code),
            _ => None,
        },
        PoolVal::Immediate(_) | PoolVal::String(_) => None,
    }
}

fn template_return_closure_code(prepared: &Prepared, tpl: &ShortPureTemplate) -> Option<usize> {
    let len = tpl.instructions.len();
    if len < 2 {
        return None;
    }
    let Instr::Return { value: ret_s } = &tpl.instructions[len - 1] else {
        return None;
    };
    match &tpl.instructions[len - 2] {
        Instr::Closure { dst, code, .. } if dst == ret_s => Some(*code),
        Instr::ClosureSpec(op) if op.dst == *ret_s => Some(op.spec_code),
        Instr::LoadPool { dst, pool_id, .. } if dst == ret_s => {
            match &prepared.dict_pool.get(*pool_id)?.kind {
                PoolNodeKind::Closure { code, .. } => Some(*code),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn is_ref_set_partial_wrapper(prepared: &Prepared, func: &CompiledFunction) -> bool {
    func.instructions.iter().any(|instr| match instr {
        Instr::Closure { code, .. } => prepared.functions.get(*code).is_some_and(|inner| {
            inner
                .instructions
                .iter()
                .any(|i| matches!(i, Instr::RefSet { .. }))
        }),
        _ => false,
    })
}

pub(super) fn optimize_short_applies(prepared: &mut Prepared) {
    forward_tail_calls(prepared);

    for _round in 0..3 {
        let recursive = compute_recursive_codes(prepared);
        let templates: Vec<Option<ShortPureTemplate>> = prepared
            .functions
            .iter()
            .enumerate()
            .map(|(idx, f)| {
                if recursive.contains(&idx) || is_ref_set_partial_wrapper(prepared, f) {
                    None
                } else {
                    analyze_short_pure(f)
                }
            })
            .collect();

        let mut any_changed = false;
        for func_idx in 0..prepared.functions.len() {
            if prepared.functions[func_idx].instructions.len() > MAX_CALLER_INSTRS {
                continue;
            }
            if splice_in_function(prepared, func_idx, &templates) {
                any_changed = true;
            }
        }
        if !any_changed {
            break;
        }
        forward_tail_calls(prepared);
    }
    elide_local_inlined_closures(prepared);
}

#[allow(clippy::too_many_lines)]
fn splice_in_function(
    prepared: &mut Prepared,
    func_idx: usize,
    templates: &[Option<ShortPureTemplate>],
) -> bool {
    let old_instrs = prepared.functions[func_idx].instructions.clone();
    let old_spans = prepared.functions[func_idx].spans.clone();
    let old_len = old_instrs.len();
    let orig_slots = prepared.functions[func_idx].slots;
    let mut max_slots = orig_slots;

    let branch_targets: BTreeSet<usize> = collect_branch_targets(&old_instrs);
    let jump_targets: BTreeSet<usize> = collect_jump_targets(&old_instrs);
    let fallback_pcs = compute_fallback_pcs(&old_instrs);

    let mut pc_map = vec![0usize; old_len + 1];
    let mut out_instrs: Vec<Instr> = Vec::with_capacity(old_len);
    let mut out_spans: Vec<Option<MemorySpan>> = Vec::with_capacity(old_len);
    let mut needs_old_remap: Vec<bool> = Vec::with_capacity(old_len);
    let mut after_jumps: Vec<(usize, usize)> = Vec::new();
    let mut spliced_any = false;

    let mut env = SlotEnv::default();
    let mut pc = 0usize;
    while pc < old_len {
        if pc > 0 && branch_targets.contains(&pc) {
            env.clear();
        }

        // Preserve `LoadPool` fast+fallback regions intact and record pool knowledge at `hit_pc`.
        if let Instr::LoadPool {
            dst,
            pool_id,
            hit_pc,
        } = &old_instrs[pc]
            && *hit_pc > pc
            && *hit_pc <= old_len
        {
            for p in pc..*hit_pc {
                pc_map[p] = out_instrs.len();
                out_instrs.push(old_instrs[p].clone());
                out_spans.push(old_spans[p]);
                needs_old_remap.push(true);
            }
            env.set_pool(prepared, *dst, *pool_id);
            pc = *hit_pc;
            continue;
        }

        if !fallback_pcs[pc]
            && out_instrs.len() <= MAX_CALLER_INSTRS
            && let Some((span_len, emit, ret_clos)) = try_plan_splice(
                prepared,
                func_idx,
                &old_instrs,
                &old_spans,
                pc,
                orig_slots,
                &jump_targets,
                &env,
                templates,
            )
        {
            let base_new_pc = out_instrs.len();
            pc_map[pc..pc + span_len].fill(base_new_pc);
            let call_dst = instr_dst(&old_instrs[pc]);
            for (mut ins, sp, remap_old) in emit.items {
                if !remap_old {
                    shift_rel_targets(&mut ins, base_new_pc);
                }
                out_instrs.push(ins);
                out_spans.push(sp);
                needs_old_remap.push(remap_old);
            }
            if let Some(j_rel) = emit.jump_after_rel {
                after_jumps.push((base_new_pc + j_rel, pc + span_len));
            }
            max_slots = max_slots.max(emit.needed_slots);
            spliced_any = true;

            if let Some(d) = call_dst {
                env.kill(d);
                if let Some(rc) = ret_clos {
                    env.closure.insert(d, rc);
                }
            }
            pc += span_len;
            continue;
        }

        pc_map[pc] = out_instrs.len();
        step_slot_env(prepared, &old_instrs[pc], &mut env);
        out_instrs.push(old_instrs[pc].clone());
        out_spans.push(old_spans[pc]);
        needs_old_remap.push(true);
        pc += 1;
    }

    if !spliced_any {
        return false;
    }

    pc_map[old_len] = out_instrs.len();
    for (idx, instr) in out_instrs.iter_mut().enumerate() {
        if needs_old_remap[idx] {
            remap_instr_targets(instr, &pc_map);
        }
    }
    for (j_idx, old_after_pc) in after_jumps {
        let mapped = pc_map[old_after_pc];
        if let Instr::Jump { target } = &mut out_instrs[j_idx] {
            *target = mapped;
        }
    }

    let func = &mut prepared.functions[func_idx];
    func.instructions = out_instrs;
    func.spans = out_spans;
    func.slots = max_slots;
    true
}

#[allow(clippy::too_many_arguments)]
fn try_plan_splice(
    prepared: &Prepared,
    func_idx: usize,
    instrs: &[Instr],
    spans: &[Option<MemorySpan>],
    pc: usize,
    scratch_base: usize,
    jump_targets: &BTreeSet<usize>,
    env: &SlotEnv,
    templates: &[Option<ShortPureTemplate>],
) -> Option<(usize, SpliceEmit, Option<usize>)> {
    let site_span = spans[pc];
    match &instrs[pc] {
        Instr::Call { dst, code, args } if *code != func_idx => {
            let tpl = templates.get(*code)?.as_ref()?;
            if tpl.has_trailing_call && !args.iter().any(|a| env.tagged_closures.contains_key(a)) {
                return None;
            }
            let ret_clos = template_return_closure_code(prepared, tpl);
            let fb = vec![(instrs[pc].clone(), site_span)];
            let emit =
                build_spliced_chunk(tpl, args, *dst, scratch_base, false, None, fb, site_span)?;
            Some((1, emit, ret_clos))
        }
        Instr::TailCall { dst, code, args }
            if *code != func_idx
                && pc + 1 < instrs.len()
                && !jump_targets.contains(&(pc + 1))
                && matches!(instrs[pc + 1], Instr::Return { value } if value == *dst) =>
        {
            let tpl = templates.get(*code)?.as_ref()?;
            let fb = vec![
                (instrs[pc].clone(), site_span),
                (instrs[pc + 1].clone(), spans[pc + 1]),
            ];
            let emit =
                build_spliced_chunk(tpl, args, *dst, scratch_base, true, None, fb, site_span)?;
            Some((2, emit, None))
        }
        Instr::Apply {
            dst,
            function,
            argument,
        } => {
            let callee_code = *env.closure.get(function)?;
            if callee_code == func_idx {
                return None;
            }
            let tpl = templates.get(callee_code)?.as_ref()?;
            if tpl.params.len() != 2 {
                return None;
            }
            if tpl.has_trailing_call && !env.tagged_closures.contains_key(argument) {
                return None;
            }
            let ret_clos = template_return_closure_code(prepared, tpl);
            let fb = vec![(instrs[pc].clone(), site_span)];
            let emit = build_spliced_chunk(
                tpl,
                &[*function, *argument],
                *dst,
                scratch_base,
                false,
                Some((*function, callee_code)),
                fb,
                site_span,
            )?;
            Some((1, emit, ret_clos))
        }
        Instr::TailApply {
            dst,
            function,
            argument,
        } if pc + 1 < instrs.len()
            && !jump_targets.contains(&(pc + 1))
            && matches!(instrs[pc + 1], Instr::Return { value } if value == *dst) =>
        {
            let callee_code = *env.closure.get(function)?;
            if callee_code == func_idx {
                return None;
            }
            let tpl = templates.get(callee_code)?.as_ref()?;
            if tpl.params.len() != 2 {
                return None;
            }
            let fb = vec![
                (instrs[pc].clone(), site_span),
                (instrs[pc + 1].clone(), spans[pc + 1]),
            ];
            let emit = build_spliced_chunk(
                tpl,
                &[*function, *argument],
                *dst,
                scratch_base,
                true,
                Some((*function, callee_code)),
                fb,
                site_span,
            )?;
            Some((2, emit, None))
        }
        _ => None,
    }
}

fn step_slot_env(prepared: &Prepared, instr: &Instr, env: &mut SlotEnv) {
    if is_block_end(instr) {
        env.clear();
        return;
    }
    match instr {
        Instr::Dup { src, dst } | Instr::Move { src, dst } => {
            env.copy_slot(*src, *dst);
        }
        Instr::Global { dst, global } => {
            env.kill(*dst);
            if let Some(&init_code) = prepared.globals.get(*global)
                && let Some(init_fn) = prepared.functions.get(init_code)
                && init_fn.params.is_empty()
                && let [
                    Instr::Closure {
                        dst: c_dst,
                        code: fn_code,
                        captures,
                    },
                    Instr::Return { value: r_val },
                ] = init_fn.instructions.as_slice()
                && c_dst == r_val
                && captures.is_empty()
            {
                env.closure.insert(*dst, *fn_code);
            }
        }
        Instr::Closure { dst, code, .. } => {
            env.kill(*dst);
            env.closure.insert(*dst, *code);
        }
        Instr::ClosureSpec(op) => {
            env.kill(op.dst);
            env.closure.insert(op.dst, op.spec_code);
        }
        Instr::Construct {
            dst, fields, dicts, ..
        } if dicts.is_empty() => {
            let f_codes = fields.iter().map(|s| env.closure.get(s).copied()).collect();
            env.kill(*dst);
            env.tagged_closures.insert(*dst, f_codes);
        }
        Instr::Project { dst, object, field } | Instr::ProjectOwned { dst, object, field } => {
            let c_opt = env
                .tagged_closures
                .get(object)
                .and_then(|fs| fs.get(*field).copied().flatten());
            let pv_opt =
                env.pool
                    .get(object)
                    .and_then(|&pid| match &prepared.dict_pool.get(pid)?.kind {
                        PoolNodeKind::Tagged { fields, .. } => fields.get(*field).cloned(),
                        _ => None,
                    });
            if matches!(instr, Instr::ProjectOwned { .. }) {
                env.kill(*object);
            }
            env.kill(*dst);
            if let Some(pv) = pv_opt {
                env.apply_pool_val(prepared, *dst, &pv);
            } else if let Some(c) = c_opt {
                env.closure.insert(*dst, c);
            }
        }
        Instr::Method {
            dst,
            dictionary,
            field,
        } => {
            let pv_opt = env.pool.get(dictionary).and_then(|&pid| {
                match &prepared.dict_pool.get(pid)?.kind {
                    PoolNodeKind::Dictionary { entries } => entries
                        .iter()
                        .find(|&&(fid, is_g, _)| fid == *field && !is_g)
                        .map(|(_, _, pv)| pv.clone()),
                    _ => None,
                }
            });
            env.kill(*dst);
            if let Some(pv) = pv_opt {
                env.apply_pool_val(prepared, *dst, &pv);
            }
        }
        Instr::Drop { src } => env.kill(*src),
        other => {
            if let Some(d) = instr_dst(other) {
                env.kill(d);
            }
        }
    }
}
