//! Function, SCC trampoline, host `@export`, and native `main` wrapper emission.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use flick_backend_support::specialize::arena_infer::ArenaPlan;
use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecPat, SpecializedDef, SpecializedProgram, SymbolId,
};
use flick_ir::{OwnershipEvidence, Program};

use super::cgu::FnLinkage;
use super::cps::emit_cps_definition;
use super::cps_analyze::CpsPlan;
use super::expr::{FnLower, TailContext};
use super::expr_pat_bind::bind_def_params;
use super::ir_writer::{ModuleWriter, SourceIndex};
use super::numeric::LlvmVal;
use super::ownership::emit_retain_val;
use super::pattern::TypeRegistry;
use super::pgo::{CodegenProfile, fn_header_suffix, scc_switch_prof_suffix};
use super::runtime_calls::RuntimeEmitter;
use super::tail_trampoline::{FnSig, TailMode, TailPlan, TailScc};
use super::types::LlvmType;
use super::unboxed::UnboxedCatalog;
use super::wasm_err::WasmFailPlan;
use super::{EmitOptions, Result};

pub(super) fn unwrap_lambda_body(expr: &SpecExpr) -> &SpecExpr {
    match &expr.kind {
        SpecExprKind::Lambda { body, .. } => body,
        _ => expr,
    }
}

fn is_memoizable_top_level_const(
    def: &SpecializedDef,
    sig: &FnSig,
    body: &SpecExpr,
    catalog: &UnboxedCatalog,
    sym: &SymbolId,
    cps_plan: &CpsPlan,
    wasm_may_fail: bool,
) -> bool {
    if !sig.params.is_empty()
        || matches!(def.body.kind, SpecExprKind::Lambda { .. })
        || cps_plan.fn_may_suspend(sym)
        || wasm_may_fail
        || !catalog.is_managed(sig.ret)
    {
        return false;
    }
    !matches!(
        body.kind,
        SpecExprKind::Lit(_) | SpecExprKind::Local(_) | SpecExprKind::Construct { .. }
    )
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "single top-level definition emission wiring shared lowering state across 4 tail modes"
)]
pub(super) fn emit_definition(
    program: &Program,
    specialized: &SpecializedProgram,
    sigs: &BTreeMap<SymbolId, FnSig>,
    tail_plan: &TailPlan,
    registry: &TypeRegistry,
    cps_plan: &CpsPlan,
    arena_plan: &ArenaPlan,
    wasm_fail_plan: &WasmFailPlan,
    catalog: &mut UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    sources: &SourceIndex,
    sym: &SymbolId,
    def: &SpecializedDef,
    sig: &FnSig,
    mode: &TailMode,
    ownership_evidence: &[OwnershipEvidence],
    options: EmitOptions,
    linkage: FnLinkage,
    vm_profile: Option<&CodegenProfile>,
) -> Result<()> {
    let _sp = mw.register_subprogram(&sig.llvm_name, def.span, sources);
    let body = unwrap_lambda_body(&def.body);
    let item_name = Some(def.source.1.clone());
    let param_sig = format_param_sig(&sig.params);
    let lk = linkage.ir_keyword();
    let fn_attrs = fn_header_suffix(mw, vm_profile, &def.source, def.mode, def.inline);

    if let TailMode::TrampolineScc { scc_id, tag } = mode
        && tail_plan.sccs[*scc_id]
            .members
            .iter()
            .all(|m| !cps_plan.fn_may_suspend(m))
    {
        let scc = &tail_plan.sccs[*scc_id];
        let mut call_args = format!("i32 {tag}");
        for (m_idx, m_params) in scc.member_params.iter().enumerate() {
            for (p_idx, pty) in m_params.iter().enumerate() {
                if u32::try_from(m_idx).ok() == Some(*tag) {
                    let _ = write!(call_args, ", {} %p.{p_idx}", pty.ir_name());
                } else {
                    let _ = write!(call_args, ", {} zeroinitializer", pty.ir_name());
                }
            }
        }
        let wrapper = format!(
            "define {lk} {} @{}({param_sig}){fn_attrs} {{\nentry:\n  %r = call {} @__flick_scc_{scc_id}({call_args})\n  ret {} %r\n}}",
            sig.ret.ir_name(),
            sig.llvm_name,
            sig.ret.ir_name(),
            sig.ret.ir_name()
        );
        mw.push_function(&wrapper);
        return Ok(());
    }

    let param_slots: Vec<(String, LlvmType)> = if matches!(mode, TailMode::LoopSelf) {
        sig.params
            .iter()
            .enumerate()
            .map(|(i, (_, pty))| (format!("%tparam.{i}"), *pty))
            .collect()
    } else {
        Vec::new()
    };
    let tail_ctx = if cps_plan.fn_may_suspend(sym) {
        TailContext::None
    } else {
        match mode {
            TailMode::Normal | TailMode::TrampolineScc { .. } => TailContext::None,
            TailMode::MustTail { scc_id } => TailContext::MustTail { scc_id: *scc_id },
            TailMode::LoopSelf => TailContext::LoopSelf {
                self_sym: sym.clone(),
                header_lbl: "tail.loop".into(),
                param_slots: param_slots.clone(),
            },
        }
    };

    let mut lower = FnLower::new(
        program,
        specialized,
        sigs,
        tail_plan,
        registry,
        cps_plan,
        catalog,
        mw,
        rt,
        tail_ctx,
    );
    lower.configure_loop_opts(options, ownership_evidence, item_name);
    lower.fn_ret_ty = sig.ret;
    lower.loop_scope_prefix.clone_from(&sig.llvm_name);
    lower.abi_mode = if sym.as_str().ends_with("$boxed") {
        super::expr::FnAbiMode::Fallback
    } else {
        super::expr::FnAbiMode::Specialized
    };
    lower.wasm_fail_plan = Some(wasm_fail_plan);
    lower.set_profile_context(vm_profile, def.source.clone());
    if cps_plan.fn_may_suspend(sym) {
        return emit_cps_definition(&mut lower, def, sig, body, linkage);
    }

    let entry_vals: Vec<LlvmVal> = sig
        .params
        .iter()
        .enumerate()
        .map(|(idx, (_, pty))| LlvmVal::new(*pty, format!("%p.{idx}")))
        .collect();

    match mode {
        TailMode::Normal | TailMode::TrampolineScc { .. } => {
            let wasm_may_fail = lower.rt.profile.kind == super::target::TargetKind::Wasm32
                && wasm_fail_plan.fn_may_fail(sym);
            // A wasm32 module keeps no constants between calls, but a static
            // area is one reservation of its instance.
            let kept = lower.rt.profile.kind != super::target::TargetKind::Wasm32
                || def
                    .ty
                    .as_ref()
                    .is_some_and(|t| t.is_named("Static", "Area"));
            let memoize = kept
                && is_memoizable_top_level_const(
                    def,
                    sig,
                    body,
                    lower.catalog,
                    sym,
                    cps_plan,
                    wasm_may_fail,
                );
            lower.fw.start_block("entry");
            lower.init_fn_arena(arena_plan.for_fn(sym));
            bind_def_params(&mut lower, def, sig, &entry_vals)?;
            lower.lower_tail(body, sig.ret)?;
            if memoize {
                let init_fn = format!("__flick_cinit_fn_{}", sig.llvm_name);
                let init_flag = format!("@__flick_cinit_{}", sig.llvm_name);
                let init_val = format!("@__flick_cval_{}", sig.llvm_name);
                let ret_ir = sig.ret.ir_name();
                let _ = writeln!(lower.mw.globals, "{init_flag} = internal global i1 false");
                let _ = writeln!(
                    lower.mw.globals,
                    "{init_val} = internal global {ret_ir} zeroinitializer"
                );
                let helper_ir = format!(
                    "define internal {ret_ir} @{init_fn}() nounwind {{\n{}}}",
                    lower.fw
                );
                lower.mw.push_function(&helper_ir);

                let mut wfw = super::ir_writer::FuncWriter::new();
                wfw.start_block("entry");
                let ready = wfw.fresh_reg("c.rdy");
                wfw.emit(&format!("{ready} = load i1, ptr {init_flag}"));
                wfw.emit_term(&format!("br i1 {ready}, label %c.hit, label %c.miss"));
                wfw.start_block("c.hit");
                let cached = wfw.fresh_reg("c.val");
                wfw.emit(&format!("{cached} = load {ret_ir}, ptr {init_val}"));
                let cval = LlvmVal::new(sig.ret, cached);
                emit_retain_val(lower.catalog, lower.mw, lower.rt, &mut wfw, &cval);
                wfw.emit_ret(sig.ret, &cval.repr);
                wfw.start_block("c.miss");
                let fresh = wfw.fresh_reg("c.new");
                wfw.emit(&format!("{fresh} = call {ret_ir} @{init_fn}()"));
                wfw.emit(&format!("store {ret_ir} {fresh}, ptr {init_val}"));
                wfw.emit(&format!("store i1 true, ptr {init_flag}"));
                let fval = LlvmVal::new(sig.ret, fresh);
                emit_retain_val(lower.catalog, lower.mw, lower.rt, &mut wfw, &fval);
                wfw.emit_ret(sig.ret, &fval.repr);
                let wrap_ir = format!(
                    "define {lk} {ret_ir} @{}({param_sig}){fn_attrs} {{\n{}}}",
                    sig.llvm_name, wfw
                );
                lower.mw.push_function(&wrap_ir);
            } else {
                let fn_ir = format!(
                    "define {lk} {} @{}({param_sig}){fn_attrs} {{\n{}}}",
                    sig.ret.ir_name(),
                    sig.llvm_name,
                    lower.fw
                );
                mw.push_function(&fn_ir);
            }
        }
        TailMode::MustTail { scc_id } => {
            let is_singleton = tail_plan
                .sccs
                .get(*scc_id)
                .is_some_and(|s| s.members.len() == 1);
            if is_singleton
                && lower.try_emit_range_guarded_self_tail(
                    sym,
                    def,
                    sig,
                    body,
                    arena_plan.for_fn(sym),
                )?
            {
                let fn_ir = format!(
                    "define {lk} {} @{}({param_sig}){fn_attrs} {{\n{}}}",
                    sig.ret.ir_name(),
                    sig.llvm_name,
                    lower.fw
                );
                mw.push_function(&fn_ir);
                return Ok(());
            }
            let ro_params = if is_singleton {
                super::expr_borrow::find_readonly_tail_params(program, lower.catalog, sym, def, sig)
            } else {
                BTreeSet::new()
            };
            lower.fw.start_block("entry");
            lower.init_fn_arena(arena_plan.for_fn(sym));
            bind_def_params(&mut lower, def, sig, &entry_vals)?;
            if !ro_params.is_empty() {
                if let SpecExprKind::Lambda { params, .. } = &def.body.kind {
                    for &idx in &ro_params {
                        if let Some(p) = params.get(idx)
                            && let SpecPat::Bind(pname) = &p.pat
                        {
                            lower.owned.remove(pname);
                            lower.borrowed_locals.insert(pname.clone());
                        }
                    }
                }
                lower.readonly_tail_self = Some((sym.clone(), ro_params.clone()));
            }
            lower.lower_tail(body, sig.ret)?;
            let tail_fn = format!(
                "define internal tailcc {} @__flick_tail_{}({param_sig}) nounwind {{\n{}}}",
                sig.ret.ir_name(),
                sig.llvm_name,
                lower.fw
            );
            lower.mw.push_function(&tail_fn);

            if ro_params.is_empty() {
                let wrapper = format!(
                    "define {lk} {} @{}({param_sig}){fn_attrs} {{\nentry:\n  %r = tail call tailcc {} @__flick_tail_{}({param_sig})\n  ret {} %r\n}}",
                    sig.ret.ir_name(),
                    sig.llvm_name,
                    sig.ret.ir_name(),
                    sig.llvm_name,
                    sig.ret.ir_name()
                );
                lower.mw.push_function(&wrapper);
            } else {
                let mut wfw = super::ir_writer::FuncWriter::new();
                wfw.start_block("entry");
                let args_str = super::expr::format_call_args(&entry_vals);
                wfw.emit(&format!(
                    "%r = call tailcc {} @__flick_tail_{}({args_str})",
                    sig.ret.ir_name(),
                    sig.llvm_name
                ));
                for &idx in &ro_params {
                    if let Some(val) = entry_vals.get(idx) {
                        super::ownership::emit_release_val(
                            lower.catalog,
                            lower.mw,
                            lower.rt,
                            &mut wfw,
                            val,
                        );
                    }
                }
                wfw.emit_ret(sig.ret, "%r");
                let wrapper = format!(
                    "define {lk} {} @{}({param_sig}){fn_attrs} {{\n{}}}",
                    sig.ret.ir_name(),
                    sig.llvm_name,
                    wfw
                );
                lower.mw.push_function(&wrapper);
            }
        }
        TailMode::LoopSelf => {
            if lower.try_emit_range_guarded_self_tail(
                sym,
                def,
                sig,
                body,
                arena_plan.for_fn(sym),
            )? {
                let fn_ir = format!(
                    "define {lk} {} @{}({param_sig}){fn_attrs} {{\n{}}}",
                    sig.ret.ir_name(),
                    sig.llvm_name,
                    lower.fw
                );
                mw.push_function(&fn_ir);
                return Ok(());
            }
            lower.fw.start_block("entry");
            lower.init_fn_arena(arena_plan.for_fn(sym));
            for (idx, (slot, pty)) in param_slots.iter().enumerate() {
                lower.fw.emit(&format!("{slot} = alloca {}", pty.ir_name()));
                lower
                    .fw
                    .emit(&format!("store {} %p.{idx}, ptr {slot}", pty.ir_name()));
            }
            lower.fw.emit_term("br label %tail.loop");
            lower.fw.start_block("tail.loop");
            let mut loop_vals = Vec::with_capacity(sig.params.len());
            for (idx, ((_, pty), (slot, _))) in sig.params.iter().zip(&param_slots).enumerate() {
                let reg = format!("%pv.{idx}");
                lower
                    .fw
                    .emit(&format!("{reg} = load {}, ptr {slot}", pty.ir_name()));
                loop_vals.push(LlvmVal::new(*pty, reg));
            }
            bind_def_params(&mut lower, def, sig, &loop_vals)?;
            lower.lower_tail(body, sig.ret)?;
            let fn_ir = format!(
                "define {lk} {} @{}({param_sig}){fn_attrs} {{\n{}}}",
                sig.ret.ir_name(),
                sig.llvm_name,
                lower.fw
            );
            mw.push_function(&fn_ir);
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "emits shared mutual tail-call trampoline dispatcher across one heterogeneous SCC"
)]
pub(super) fn emit_scc_trampoline(
    program: &Program,
    specialized: &SpecializedProgram,
    sigs: &BTreeMap<SymbolId, FnSig>,
    tail_plan: &TailPlan,
    registry: &TypeRegistry,
    cps_plan: &CpsPlan,
    arena_plan: &ArenaPlan,
    wasm_fail_plan: &WasmFailPlan,
    catalog: &mut UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    scc: &TailScc,
    ownership_evidence: &[OwnershipEvidence],
    options: EmitOptions,
    vm_profile: Option<&CodegenProfile>,
) -> Result<()> {
    let switch_prof = scc_switch_prof_suffix(mw, vm_profile, scc, specialized);
    let mut member_slots: Vec<Vec<(String, LlvmType)>> =
        Vec::with_capacity(scc.member_params.len());
    for (m_idx, m_params) in scc.member_params.iter().enumerate() {
        member_slots.push(
            m_params
                .iter()
                .enumerate()
                .map(|(p_idx, &pty)| (format!("%sparam.m{m_idx}.p{p_idx}"), pty))
                .collect(),
        );
    }
    let ctx = TailContext::TrampolineScc {
        scc_id: scc.id,
        dispatch_lbl: "scc.dispatch".into(),
        tag_slot: "%scc.tag".into(),
        member_slots: member_slots.clone(),
    };
    let mut lower = FnLower::new(
        program,
        specialized,
        sigs,
        tail_plan,
        registry,
        cps_plan,
        catalog,
        mw,
        rt,
        ctx,
    );
    lower.configure_loop_opts(options, ownership_evidence, None);
    lower.fn_ret_ty = scc.ret;
    lower.wasm_fail_plan = Some(wasm_fail_plan);
    lower.fw.start_block("entry");
    lower.fw.emit("%scc.tag = alloca i32");
    lower.fw.emit("store i32 %entry.tag, ptr %scc.tag");
    let mut flat_idx = 0usize;
    for slots in &member_slots {
        for (slot, pty) in slots {
            lower.fw.emit(&format!("{slot} = alloca {}", pty.ir_name()));
            lower.fw.emit(&format!(
                "store {} %p.{flat_idx}, ptr {slot}",
                pty.ir_name()
            ));
            flat_idx += 1;
        }
    }
    lower.fw.emit_term("br label %scc.dispatch");

    lower.fw.start_block("scc.dispatch");
    lower.fw.emit("%cur.tag = load i32, ptr %scc.tag");
    let mut sw = String::from("switch i32 %cur.tag, label %scc.trap [");
    for idx in 0..scc.members.len() {
        let _ = write!(sw, " i32 {idx}, label %scc.fn.{idx}");
    }
    sw.push_str(" ]");
    sw.push_str(&switch_prof);
    lower.fw.emit_term(&sw);

    for (idx, sym) in scc.members.iter().enumerate() {
        lower.fw.start_block(&format!("scc.fn.{idx}"));
        lower.locals.clear();
        lower.owned.clear();
        lower.boxed_params.clear();
        lower.local_lambda_abis.clear();
        lower.abi_mode = if sym.as_str().ends_with("$boxed") {
            super::expr::FnAbiMode::Fallback
        } else {
            super::expr::FnAbiMode::Specialized
        };
        lower.init_fn_arena(arena_plan.for_fn(sym));
        lower.set_profile_context(vm_profile, specialized.definitions[sym].source.clone());
        let def = &specialized.definitions[sym];
        let sig = &sigs[sym];
        let mut scc_vals = Vec::with_capacity(sig.params.len());
        for (p_idx, ((_, pty), (slot, _))) in sig.params.iter().zip(&member_slots[idx]).enumerate()
        {
            let reg = lower.fw.fresh_reg(&format!("m{idx}p{p_idx}"));
            lower
                .fw
                .emit(&format!("{reg} = load {}, ptr {slot}", pty.ir_name()));
            scc_vals.push(LlvmVal::new(*pty, reg));
        }
        bind_def_params(&mut lower, def, sig, &scc_vals)?;
        let body = unwrap_lambda_body(&def.body);
        lower.lower_tail(body, scc.ret)?;
    }

    lower.fw.start_block("scc.trap");
    lower.fw.emit_term("unreachable");

    let mut hdr_params = String::from("i32 %entry.tag");
    let mut hdr_idx = 0usize;
    for m_params in &scc.member_params {
        for &pty in m_params {
            let _ = write!(hdr_params, ", {} %p.{hdr_idx}", pty.ir_name());
            hdr_idx += 1;
        }
    }
    let fn_ir = format!(
        "define internal {} @__flick_scc_{}({hdr_params}) {{\n{}}}",
        scc.ret.ir_name(),
        scc.id,
        lower.fw
    );
    mw.push_function(&fn_ir);
    Ok(())
}

pub(super) use super::emit_exports::{
    emit_host_exports, emit_main_wrapper, emit_test_main_cgu, emit_test_main_wrapper,
};

fn format_param_sig(params: &[(String, LlvmType)]) -> String {
    let mut s = String::new();
    for (idx, (_, pty)) in params.iter().enumerate() {
        if idx > 0 {
            s.push_str(", ");
        }
        let _ = write!(s, "{} %p.{idx}", pty.ir_name());
    }
    s
}
