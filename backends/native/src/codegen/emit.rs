//! Function, SCC trampoline, host `@export`, and native `main` wrapper emission.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use flick_backend_support::specialize::arena_infer::ArenaPlan;
use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecializedDef, SpecializedProgram, SymbolId,
};
use flick_ir::{OwnershipEvidence, Program};

use super::cgu::FnLinkage;
use super::cps::emit_cps_definition;
use super::cps_analyze::CpsPlan;
use super::expr::{FnLower, TailContext};
use super::expr_pat_bind::bind_def_params;
use super::ir_writer::{ModuleWriter, SourceIndex};
use super::numeric::LlvmVal;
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
        && !cps_plan.fn_may_suspend(sym)
    {
        let sep = if param_sig.is_empty() { "" } else { ", " };
        let wrapper = format!(
            "define {lk} {} @{}({param_sig}){fn_attrs} {{\nentry:\n  %r = call {} @__flick_scc_{scc_id}(i32 {tag}{sep}{param_sig})\n  ret {} %r\n}}",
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
        TailMode::Normal => {
            lower.fw.start_block("entry");
            lower.init_fn_arena(arena_plan.for_fn(sym));
            bind_def_params(&mut lower, def, sig, &entry_vals)?;
            lower.lower_tail(body, sig.ret)?;
            let fn_ir = format!(
                "define {lk} {} @{}({param_sig}){fn_attrs} {{\n{}}}",
                sig.ret.ir_name(),
                sig.llvm_name,
                lower.fw.buf
            );
            mw.push_function(&fn_ir);
        }
        TailMode::MustTail { .. } => {
            lower.fw.start_block("entry");
            lower.init_fn_arena(arena_plan.for_fn(sym));
            bind_def_params(&mut lower, def, sig, &entry_vals)?;
            lower.lower_tail(body, sig.ret)?;
            let tail_fn = format!(
                "define internal tailcc {} @__flick_tail_{}({param_sig}) nounwind {{\n{}}}",
                sig.ret.ir_name(),
                sig.llvm_name,
                lower.fw.buf
            );
            mw.push_function(&tail_fn);

            let wrapper = format!(
                "define {lk} {} @{}({param_sig}){fn_attrs} {{\nentry:\n  %r = tail call tailcc {} @__flick_tail_{}({param_sig})\n  ret {} %r\n}}",
                sig.ret.ir_name(),
                sig.llvm_name,
                sig.ret.ir_name(),
                sig.llvm_name,
                sig.ret.ir_name()
            );
            mw.push_function(&wrapper);
        }
        TailMode::LoopSelf => {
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
                lower.fw.buf
            );
            mw.push_function(&fn_ir);
        }
        TailMode::TrampolineScc { .. } => unreachable!(),
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits shared wasm32 mutual tail-call dispatcher across one SCC"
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
    let mut param_slots = Vec::with_capacity(scc.param_types.len());
    for (idx, &pty) in scc.param_types.iter().enumerate() {
        param_slots.push((format!("%sparam.{idx}"), pty));
    }
    let ctx = TailContext::TrampolineScc {
        scc_id: scc.id,
        dispatch_lbl: "scc.dispatch".into(),
        tag_slot: "%scc.tag".into(),
        param_slots: param_slots.clone(),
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
    for (idx, (slot, pty)) in param_slots.iter().enumerate() {
        lower.fw.emit(&format!("{slot} = alloca {}", pty.ir_name()));
        lower
            .fw
            .emit(&format!("store {} %p.{idx}, ptr {slot}", pty.ir_name()));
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
        lower.init_fn_arena(arena_plan.for_fn(sym));
        lower.set_profile_context(vm_profile, specialized.definitions[sym].source.clone());
        let def = &specialized.definitions[sym];
        let sig = &sigs[sym];
        let mut scc_vals = Vec::with_capacity(sig.params.len());
        for (p_idx, ((_, pty), (slot, _))) in sig.params.iter().zip(&param_slots).enumerate() {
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
    for (idx, &pty) in scc.param_types.iter().enumerate() {
        let _ = write!(hdr_params, ", {} %p.{idx}", pty.ir_name());
    }
    let fn_ir = format!(
        "define internal {} @__flick_scc_{}({hdr_params}) {{\n{}}}",
        scc.ret.ir_name(),
        scc.id,
        lower.fw.buf
    );
    mw.push_function(&fn_ir);
    Ok(())
}

pub(super) use super::emit_exports::{emit_host_exports, emit_main_wrapper};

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
