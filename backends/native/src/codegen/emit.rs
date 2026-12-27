//! Function, SCC trampoline, host `@export`, and native `main` wrapper emission.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecializedDef, SpecializedProgram, SymbolId,
};
use flick_ir::{InlineHint, OwnershipEvidence, Program};

use super::cgu::FnLinkage;
use super::cps::emit_cps_definition;
use super::cps_analyze::CpsPlan;
use super::expr::{FnLower, TailContext};
use super::ir_writer::{FuncWriter, ModuleWriter, SourceIndex};
use super::numeric::LlvmVal;
use super::pattern::TypeRegistry;
use super::runtime_calls::RuntimeEmitter;
use super::tail_trampoline::{FnSig, TailMode, TailPlan, TailScc};
use super::target::{TargetKind, TargetProfile};
use super::types::LlvmType;
use super::unboxed::{UnboxedCatalog, emit_box_value, emit_unbox_value};
use super::{CodegenError, EmitOptions, ExportedSymbol, Result};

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
) -> Result<()> {
    let _sp = mw.register_subprogram(&sig.llvm_name, def.span, sources);
    let body = unwrap_lambda_body(&def.body);
    let item_name = Some(def.source.1.clone());
    if cps_plan.fn_may_suspend(sym) {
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
            TailContext::None,
        );
        lower.configure_loop_opts(options, ownership_evidence, item_name);
        return emit_cps_definition(&mut lower, sig, body, linkage);
    }
    let param_sig = format_param_sig(&sig.params);
    let lk = linkage.ir_keyword();
    let fn_attrs = inline_fn_attrs(def.inline);

    match mode {
        TailMode::Normal => {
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
                TailContext::None,
            );
            lower.configure_loop_opts(options, ownership_evidence, item_name);
            lower.fw.start_block("entry");
            for (idx, (pname, pty)) in sig.params.iter().enumerate() {
                lower.bind_param(pname.clone(), LlvmVal::new(*pty, format!("%p.{idx}")));
            }
            lower.lower_tail(body, sig.ret)?;
            let fn_ir = format!(
                "define {lk} {} @{}({param_sig}){fn_attrs} {{\n{}}}",
                sig.ret.ir_name(),
                sig.llvm_name,
                lower.fw.buf
            );
            mw.push_function(&fn_ir);
        }
        TailMode::MustTail { scc_id } => {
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
                TailContext::MustTail { scc_id: *scc_id },
            );
            lower.configure_loop_opts(options, ownership_evidence, item_name);
            lower.fw.start_block("entry");
            for (idx, (pname, pty)) in sig.params.iter().enumerate() {
                lower.bind_param(pname.clone(), LlvmVal::new(*pty, format!("%p.{idx}")));
            }
            lower.lower_tail(body, sig.ret)?;
            let tail_fn = format!(
                "define internal tailcc {} @__flick_tail_{}({param_sig}) nounwind {{\n{}}}",
                sig.ret.ir_name(),
                sig.llvm_name,
                lower.fw.buf
            );
            mw.push_function(&tail_fn);

            let fwd = format_forward_args(&sig.params);
            let wrapper = format!(
                "define {lk} {} @{}({param_sig}){fn_attrs} {{\nentry:\n  %r = tail call tailcc {} @__flick_tail_{}({fwd})\n  ret {} %r\n}}",
                sig.ret.ir_name(),
                sig.llvm_name,
                sig.ret.ir_name(),
                sig.llvm_name,
                sig.ret.ir_name()
            );
            mw.push_function(&wrapper);
        }
        TailMode::LoopSelf => {
            let mut param_slots = Vec::with_capacity(sig.params.len());
            for (idx, (_, pty)) in sig.params.iter().enumerate() {
                param_slots.push((format!("%tparam.{idx}"), *pty));
            }
            let ctx = TailContext::LoopSelf {
                self_sym: sym.clone(),
                header_lbl: "tail.loop".into(),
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
            lower.configure_loop_opts(options, ownership_evidence, item_name);
            lower.fw.start_block("entry");
            for (idx, (slot, pty)) in param_slots.iter().enumerate() {
                lower.fw.emit(&format!("{slot} = alloca {}", pty.ir_name()));
                lower
                    .fw
                    .emit(&format!("store {} %p.{idx}, ptr {slot}", pty.ir_name()));
            }
            lower.fw.emit_term("br label %tail.loop");
            lower.fw.start_block("tail.loop");
            for (idx, ((pname, pty), (slot, _))) in sig.params.iter().zip(&param_slots).enumerate()
            {
                let reg = format!("%pv.{idx}");
                lower
                    .fw
                    .emit(&format!("{reg} = load {}, ptr {slot}", pty.ir_name()));
                lower.bind_param(pname.clone(), LlvmVal::new(*pty, reg));
            }
            lower.lower_tail(body, sig.ret)?;
            let fn_ir = format!(
                "define {lk} {} @{}({param_sig}){fn_attrs} {{\n{}}}",
                sig.ret.ir_name(),
                sig.llvm_name,
                lower.fw.buf
            );
            mw.push_function(&fn_ir);
        }
        TailMode::TrampolineScc { scc_id, tag } => {
            let fwd = format_forward_args(&sig.params);
            let sep = if fwd.is_empty() { "" } else { ", " };
            let wrapper = format!(
                "define {lk} {} @{}({param_sig}){fn_attrs} {{\nentry:\n  %r = call {} @__flick_scc_{scc_id}(i32 {tag}{sep}{fwd})\n  ret {} %r\n}}",
                sig.ret.ir_name(),
                sig.llvm_name,
                sig.ret.ir_name(),
                sig.ret.ir_name()
            );
            mw.push_function(&wrapper);
        }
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
    catalog: &mut UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    scc: &TailScc,
    ownership_evidence: &[OwnershipEvidence],
    options: EmitOptions,
) -> Result<()> {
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
    lower.fw.emit_term(&sw);

    for (idx, sym) in scc.members.iter().enumerate() {
        lower.fw.start_block(&format!("scc.fn.{idx}"));
        lower.locals.clear();
        lower.owned.clear();
        let sig = &sigs[sym];
        for (p_idx, ((pname, pty), (slot, _))) in sig.params.iter().zip(&param_slots).enumerate() {
            let reg = lower.fw.fresh_reg(&format!("m{idx}p{p_idx}"));
            lower
                .fw
                .emit(&format!("{reg} = load {}, ptr {slot}", pty.ir_name()));
            lower.bind_param(pname.clone(), LlvmVal::new(*pty, reg));
        }
        let body = unwrap_lambda_body(&specialized.definitions[sym].body);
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

#[expect(
    clippy::too_many_arguments,
    reason = "emits explicit and wasm32-qualified host export wrappers for one CGU"
)]
pub(super) fn emit_host_exports(
    program: &Program,
    specialized: &SpecializedProgram,
    sigs: &BTreeMap<SymbolId, FnSig>,
    profile: TargetProfile,
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    only_syms: Option<&BTreeSet<SymbolId>>,
) -> Vec<ExportedSymbol> {
    let mut exports = Vec::new();
    let mut seen_names = BTreeSet::new();
    let mut has_explicit_host_exports = false;
    for module in &program.modules {
        for host_exp in &module.exports.host {
            let key = (module.name.clone(), host_exp.name.clone());
            let Some(sym) = specialized.roots.get(&key) else {
                continue;
            };
            let Some(sig) = sigs.get(sym) else {
                continue;
            };
            has_explicit_host_exports = true;
            if only_syms.is_some_and(|set| !set.contains(sym)) {
                continue;
            }
            if seen_names.insert(host_exp.export_name.clone()) {
                let (abi_params, abi_ret) =
                    push_export_wrapper(catalog, mw, rt, &host_exp.export_name, sig);
                exports.push(ExportedSymbol {
                    export_name: host_exp.export_name.clone(),
                    flick_module: module.name.clone(),
                    flick_name: host_exp.name.clone(),
                    llvm_symbol: host_exp.export_name.clone(),
                    params: abi_params,
                    ret: abi_ret,
                });
            }
            if profile.kind == TargetKind::Wasm32 {
                let qualified = format!("{}.{}", module.name, host_exp.name);
                if seen_names.insert(qualified.clone()) {
                    let (abi_params, abi_ret) =
                        push_export_wrapper(catalog, mw, rt, &qualified, sig);
                    exports.push(ExportedSymbol {
                        export_name: qualified.clone(),
                        flick_module: module.name.clone(),
                        flick_name: host_exp.name.clone(),
                        llvm_symbol: qualified,
                        params: abi_params,
                        ret: abi_ret,
                    });
                }
            }
        }
    }
    if !has_explicit_host_exports {
        for ((module, name), sym) in &specialized.roots {
            if name == "main" && profile.supports_posix_host {
                continue;
            }
            let Some(sig) = sigs.get(sym) else {
                continue;
            };
            if only_syms.is_some_and(|set| !set.contains(sym)) {
                continue;
            }
            let export_name = if name == "main" {
                format!("{module}.{name}")
            } else {
                name.clone()
            };
            if !seen_names.insert(export_name.clone()) {
                continue;
            }
            let (abi_params, abi_ret) = push_export_wrapper(catalog, mw, rt, &export_name, sig);
            exports.push(ExportedSymbol {
                export_name: export_name.clone(),
                flick_module: module.clone(),
                flick_name: name.clone(),
                llvm_symbol: export_name,
                params: abi_params,
                ret: abi_ret,
            });
        }
    } else if profile.kind == TargetKind::Wasm32 {
        for ((module, name), sym) in &specialized.roots {
            if name != "main" {
                continue;
            }
            if only_syms.is_some_and(|set| !set.contains(sym)) {
                continue;
            }
            let Some(sig) = sigs.get(sym) else {
                continue;
            };
            let qualified = format!("{module}.{name}");
            if seen_names.insert(qualified.clone()) {
                let (abi_params, abi_ret) = push_export_wrapper(catalog, mw, rt, &qualified, sig);
                exports.push(ExportedSymbol {
                    export_name: qualified.clone(),
                    flick_module: module.clone(),
                    flick_name: name.clone(),
                    llvm_symbol: qualified,
                    params: abi_params,
                    ret: abi_ret,
                });
            }
        }
    }
    exports
}

fn format_llvm_global_name(name: &str) -> String {
    if name
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'$')
        && !name.is_empty()
        && !name.as_bytes()[0].is_ascii_digit()
    {
        format!("@{name}")
    } else {
        format!("@\"{}\"", name.replace('\\', "\\5C").replace('"', "\\22"))
    }
}

/// Emits a public C / core-Wasm ABI export wrapper, adapting internal unboxed
/// `%flick_agg_*` aggregates to/from heap `ptr` only where the ABI boundary requires it.
fn push_export_wrapper(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    export_name: &str,
    sig: &FnSig,
) -> (Vec<String>, String) {
    let abi_param_tys: Vec<LlvmType> = sig
        .params
        .iter()
        .map(|(_, t)| if t.is_agg() { LlvmType::Ptr } else { *t })
        .collect();
    let abi_ret_ty = if sig.ret.is_agg() {
        LlvmType::Ptr
    } else {
        sig.ret
    };

    let mut fw = FuncWriter::new();
    fw.start_block("entry");
    let mut call_args = Vec::with_capacity(sig.params.len());
    for (idx, ((_, internal_ty), &abi_ty)) in sig.params.iter().zip(&abi_param_tys).enumerate() {
        let raw = LlvmVal::new(abi_ty, format!("%p.{idx}"));
        if *internal_ty == abi_ty {
            call_args.push(raw);
        } else {
            let unboxed = emit_unbox_value(catalog, mw, rt, &mut fw, &raw, *internal_ty, false);
            call_args.push(unboxed);
        }
    }
    let mut fwd = String::new();
    for (idx, a) in call_args.iter().enumerate() {
        if idx > 0 {
            fwd.push_str(", ");
        }
        let _ = write!(fwd, "{} {}", a.ty.ir_name(), a.repr);
    }
    let res = fw.fresh_reg("r");
    fw.emit(&format!(
        "{res} = call {} @{}({fwd})",
        sig.ret.ir_name(),
        sig.llvm_name
    ));
    let ret_val = LlvmVal::new(sig.ret, res);
    let final_ret = if sig.ret == abi_ret_ty {
        ret_val
    } else {
        emit_box_value(catalog, mw, rt, &mut fw, &ret_val)
    };
    fw.emit_ret(abi_ret_ty, &final_ret.repr);

    let mut param_sig = String::new();
    for (idx, &pty) in abi_param_tys.iter().enumerate() {
        if idx > 0 {
            param_sig.push_str(", ");
        }
        let _ = write!(param_sig, "{} %p.{idx}", pty.ir_name());
    }
    let ret_attr = if abi_ret_ty == LlvmType::I1 {
        "zeroext "
    } else {
        ""
    };
    let global_sym = format_llvm_global_name(export_name);
    let wrapper = format!(
        "define dso_local {ret_attr}{} {global_sym}({param_sig}) {{\n{}}}",
        abi_ret_ty.ir_name(),
        fw.buf
    );
    mw.push_function(&wrapper);
    (
        abi_param_tys
            .iter()
            .map(|t| t.ir_name().into_owned())
            .collect(),
        abi_ret_ty.ir_name().into_owned(),
    )
}

pub(super) fn emit_main_wrapper(
    roots: &[(String, String)],
    specialized: &SpecializedProgram,
    sigs: &BTreeMap<SymbolId, FnSig>,
    profile: TargetProfile,
    mw: &mut ModuleWriter,
    only_syms: Option<&BTreeSet<SymbolId>>,
) -> Result<bool> {
    if !profile.supports_posix_host {
        return Ok(false);
    }
    let Some(main_key) = roots.iter().find(|(_, name)| name == "main") else {
        return Ok(false);
    };
    let Some(sym) = specialized.roots.get(main_key) else {
        return Ok(false);
    };
    if only_syms.is_some_and(|set| !set.contains(sym)) {
        return Ok(false);
    }
    let Some(sig) = sigs.get(sym) else {
        return Ok(false);
    };
    let call_args = match sig.params.as_slice() {
        [] => String::new(),
        [(_, LlvmType::I32)] => "i32 0".into(),
        _ => {
            return Err(CodegenError::program(
                "native `main` entry must take zero arguments or `Unit`",
            ));
        }
    };
    let body = format!(
        "define dso_local i32 @main() {{\nentry:\n  %_ = call {} @{}({call_args})\n  ret i32 0\n}}",
        sig.ret.ir_name(),
        sig.llvm_name
    );
    mw.push_function(&body);
    Ok(true)
}

fn inline_fn_attrs(hint: Option<InlineHint>) -> &'static str {
    match hint {
        Some(InlineHint::Always) => " alwaysinline nounwind",
        Some(InlineHint::Prefer) => " inlinehint nounwind",
        Some(InlineHint::Never) => " noinline nounwind",
        None => " nounwind",
    }
}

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

fn format_forward_args(params: &[(String, LlvmType)]) -> String {
    let mut s = String::new();
    for (idx, (_, pty)) in params.iter().enumerate() {
        if idx > 0 {
            s.push_str(", ");
        }
        let _ = write!(s, "{} %p.{idx}", pty.ir_name());
    }
    s
}
