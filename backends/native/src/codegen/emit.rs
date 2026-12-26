//! Function, SCC trampoline, host `@export`, and native `main` wrapper emission.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecializedDef, SpecializedProgram, SymbolId,
};
use flick_ir::Program;

use super::expr::{FnLower, TailContext};
use super::ir_writer::{ModuleWriter, SourceIndex};
use super::numeric::LlvmVal;
use super::pattern::TypeRegistry;
use super::runtime_calls::RuntimeEmitter;
use super::tail_trampoline::{FnSig, TailMode, TailPlan, TailScc};
use super::target::TargetProfile;
use super::types::LlvmType;
use super::{CodegenError, ExportedSymbol, Result};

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
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    sources: &SourceIndex,
    sym: &SymbolId,
    def: &SpecializedDef,
    sig: &FnSig,
    mode: &TailMode,
) -> Result<()> {
    let _sp = mw.register_subprogram(&sig.llvm_name, def.span, sources);
    let body = unwrap_lambda_body(&def.body);
    let param_sig = format_param_sig(&sig.params);

    match mode {
        TailMode::Normal => {
            let mut lower = FnLower::new(
                program,
                specialized,
                sigs,
                tail_plan,
                registry,
                mw,
                rt,
                TailContext::None,
            );
            lower.fw.start_block("entry");
            for (idx, (pname, pty)) in sig.params.iter().enumerate() {
                lower
                    .locals
                    .insert(pname.clone(), LlvmVal::new(*pty, format!("%p.{idx}")));
            }
            lower.lower_tail(body, sig.ret)?;
            let fn_ir = format!(
                "define {} @{}({param_sig}) {{\n{}}}",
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
                mw,
                rt,
                TailContext::MustTail { scc_id: *scc_id },
            );
            lower.fw.start_block("entry");
            for (idx, (pname, pty)) in sig.params.iter().enumerate() {
                lower
                    .locals
                    .insert(pname.clone(), LlvmVal::new(*pty, format!("%p.{idx}")));
            }
            lower.lower_tail(body, sig.ret)?;
            let tail_fn = format!(
                "define internal tailcc {} @__flick_tail_{}({param_sig}) {{\n{}}}",
                sig.ret.ir_name(),
                sig.llvm_name,
                lower.fw.buf
            );
            mw.push_function(&tail_fn);

            let fwd = format_forward_args(&sig.params);
            let wrapper = format!(
                "define {} @{}({param_sig}) {{\nentry:\n  %r = tail call tailcc {} @__flick_tail_{}({fwd})\n  ret {} %r\n}}",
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
            let mut lower =
                FnLower::new(program, specialized, sigs, tail_plan, registry, mw, rt, ctx);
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
                lower.locals.insert(pname.clone(), LlvmVal::new(*pty, reg));
            }
            lower.lower_tail(body, sig.ret)?;
            let fn_ir = format!(
                "define {} @{}({param_sig}) {{\n{}}}",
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
                "define {} @{}({param_sig}) {{\nentry:\n  %r = call {} @__flick_scc_{scc_id}(i32 {tag}{sep}{fwd})\n  ret {} %r\n}}",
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
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    scc: &TailScc,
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
    let mut lower = FnLower::new(program, specialized, sigs, tail_plan, registry, mw, rt, ctx);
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
        let sig = &sigs[sym];
        for (p_idx, ((pname, pty), (slot, _))) in sig.params.iter().zip(&param_slots).enumerate() {
            let reg = lower.fw.fresh_reg(&format!("m{idx}p{p_idx}"));
            lower
                .fw
                .emit(&format!("{reg} = load {}, ptr {slot}", pty.ir_name()));
            lower.locals.insert(pname.clone(), LlvmVal::new(*pty, reg));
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

pub(super) fn emit_host_exports(
    program: &Program,
    specialized: &SpecializedProgram,
    sigs: &BTreeMap<SymbolId, FnSig>,
    mw: &mut ModuleWriter,
) -> Vec<ExportedSymbol> {
    let mut exports = Vec::new();
    let mut seen_names = BTreeSet::new();
    for module in &program.modules {
        for host_exp in &module.exports.host {
            let key = (module.name.clone(), host_exp.name.clone());
            let Some(sym) = specialized.roots.get(&key) else {
                continue;
            };
            let Some(sig) = sigs.get(sym) else {
                continue;
            };
            if !seen_names.insert(host_exp.export_name.clone()) {
                continue;
            }
            push_export_wrapper(mw, &host_exp.export_name, sig);
            exports.push(ExportedSymbol {
                export_name: host_exp.export_name.clone(),
                flick_module: module.name.clone(),
                flick_name: host_exp.name.clone(),
                llvm_symbol: host_exp.export_name.clone(),
                params: sig.params.iter().map(|(_, t)| t.ir_name().into()).collect(),
                ret: sig.ret.ir_name().into(),
            });
        }
    }
    if exports.is_empty() {
        for ((module, name), sym) in &specialized.roots {
            if name == "main" {
                continue;
            }
            let Some(sig) = sigs.get(sym) else {
                continue;
            };
            if !seen_names.insert(name.clone()) {
                continue;
            }
            push_export_wrapper(mw, name, sig);
            exports.push(ExportedSymbol {
                export_name: name.clone(),
                flick_module: module.clone(),
                flick_name: name.clone(),
                llvm_symbol: name.clone(),
                params: sig.params.iter().map(|(_, t)| t.ir_name().into()).collect(),
                ret: sig.ret.ir_name().into(),
            });
        }
    }
    exports
}

fn push_export_wrapper(mw: &mut ModuleWriter, export_name: &str, sig: &FnSig) {
    let param_sig = format_param_sig(&sig.params);
    let fwd = format_forward_args(&sig.params);
    let ret_attr = if sig.ret == LlvmType::I1 {
        "zeroext "
    } else {
        ""
    };
    let wrapper = format!(
        "define dso_local {ret_attr}{} @{export_name}({param_sig}) {{\nentry:\n  %r = call {} @{}({fwd})\n  ret {} %r\n}}",
        sig.ret.ir_name(),
        sig.ret.ir_name(),
        sig.llvm_name,
        sig.ret.ir_name()
    );
    mw.push_function(&wrapper);
}

pub(super) fn emit_main_wrapper(
    roots: &[(String, String)],
    specialized: &SpecializedProgram,
    sigs: &BTreeMap<SymbolId, FnSig>,
    profile: TargetProfile,
    mw: &mut ModuleWriter,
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
