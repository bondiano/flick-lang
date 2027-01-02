//! Host export wrappers and POSIX `@main` entry point emission.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecializedProgram, SymbolId};
use flick_ir::Program;

use super::cgu::CguUnit;
use super::cps_analyze::CpsPlan;
use super::ir_writer::{FuncWriter, ModuleWriter, SourceIndex};
use super::numeric::LlvmVal;
use super::runtime_calls::RuntimeEmitter;
use super::tail_trampoline::FnSig;
use super::target::{TargetKind, TargetProfile};
use super::types::LlvmType;
use super::unboxed::{UnboxedCatalog, emit_box_value, emit_unbox_value};
use super::wasm_err::WasmFailPlan;
use super::{CodegenError, ExportedSymbol, Result};

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "emits explicit and wasm32-qualified host export wrappers for one CGU"
)]
pub(super) fn emit_host_exports(
    program: &Program,
    specialized: &SpecializedProgram,
    sigs: &BTreeMap<SymbolId, FnSig>,
    wasm_fail_plan: &WasmFailPlan,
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
                let trap_on_err =
                    profile.kind == TargetKind::Wasm32 && wasm_fail_plan.fn_may_fail(sym);
                let (abi_params, abi_ret) =
                    push_export_wrapper(catalog, mw, rt, &host_exp.export_name, sig, trap_on_err);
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
                    let trap_on_err = wasm_fail_plan.fn_may_fail(sym);
                    let (abi_params, abi_ret) =
                        push_export_wrapper(catalog, mw, rt, &qualified, sig, trap_on_err);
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
            let trap_on_err = profile.kind == TargetKind::Wasm32 && wasm_fail_plan.fn_may_fail(sym);
            let (abi_params, abi_ret) =
                push_export_wrapper(catalog, mw, rt, &export_name, sig, trap_on_err);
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
                let trap_on_err = wasm_fail_plan.fn_may_fail(sym);
                let (abi_params, abi_ret) =
                    push_export_wrapper(catalog, mw, rt, &qualified, sig, trap_on_err);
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
    trap_on_wasm_err: bool,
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
    if trap_on_wasm_err {
        rt.require_wasm_err(mw);
        rt.require_trap(mw);
        let pend = fw.fresh_reg("exp.errp");
        let is_err = fw.fresh_reg("exp.iserr");
        fw.emit(&format!("{pend} = call i32 @flick_wasm_err_pending()"));
        fw.emit(&format!("{is_err} = icmp ne i32 {pend}, 0"));
        let lbl_trap = fw.fresh_label("exp.trap");
        let lbl_ok = fw.fresh_label("exp.ok");
        fw.emit_term(&format!(
            "br i1 {is_err}, label %{lbl_trap}, label %{lbl_ok}"
        ));
        fw.start_block(&lbl_trap);
        fw.emit("call void @llvm.trap()");
        fw.emit_term("unreachable");
        fw.start_block(&lbl_ok);
    }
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
        fw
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
    rt: &mut RuntimeEmitter,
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
    let has_posix = rt.usage.has_posix();
    let has_err = rt.usage.has_par_stream();
    if has_posix {
        mw.declare_extern(
            "flick_posix_set_argc_argv",
            "declare void @flick_posix_set_argc_argv(i32, ptr) nounwind",
        );
        mw.declare_extern(
            "flick_posix_flush_stdout",
            "declare void @flick_posix_flush_stdout() nounwind",
        );
        mw.declare_extern(
            "flick_posix_bg_defect",
            "declare i32 @flick_posix_bg_defect() nounwind",
        );
    }
    let body = if has_err {
        rt.require_par_stream(mw);
        mw.declare_extern(
            "flick_err_report_uncaught",
            "declare i32 @flick_err_report_uncaught(i64, i32) nounwind",
        );
        let tramp = format!(
            "define internal void @__flick_main_tramp(ptr %unused) {{\nentry:\n  %_ = call {} @{}({call_args})\n  ret void\n}}",
            sig.ret.ir_name(),
            sig.llvm_name
        );
        mw.push_function(&tramp);
        let init_argv = if has_posix {
            "  call void @flick_posix_set_argc_argv(i32 %argc, ptr %argv)\n"
        } else {
            ""
        };
        let flush_out = if has_posix {
            "  call void @flick_posix_flush_stdout()\n"
        } else {
            ""
        };
        let ok_ret = if has_posix {
            "  %bgd = call i32 @flick_posix_bg_defect()\n  ret i32 %bgd\n"
        } else {
            "  ret i32 0\n"
        };
        let params = if has_posix {
            "i32 %argc, ptr %argv"
        } else {
            ""
        };
        format!(
            "define dso_local i32 @main({params}) {{\nentry:\n{init_argv}  %ebits = alloca i64\n  %eptr = alloca i32\n  %failed = call i32 @flick_err_try_call(ptr @__flick_main_tramp, ptr null, ptr %ebits, ptr %eptr)\n{flush_out}  %is_err = icmp ne i32 %failed, 0\n  br i1 %is_err, label %err, label %ok\nok:\n{ok_ret}err:\n  %eb = load i64, ptr %ebits\n  %ep = load i32, ptr %eptr\n  %rc = call i32 @flick_err_report_uncaught(i64 %eb, i32 %ep)\n  ret i32 %rc\n}}"
        )
    } else if has_posix {
        format!(
            "define dso_local i32 @main(i32 %argc, ptr %argv) {{\nentry:\n  call void @flick_posix_set_argc_argv(i32 %argc, ptr %argv)\n  %_ = call {} @{}({call_args})\n  call void @flick_posix_flush_stdout()\n  %bgd = call i32 @flick_posix_bg_defect()\n  ret i32 %bgd\n}}",
            sig.ret.ir_name(),
            sig.llvm_name
        )
    } else {
        format!(
            "define dso_local i32 @main() {{\nentry:\n  %_ = call {} @{}({call_args})\n  ret i32 0\n}}",
            sig.ret.ir_name(),
            sig.llvm_name
        )
    };
    mw.push_function(&body);
    Ok(true)
}

/// Emits `@main` for `flick test --target native`, collecting every test suite's
/// `tests : List Test` and delegating execution/reporting to `flick_test_run_suites`.
pub(super) fn emit_test_main_wrapper(
    roots: &[(String, String)],
    specialized: &SpecializedProgram,
    sigs: &BTreeMap<SymbolId, FnSig>,
    profile: TargetProfile,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
) -> Result<bool> {
    if !profile.supports_posix_host {
        return Ok(false);
    }
    rt.require_test(mw);
    mw.declare_extern(
        "flick_test_run_suites",
        "declare i32 @flick_test_run_suites(i32, ptr, ptr, i32) nounwind",
    );
    mw.declare_extern(
        "flick_posix_flush_stdout",
        "declare void @flick_posix_flush_stdout() nounwind",
    );

    let mut entries = Vec::new();
    for key in roots {
        if let Some(sym) = specialized.roots.get(key)
            && let Some(sig) = sigs.get(sym)
        {
            entries.push((key.0.as_str(), sig));
        }
    }

    let mut fw = FuncWriter::new();
    fw.start_block("entry");
    let count = entries.len();
    let suites_arg = if count == 0 {
        "ptr null".to_owned()
    } else {
        let arr_ty = format!("[{count} x {{ ptr, ptr }}]");
        fw.emit(&format!("%suites = alloca {arr_ty}"));
        for (idx, (mod_name, sig)) in entries.iter().enumerate() {
            let mut bytes = mod_name.as_bytes().to_vec();
            bytes.push(0);
            let name_ptr = mw.intern_utf8(&bytes).0;
            let call_args = match sig.params.as_slice() {
                [] => String::new(),
                [(_, LlvmType::I32)] => "i32 0".to_owned(),
                _ => {
                    return Err(CodegenError::program(format!(
                        "test root `{mod_name}` must take zero arguments or `Unit`"
                    )));
                }
            };
            let list_reg = fw.fresh_reg("tlist");
            fw.emit(&format!(
                "{list_reg} = call {} @{}({call_args})",
                sig.ret.ir_name(),
                sig.llvm_name
            ));
            let p0 = fw.fresh_reg("sp0");
            let p1 = fw.fresh_reg("sp1");
            fw.emit(&format!(
                "{p0} = getelementptr inbounds {arr_ty}, ptr %suites, i32 0, i32 {idx}, i32 0"
            ));
            fw.emit(&format!("store ptr {name_ptr}, ptr {p0}"));
            fw.emit(&format!(
                "{p1} = getelementptr inbounds {arr_ty}, ptr %suites, i32 0, i32 {idx}, i32 1"
            ));
            fw.emit(&format!("store ptr {list_reg}, ptr {p1}"));
        }
        "ptr %suites".to_owned()
    };
    let rc = fw.fresh_reg("trc");
    fw.emit(&format!(
        "{rc} = call i32 @flick_test_run_suites(i32 %argc, ptr %argv, {suites_arg}, i32 {count})"
    ));
    fw.emit("call void @flick_posix_flush_stdout()");
    fw.emit_term(&format!("ret i32 {rc}"));
    mw.push_function(&format!(
        "define dso_local i32 @main(i32 %argc, ptr %argv) {{\n{fw}}}"
    ));
    Ok(true)
}

/// Emits a dedicated `cgu_zz_test_main` unit in multi-CGU mode that declares
/// every suite's `tests` function and defines the test runner `@main`.
#[expect(
    clippy::too_many_arguments,
    reason = "builds one standalone multi-CGU test-runner main unit"
)]
pub(super) fn emit_test_main_cgu(
    roots: &[(String, String)],
    specialized: &SpecializedProgram,
    sigs: &BTreeMap<SymbolId, FnSig>,
    cps_plan: &CpsPlan,
    sym_to_cgu: &HashMap<&SymbolId, &str>,
    profile: TargetProfile,
    sources: &SourceIndex,
    emit_debug: bool,
) -> Result<CguUnit> {
    let mut mw = ModuleWriter::new(profile, emit_debug);
    mw.sources = sources.clone();
    let mut rt = RuntimeEmitter::new(profile);
    rt.mt_rc = true;
    let mut dep_cgus = BTreeSet::new();
    for key in roots {
        if let Some(sym) = specialized.roots.get(key) {
            if let Some(sig) = sigs.get(sym) {
                super::cgu_deps::declare_external_symbol(
                    &mut mw,
                    sig,
                    cps_plan.fn_may_suspend(sym),
                );
            }
            if let Some(&owner) = sym_to_cgu.get(sym) {
                dep_cgus.insert(owner.to_owned());
            }
        }
    }
    let has_main = emit_test_main_wrapper(roots, specialized, sigs, profile, &mut mw, &mut rt)?;
    let emit_header = rt.usage.needs_header_type();
    let emit_cps = rt.usage.has_effects();
    let source_map = mw.source_map.clone();
    let wasm_imports = mw.wasm_imports.clone();
    let wit_bridge_imports = mw.wit_bridge_imports.clone();
    let llvm_ir = mw.finish(sources, emit_header, emit_cps, "");
    Ok(CguUnit {
        id: "cgu_zz_test_main".to_owned(),
        filename: "cgu_zz_test_main.ll".to_owned(),
        modules: vec!["<test-main>".to_owned()],
        symbol_count: 1,
        deps: dep_cgus.into_iter().collect(),
        llvm_ir,
        source_map,
        wasm_imports,
        wit_bridge_imports,
        runtime_usage: rt.usage,
        host_stack_records: Vec::new(),
        has_exports: false,
        has_main,
    })
}
