//! Lower reachable, specialized Flick definitions into verified LLVM IR for
//! native (`x86_64-unknown-linux-gnu`) and freestanding core `wasm32`.

mod arena_alloc;
mod arena_prune;
pub mod cgu;
mod cgu_deps;
pub mod closure;
mod collections;
pub mod cps;
pub mod cps_analyze;
pub mod cps_handle;
mod cps_handle_util;
mod cps_pack;
mod cps_split;
mod dense_simd;
mod dense_simd_access;
mod dense_simd_pred;
mod dense_simd_scan;
mod emit;
pub mod escape;
pub mod expr;
mod expr_block;
mod expr_ctrl;
mod expr_eval;
mod expr_foreign;
mod expr_foreign_call;
mod expr_loop_range;
mod expr_match;
mod expr_pat;
mod expr_pat_bind;
mod expr_record;
mod expr_util;
mod expr_wit;
mod hamt_promote;
mod handle_fast;
pub mod ir_writer;
mod kernel_bytes;
mod kernel_collections;
mod kernel_collections_trie_ring;
mod kernel_list_init;
mod kernel_owned_array;
mod kernel_par;
mod kernel_par_stream;
mod kernel_par_tramp;
mod kernel_prim;
mod kernel_scalar;
mod kernel_transients;
mod no_alloc;
pub mod numeric;
mod numeric_pow;
mod options;
pub mod ownership;
pub mod pattern;
pub mod pgo;
mod pipeline_fuse;
pub mod runtime_calls;
mod runtime_calls_ext;
mod storage;
mod storage_layout;
pub mod tail_trampoline;
pub mod target;
pub mod types;
pub mod unboxed;
mod unboxed_emit;
mod unboxed_util;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_arena;
#[cfg(test)]
mod tests_arena_fixtures;
#[cfg(test)]
mod tests_cgu;
#[cfg(test)]
mod tests_collections;
#[cfg(test)]
mod tests_cps;
#[cfg(test)]
mod tests_cps_abort;
#[cfg(test)]
mod tests_cps_fixtures;
#[cfg(test)]
mod tests_defunc;
#[cfg(test)]
mod tests_defunc_fixtures;
#[cfg(test)]
mod tests_fixtures;
#[cfg(test)]
mod tests_fusion;
#[cfg(test)]
mod tests_fusion_bench;
#[cfg(test)]
mod tests_fusion_fixtures;
#[cfg(test)]
mod tests_go_parity;
#[cfg(test)]
mod tests_go_parity_fixtures;
#[cfg(test)]
mod tests_managed;
#[cfg(test)]
mod tests_no_alloc;
#[cfg(test)]
mod tests_range;
#[cfg(test)]
mod tests_rc_fixtures;
#[cfg(test)]
mod tests_simd;
#[cfg(test)]
mod tests_simd_bench;
#[cfg(test)]
mod tests_simd_exec;
#[cfg(test)]
mod tests_simd_fixtures;
#[cfg(test)]
mod tests_simd_mut_fixtures;
#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests_simd_wasm;
#[cfg(test)]
mod tests_transients;
#[cfg(test)]
mod tests_transients_fixtures;
#[cfg(test)]
mod tests_transients_safety;
#[cfg(test)]
mod tests_unboxed;
#[cfg(test)]
mod tests_unboxed_fixtures;
#[cfg(test)]
mod tests_vm_profile;
#[cfg(test)]
mod tests_vm_profile_fixtures;
#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests_wasm_abi;

use std::collections::{BTreeMap, BTreeSet};
use std::{error, fmt, mem, result};

use flick_backend_support::opt::fuse_list::FusionReport;
use flick_backend_support::opt::transient::{TransientCaps, TransientStats};
use flick_backend_support::specialize::arena_infer::ArenaReport;
use flick_backend_support::specialize::defunc::{DefuncConfig, DefuncReport, defunctionalize};
use flick_backend_support::specialize::dense_loop::collect_ownership_evidence;
use flick_backend_support::specialize::templates::Templates;
use flick_backend_support::specialize::transient::materialize_specialized_transients;
use flick_backend_support::specialize::{
    DefMode, SpecExpr, SpecExprKind, SpecializeConfig, SpecializedProgram, SymbolId, ValueRep,
    specialize, specialize_with_profile, specialize_with_templates,
    specialize_with_templates_and_profile,
};
use flick_ir::memory::TypedMemoryProgram;
use flick_ir::{Lit, OwnershipEvidence, Program, Span};

use crate::runtime_assets::RuntimeUsage;

use self::cgu::{CguMode, CguUnit, emit_cgu_units};
use self::cps_analyze::CpsPlan;

use self::emit::unwrap_lambda_body;
use self::ir_writer::{SourceIndex, SourceMapEntry, WasmImportDecl, mangle_symbol};
use self::pattern::{TypeRegistry, collect_pat_binders, simple_param_name};
use self::tail_trampoline::{FnSig, TailPlan};
use self::target::TargetProfile;
use self::types::{LlvmType, llvm_type_of_ref_unboxed, llvm_type_of_rep_unboxed, split_fun_type};
use self::unboxed::UnboxedCatalog;

/// A target limitation or invalid input anchored to a Flick source span when known.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodegenError {
    pub code: &'static str,
    pub span: Option<Span>,
    pub message: String,
}

impl CodegenError {
    #[must_use]
    pub fn at(span: Span, message: impl Into<String>) -> Self {
        Self {
            code: "P012",
            span: Some(span),
            message: message.into(),
        }
    }

    #[must_use]
    pub fn program(message: impl Into<String>) -> Self {
        Self {
            code: "P012",
            span: None,
            message: message.into(),
        }
    }
}

impl fmt::Display for CodegenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl error::Error for CodegenError {}

pub type Result<T> = result::Result<T, CodegenError>;

/// Exported C / core-Wasm ABI symbol metadata produced alongside LLVM IR.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportedSymbol {
    pub export_name: String,
    pub flick_module: String,
    pub flick_name: String,
    pub llvm_symbol: String,
    pub params: Vec<String>,
    pub ret: String,
}

/// Complete lowered LLVM IR output for one or more compilation units.
#[derive(Debug, Clone)]
pub struct EmittedModule {
    pub profile: TargetProfile,
    /// Combined or single-unit textual LLVM IR (preserved for whole-program callers & diagnostics).
    pub llvm_ir: String,
    /// Lowered CGU units (`len() == 1` in whole-program mode, `>= 2` when partitioned by module/SCC).
    pub cgus: Vec<CguUnit>,
    pub cgu_mode: CguMode,
    pub exports: Vec<ExportedSymbol>,
    pub wasm_imports: Vec<WasmImportDecl>,
    pub has_main_entry: bool,
    pub source_map: Vec<SourceMapEntry>,
    pub runtime_usage: RuntimeUsage,
    pub defunc_report: DefuncReport,
    pub fusion_report: FusionReport,
    pub transient_stats: TransientStats,
    pub arena_report: ArenaReport,
    pub vm_profile_summary: Option<serde_json::Value>,
}

/// Validates that `program` + `roots` can be lowered for `profile` without emitting files.
pub fn check(
    program: &Program,
    roots: &[(String, String)],
    profile: TargetProfile,
    sources: &SourceIndex,
    emit_debug: bool,
) -> Result<()> {
    emit(program, roots, profile, sources, emit_debug).map(drop)
}

pub use options::{DenseSimdMode, EmitOptions};

/// Validates with explicit [`EmitOptions`] and optional [`TypedMemoryProgram`].
pub fn check_with_options(
    program: &Program,
    typed_memory: Option<&TypedMemoryProgram>,
    roots: &[(String, String)],
    profile: TargetProfile,
    sources: &SourceIndex,
    options: EmitOptions,
) -> Result<()> {
    emit_with_options(program, typed_memory, roots, profile, sources, options).map(drop)
}

/// Validates with an optional validated `#2526`/`#2529` [`TypedMemoryProgram`] projection.
pub fn check_with_memory(
    program: &Program,
    typed_memory: Option<&TypedMemoryProgram>,
    roots: &[(String, String)],
    profile: TargetProfile,
    sources: &SourceIndex,
    emit_debug: bool,
) -> Result<()> {
    check_with_options(
        program,
        typed_memory,
        roots,
        profile,
        sources,
        EmitOptions::new(emit_debug, true),
    )
}

/// Emits deterministic textual LLVM IR, export metadata, and source mappings.
pub fn emit(
    program: &Program,
    roots: &[(String, String)],
    profile: TargetProfile,
    sources: &SourceIndex,
    emit_debug: bool,
) -> Result<EmittedModule> {
    emit_with_options(
        program,
        None,
        roots,
        profile,
        sources,
        EmitOptions::new(emit_debug, true),
    )
}

/// Emits deterministic textual LLVM IR using optional `#2529` suspension metadata.
pub fn emit_with_memory(
    program: &Program,
    typed_memory: Option<&TypedMemoryProgram>,
    roots: &[(String, String)],
    profile: TargetProfile,
    sources: &SourceIndex,
    emit_debug: bool,
) -> Result<EmittedModule> {
    emit_with_options(
        program,
        typed_memory,
        roots,
        profile,
        sources,
        EmitOptions::new(emit_debug, true),
    )
}

/// Emits deterministic textual LLVM IR with explicit [`EmitOptions`].
pub fn emit_with_options(
    program: &Program,
    typed_memory: Option<&TypedMemoryProgram>,
    roots: &[(String, String)],
    profile: TargetProfile,
    sources: &SourceIndex,
    options: EmitOptions,
) -> Result<EmittedModule> {
    emit_with_templates(
        program,
        typed_memory,
        None,
        roots,
        profile,
        sources,
        options,
    )
}

/// Emits deterministic textual LLVM IR with `#2529` suspension metadata, `#1412`
/// specialization templates, `#2535` range proofs, and `#2556` CGU partitioning.
pub fn emit_with_templates(
    program: &Program,
    typed_memory: Option<&TypedMemoryProgram>,
    templates: Option<&Templates>,
    roots: &[(String, String)],
    profile: TargetProfile,
    sources: &SourceIndex,
    options: EmitOptions,
) -> Result<EmittedModule> {
    emit_with_templates_and_profile(
        program,
        typed_memory,
        templates,
        None,
        roots,
        profile,
        sources,
        options,
    )
}

/// Emits deterministic textual LLVM IR with optional `#2565` VM-profile guidance
/// driving specialization priority, `!prof` metadata, and `hot`/`cold` placement.
#[expect(
    clippy::too_many_arguments,
    reason = "full native codegen entry threading templates, memory IR, and opt-in VM profile"
)]
pub fn emit_with_templates_and_profile(
    program: &Program,
    typed_memory: Option<&TypedMemoryProgram>,
    templates: Option<&Templates>,
    vm_profile: Option<&pgo::CodegenProfile>,
    roots: &[(String, String)],
    profile: TargetProfile,
    sources: &SourceIndex,
    options: EmitOptions,
) -> Result<EmittedModule> {
    let (fused_cow, fusion_report) =
        pipeline_fuse::maybe_fuse_program(program, options.fuse_pipelines);
    let program_cow = storage_layout::for_layout(fused_cow.as_ref());
    let program = program_cow.as_ref();
    let active_vm_profile = vm_profile.filter(|p| p.has_usable_entries());
    let mut specialized = specialize_for_target(
        program,
        roots,
        profile,
        templates,
        active_vm_profile,
        options.max_specialize_instances,
    )?;
    let promoted_hamt = hamt_promote::promote_canonical_hashmaps(&mut specialized);
    let transient_stats = if options.transient_sessions {
        materialize_specialized_transients(
            &mut specialized,
            &program.lang,
            TransientCaps::ALL_NATIVE,
        )
    } else {
        TransientStats::default()
    };
    let defunc_report = if options.defunc_closures {
        let cfg = DefuncConfig::default()
            .with_lang(&program.lang)
            .with_strategy(options.defunc_strategy);
        defunctionalize(&mut specialized, &cfg)
    } else {
        DefuncReport::default()
    };
    let mut catalog = UnboxedCatalog::build(program, profile);
    if promoted_hamt {
        catalog.force_boxed("HashMap", "HashMap");
    }
    let registry = TypeRegistry::build(program, &mut catalog);
    let sigs = build_signatures(program, &specialized, &mut catalog)?;
    let cps_plan = CpsPlan::build(&specialized, typed_memory);
    let (arena_plan, arena_report) = arena_prune::build_arena_plan(
        options.auto_arenas,
        program,
        &specialized,
        &registry,
        &cps_plan,
        &mut catalog,
    );

    let bodies: BTreeMap<SymbolId, &SpecExpr> = specialized
        .definitions
        .iter()
        .filter(|(sym, _)| !cps_plan.fn_may_suspend(sym))
        .map(|(sym, def)| (sym.clone(), unwrap_lambda_body(&def.body)))
        .collect();
    let tail_plan = TailPlan::build(&sigs, &bodies, profile.tail_strategy);
    let module_ev: Vec<OwnershipEvidence> = program
        .modules
        .iter()
        .flat_map(|m| m.exports.ownership_evidence.iter().cloned())
        .collect();
    let ownership_evidence = collect_ownership_evidence(typed_memory, &module_ev);

    let (cgus, exports, has_main_entry) = emit_cgu_units(
        program,
        &specialized,
        &sigs,
        &tail_plan,
        &registry,
        &cps_plan,
        &arena_plan,
        &catalog,
        &ownership_evidence,
        roots,
        profile,
        sources,
        options,
        active_vm_profile,
    )?;
    no_alloc::confirm_no_alloc(program, &specialized, &sigs, &cgus)?;

    let (runtime_usage, source_map, wasm_imports, llvm_ir) = merge_cgu_outputs(&cgus);

    Ok(EmittedModule {
        profile,
        llvm_ir,
        cgus,
        cgu_mode: options.cgu_mode,
        exports,
        wasm_imports,
        has_main_entry,
        source_map,
        runtime_usage,
        defunc_report,
        fusion_report,
        transient_stats,
        arena_report,
        vm_profile_summary: vm_profile.map(pgo::CodegenProfile::summary_json),
    })
}

fn merge_cgu_outputs(
    cgus: &[CguUnit],
) -> (
    RuntimeUsage,
    Vec<SourceMapEntry>,
    Vec<WasmImportDecl>,
    String,
) {
    let mut runtime_usage = RuntimeUsage::default();
    let mut source_map = Vec::new();
    let mut wasm_imports = Vec::new();
    let mut seen_imports = BTreeSet::new();
    for unit in cgus {
        runtime_usage.merge(unit.runtime_usage);
        source_map.extend(unit.source_map.iter().cloned());
        for imp in &unit.wasm_imports {
            if seen_imports.insert((
                imp.module.clone(),
                imp.name.clone(),
                imp.llvm_symbol.clone(),
            )) {
                wasm_imports.push(imp.clone());
            }
        }
    }
    let llvm_ir = if cgus.len() == 1 {
        cgus[0].llvm_ir.clone()
    } else {
        cgus.iter()
            .map(|u| format!("; === {} ===\n{}", u.filename, u.llvm_ir))
            .collect::<Vec<_>>()
            .join("\n")
    };
    (runtime_usage, source_map, wasm_imports, llvm_ir)
}

fn specialize_for_target(
    program: &Program,
    roots: &[(String, String)],
    profile: TargetProfile,
    templates: Option<&Templates>,
    vm_profile: Option<&pgo::CodegenProfile>,
    max_instances: Option<usize>,
) -> Result<SpecializedProgram> {
    let primitives = profile.primitive_table();
    let mut config = SpecializeConfig::default();
    if let Some(limit) = max_instances {
        config.max_instances = limit;
    }
    let validated = vm_profile.map(pgo::CodegenProfile::validated);
    let mut specialized = match (templates, validated) {
        (Some(cache), Some(prof)) => specialize_with_templates_and_profile(
            program,
            roots,
            &primitives,
            &config,
            Some(cache),
            Some(prof),
        ),
        (Some(cache), None) => {
            specialize_with_templates(program, roots, &primitives, &config, cache)
        }
        (None, Some(prof)) => specialize_with_profile(program, roots, &primitives, &config, prof),
        (None, None) => specialize(program, roots, &primitives, &config),
    }
    .map_err(|err| CodegenError::program(err.to_string()))?;
    for def in specialized.definitions.values_mut() {
        kernel_par_tramp::eta_expand_bare_alias(def);
        join_lambdas(&mut def.body);
    }
    Ok(specialized)
}

fn join_lambdas(body: &mut SpecExpr) {
    let SpecExprKind::Lambda { params, body } = &mut body.kind else {
        return;
    };
    let mut names = Vec::new();
    for p in params.iter() {
        collect_pat_binders(&p.pat, &mut names);
    }
    let mut seen: BTreeSet<String> = names.into_iter().map(str::to_owned).collect();
    while let SpecExprKind::Lambda {
        params: inner,
        body: rest,
    } = &mut body.kind
    {
        let mut more = Vec::new();
        for p in inner.iter() {
            collect_pat_binders(&p.pat, &mut more);
        }
        if !more.into_iter().all(|n| seen.insert(n.to_owned())) {
            return;
        }
        params.append(inner);
        let unit = SpecExpr {
            kind: SpecExprKind::Lit(Lit::Unit),
            span: rest.span,
            ty: None,
            rep: ValueRep::Boxed,
        };
        let rest_expr = mem::replace(&mut **rest, unit);
        **body = rest_expr;
    }
}

fn build_signatures(
    program: &Program,
    specialized: &SpecializedProgram,
    catalog: &mut UnboxedCatalog,
) -> Result<BTreeMap<SymbolId, FnSig>> {
    let mut sigs = BTreeMap::new();
    for (sym, def) in &specialized.definitions {
        if !def.runtime_dicts.is_empty() {
            return Err(CodegenError::at(
                def.span,
                format!(
                    "runtime dictionary parameter on `{}` is not yet supported on native",
                    def.symbol
                ),
            ));
        }
        let llvm_name = mangle_symbol(sym.as_str());
        let is_fallback = matches!(def.mode, DefMode::Fallback(_));
        let (params, ret) = if let SpecExprKind::Lambda { params, body } = &def.body.kind {
            let (fun_param_tys, fun_ret_ty) = match def.ty.as_ref() {
                Some(t) => {
                    let (ps, r) = split_fun_type(t, params.len());
                    (ps, Some(r))
                }
                None => (Vec::new(), None),
            };
            let mut out_params = Vec::with_capacity(params.len());
            for (idx, p) in params.iter().enumerate() {
                let pname = simple_param_name(&p.pat, idx);
                let pty = if is_fallback {
                    LlvmType::Ptr
                } else {
                    llvm_type_of_rep_unboxed(program, catalog, &p.rep, fun_param_tys.get(idx))
                };
                out_params.push((pname, pty));
            }
            let ret_ty = if is_fallback {
                LlvmType::Ptr
            } else {
                match &body.rep {
                    ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(program, catalog, t),
                    ValueRep::Boxed => body
                        .ty
                        .as_ref()
                        .or(fun_ret_ty.as_ref())
                        .map_or(LlvmType::I32, |t| {
                            llvm_type_of_ref_unboxed(program, catalog, t)
                        }),
                }
            };
            (out_params, ret_ty)
        } else {
            let ret_ty = if is_fallback {
                LlvmType::Ptr
            } else {
                llvm_type_of_rep_unboxed(program, catalog, &def.rep, def.ty.as_ref())
            };
            (Vec::new(), ret_ty)
        };
        sigs.insert(
            sym.clone(),
            FnSig {
                llvm_name,
                params,
                ret,
            },
        );
    }
    Ok(sigs)
}
