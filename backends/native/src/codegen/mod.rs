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
mod expr_record;
mod expr_wit;
pub mod ir_writer;
mod kernel_bytes;
mod kernel_collections;
mod kernel_collections_trie_ring;
mod kernel_owned_array;
mod kernel_scalar;
mod kernel_transients;
mod no_alloc;
pub mod numeric;
mod numeric_pow;
pub mod ownership;
pub mod pattern;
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
#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests_wasm_abi;

use std::collections::{BTreeMap, BTreeSet};
use std::{error, fmt, mem, result};

use flick_backend_support::opt::fuse_list::FusionReport;
use flick_backend_support::opt::transient::{TransientCaps, TransientStats};
use flick_backend_support::specialize::arena_infer::ArenaReport;
use flick_backend_support::specialize::defunc::{
    DefuncConfig, DefuncReport, DispatchStrategy, defunctionalize,
};
use flick_backend_support::specialize::dense_loop::collect_ownership_evidence;
use flick_backend_support::specialize::templates::Templates;
use flick_backend_support::specialize::transient::materialize_specialized_transients;
use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecializeConfig, SpecializedProgram, SymbolId, ValueRep, specialize,
    specialize_with_templates,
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

/// Whether `#2562` dense collection loop hoisting and SIMD codegen is enabled.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum DenseSimdMode {
    #[default]
    Enabled,
    Disabled,
}

impl DenseSimdMode {
    #[must_use]
    pub const fn is_enabled(self) -> bool {
        matches!(self, Self::Enabled)
    }
}

/// Codegen toggles controlling debug metadata, `#2535` bounded `Int` loop proofs,
/// `#2562` dense collection SIMD loops, `#2560` bounded closure-family
/// defunctionalization, `#2561` pipeline fusion, `#2563` transient collection
/// sessions, `#2564` bounded arenas, and `#2556` CGU partitioning.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "explicit orthogonal compiler feature toggles for A/B testing"
)]
pub struct EmitOptions {
    pub emit_debug: bool,
    pub range_opt: bool,
    pub dense_simd: DenseSimdMode,
    pub defunc_closures: bool,
    pub defunc_strategy: DispatchStrategy,
    pub fuse_pipelines: bool,
    pub transient_sessions: bool,
    pub auto_arenas: bool,
    pub cgu_mode: CguMode,
}

impl EmitOptions {
    #[must_use]
    pub const fn new(emit_debug: bool, range_opt: bool) -> Self {
        Self {
            emit_debug,
            range_opt,
            dense_simd: DenseSimdMode::Enabled,
            defunc_closures: true,
            defunc_strategy: DispatchStrategy::Auto,
            fuse_pipelines: false,
            transient_sessions: true,
            auto_arenas: true,
            cgu_mode: CguMode::WholeProgram,
        }
    }

    #[must_use]
    pub const fn with_dense_simd(mut self, mode: DenseSimdMode) -> Self {
        self.dense_simd = mode;
        self
    }

    #[must_use]
    pub const fn with_transients(mut self, enabled: bool) -> Self {
        self.transient_sessions = enabled;
        self
    }

    #[must_use]
    pub const fn with_auto_arenas(mut self, enabled: bool) -> Self {
        self.auto_arenas = enabled;
        self
    }

    #[must_use]
    pub const fn with_defunc(mut self, enabled: bool) -> Self {
        self.defunc_closures = enabled;
        self
    }

    #[must_use]
    pub const fn with_defunc_strategy(mut self, strategy: DispatchStrategy) -> Self {
        self.defunc_strategy = strategy;
        self
    }

    #[must_use]
    pub const fn with_fuse_pipelines(mut self, fuse_pipelines: bool) -> Self {
        self.fuse_pipelines = fuse_pipelines;
        self
    }

    #[must_use]
    pub const fn with_cgu_mode(mut self, cgu_mode: CguMode) -> Self {
        self.cgu_mode = cgu_mode;
        self
    }
}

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
    let (fused_cow, fusion_report) =
        pipeline_fuse::maybe_fuse_program(program, options.fuse_pipelines);
    let program_cow = storage_layout::for_layout(fused_cow.as_ref());
    let program = program_cow.as_ref();
    let mut specialized = specialize_for_target(program, roots, profile, templates)?;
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
) -> Result<SpecializedProgram> {
    let primitives = profile.primitive_table();
    let config = SpecializeConfig::default();
    let mut specialized = match templates {
        Some(cache) => specialize_with_templates(program, roots, &primitives, &config, cache),
        None => specialize(program, roots, &primitives, &config),
    }
    .map_err(|err| CodegenError::program(err.to_string()))?;
    for def in specialized.definitions.values_mut() {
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
                let pty =
                    llvm_type_of_rep_unboxed(program, catalog, &p.rep, fun_param_tys.get(idx));
                out_params.push((pname, pty));
            }
            let ret_ty = match &body.rep {
                ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(program, catalog, t),
                ValueRep::Boxed => body
                    .ty
                    .as_ref()
                    .or(fun_ret_ty.as_ref())
                    .map_or(LlvmType::I32, |t| {
                        llvm_type_of_ref_unboxed(program, catalog, t)
                    }),
            };
            (out_params, ret_ty)
        } else {
            let ret_ty = llvm_type_of_rep_unboxed(program, catalog, &def.rep, def.ty.as_ref());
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
