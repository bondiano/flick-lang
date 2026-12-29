//! Lower reachable, specialized Flick definitions into verified LLVM IR for
//! native (`x86_64-unknown-linux-gnu`) and freestanding core `wasm32`.

mod adt_eq;
mod arena_alloc;
mod arena_prune;
mod bigint;
mod boundary_adt;
mod boundary_box;
mod boundary_multi;
pub mod cgu;
mod cgu_deps;
pub mod closure;
mod closure_abi;
mod closure_curry;
mod coll_promote;
mod coll_promote_rw;
mod collections;
mod collections_agg;
mod collections_eq;
mod collections_seq;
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
mod dict;
mod dict_app;
mod dict_lambda;
mod dict_method;
mod dict_structural;
mod dict_structural_rt;
mod dyn_analyze;
mod dyn_handle;
mod dyn_handle_arms;
mod dyn_perform;
mod emit;
mod emit_exports;
pub mod escape;
pub mod expr;
mod expr_block;
mod expr_borrow;
mod expr_ctor;
mod expr_ctrl;
mod expr_eval;
mod expr_foreign;
mod expr_foreign_call;
mod expr_loop_exit;
mod expr_loop_range;
mod expr_loop_scan;
mod expr_match;
mod expr_ops;
mod expr_pat;
mod expr_pat_bind;
mod expr_pat_helpers;
mod expr_record;
mod expr_tail;
mod expr_util;
mod expr_wit;
mod func_writer;
mod hamt_key;
mod hamt_promote;
mod handle_fast;
mod host_services;
mod ir_opt;
mod ir_source;
pub mod ir_writer;
mod kernel_adt_helpers;
mod kernel_arena;
mod kernel_atomic;
mod kernel_bytes;
mod kernel_cause;
mod kernel_collections;
mod kernel_collections_bits;
mod kernel_collections_ext;
mod kernel_collections_fuse;
mod kernel_collections_hashring_ext;
mod kernel_collections_trie_ext;
mod kernel_collections_trie_ring;
mod kernel_duration;
mod kernel_duration_ops;
mod kernel_effect;
mod kernel_effect_cells;
mod kernel_effect_err;
mod kernel_effect_monad;
mod kernel_effect_par;
mod kernel_effect_tramp;
mod kernel_exit;
mod kernel_file;
mod kernel_http;
mod kernel_http_resp;
mod kernel_instances;
mod kernel_json_patch_arb;
mod kernel_layer;
mod kernel_layer_box;
mod kernel_list;
mod kernel_list_cb;
mod kernel_list_eff;
mod kernel_list_fold;
mod kernel_list_init;
mod kernel_list_scan;
mod kernel_list_zip;
mod kernel_nonempty_result;
mod kernel_owned_array;
mod kernel_par;
mod kernel_par_fiber_ext;
mod kernel_par_queue;
mod kernel_par_queue_ext;
mod kernel_par_stream;
mod kernel_par_stream_comb;
mod kernel_par_stream_ops;
mod kernel_par_stream_tramp;
mod kernel_par_tramp;
mod kernel_prim;
mod kernel_record_dict;
mod kernel_record_dict_ops;
mod kernel_record_row;
mod kernel_ref;
mod kernel_result;
mod kernel_scalar;
mod kernel_schedule;
mod kernel_schema_bridges;
mod kernel_schema_codec_ops;
mod kernel_schema_fln_inspect;
mod kernel_schema_fln_ops;
mod kernel_schema_ops;
mod kernel_schema_rt;
mod kernel_seq;
mod kernel_seq_ops;
mod kernel_seq_tramp;
mod kernel_seq_tramp_ext;
mod kernel_std;
mod kernel_stream_fuse;
mod kernel_stream_fuse_queue;
mod kernel_string;
mod kernel_syncref;
mod kernel_test;
mod kernel_test_box;
mod kernel_transients;
mod no_alloc;
mod no_alloc_span;
pub mod numeric;
mod numeric_pow;
mod options;
pub mod ownership;
pub mod pattern;
pub mod pgo;
mod pipeline_fuse;
mod prepare;
mod program_index;
mod record_dict;
pub mod runtime_calls;
mod runtime_calls_ext;
mod runtime_decls;
mod schema_dec_common;
mod schema_fln;
mod schema_fln_dec;
mod schema_fln_enc;
mod schema_json;
mod schema_json_adt;
mod schema_json_dec;
mod schema_json_eff;
mod schema_json_enc;
mod schema_plan;
mod schema_plan_type;
mod schema_rt;
mod storage;
mod storage_atomic;
mod storage_layout;
mod storage_wasm;
pub mod tail_trampoline;
pub mod target;
pub mod types;
pub mod unboxed;
mod unboxed_box;
mod unboxed_coerce;
mod unboxed_emit;
mod unboxed_eq;
mod unboxed_unbox;
mod unboxed_util;
pub mod wasm_err;
mod wasm_err_plan;
pub mod wit_cabi;
pub mod wit_flat;
pub mod wit_shape;
mod wit_types;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_adt_json;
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
mod tests_http_streams;
#[cfg(test)]
mod tests_ir_opt_regressions;
#[cfg(test)]
mod tests_managed;
#[cfg(test)]
mod tests_no_alloc;
#[cfg(test)]
mod tests_parity;
#[cfg(test)]
mod tests_perf_runtime;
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

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::{error, fmt, result};

use flick_backend::BuildRequest;
use flick_backend_support::opt::fuse_list::FusionReport;
use flick_backend_support::opt::transient::{TransientCaps, TransientStats};
use flick_backend_support::specialize::arena_infer::ArenaReport;
use flick_backend_support::specialize::defunc::{DefuncConfig, DefuncReport, defunctionalize};
use flick_backend_support::specialize::templates::Templates;
use flick_backend_support::specialize::transient::materialize_specialized_transients;
use flick_backend_support::specialize::{SpecExpr, SymbolId};
use flick_ir::memory::TypedMemoryProgram;
use flick_ir::{Program, Span};

use crate::component::world::WitWorld;
use crate::runtime_assets::RuntimeUsage;

use self::cgu::{CguMode, CguUnit, emit_cgu_units};
use self::cps_analyze::CpsPlan;
use self::emit::unwrap_lambda_body;
use self::ir_writer::{SourceIndex, SourceMapEntry, WasmImportDecl};
use self::pattern::TypeRegistry;
pub use self::prepare::TypedMemorySummary;
use self::prepare::{
    build_signatures, merge_cgu_outputs, merge_ownership_evidence, specialize_for_target,
};
use self::tail_trampoline::TailPlan;
use self::target::TargetProfile;
use self::unboxed::UnboxedCatalog;
use self::wasm_err::WasmFailPlan;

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
    pub fn no_alloc(span: Span, message: impl Into<String>) -> Self {
        Self {
            code: "T145",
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
    /// LLVM symbol names to export for a WIT component (`cm32p2_realloc`, exports, post-returns).
    pub wit_exports: Vec<String>,
    /// Encoded WIT component-type metadata when targeting `wasm32-component` / `wasm32-wasi`.
    pub wit_component_pack: Option<wit_cabi::WitComponentPack>,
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

/// Validates with explicit [`EmitOptions`], optional [`TypedMemorySummary`],
/// and optional WIT world contract (`wasm32-component` / `wasm32-wasi`).
pub fn check_with_wit_world(
    program: Cow<'_, Program>,
    typed_memory: Option<&TypedMemorySummary>,
    roots: &[(String, String)],
    profile: TargetProfile,
    sources: &SourceIndex,
    options: EmitOptions,
    wit_world: Option<(&WitWorld, &BuildRequest)>,
) -> Result<()> {
    emit_with_wit_world(
        program,
        typed_memory,
        None,
        None,
        roots,
        profile,
        sources,
        options,
        wit_world,
    )
    .map(drop)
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
    let summary = typed_memory.map(TypedMemorySummary::from_program);
    emit_with_wit_world(
        Cow::Borrowed(program),
        summary.as_ref(),
        templates,
        vm_profile,
        roots,
        profile,
        sources,
        options,
        None,
    )
}

/// Emits deterministic textual LLVM IR with optional `#2565` VM-profile guidance
/// and optional `#2542` WIT Canonical ABI component lowering.
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "full native codegen entry threading templates, memory IR, VM profile, and WIT world"
)]
pub fn emit_with_wit_world(
    program: Cow<'_, Program>,
    typed_memory: Option<&TypedMemorySummary>,
    templates: Option<&Templates>,
    vm_profile: Option<&pgo::CodegenProfile>,
    roots: &[(String, String)],
    profile: TargetProfile,
    sources: &SourceIndex,
    options: EmitOptions,
    wit_world: Option<(&WitWorld, &BuildRequest)>,
) -> Result<EmittedModule> {
    let (opt_cow, mut fusion_report) =
        ir_opt::maybe_optimize_program(program, roots, options.optimize_ir);
    let (fused_cow, post_fusion) =
        pipeline_fuse::maybe_fuse_program(opt_cow, options.fuse_pipelines);
    fusion_report.merge(post_fusion);
    let program_cow = storage_layout::for_layout(fused_cow);
    let program = program_cow.as_ref();
    let active_vm_profile = vm_profile.filter(|p| p.has_usable_entries());
    let mut specialized = specialize_for_target(
        program,
        roots,
        profile,
        templates,
        active_vm_profile,
        options.max_specialize_instances,
        options.optimize_ir,
    )?;
    if profile.kind == target::TargetKind::Wasm32 {
        storage_wasm::reject_wasm_arenas(program, &specialized)?;
    }
    let promoted_hamt =
        hamt_promote::promote_canonical_hashmaps(program, profile, &mut specialized);
    let promoted_trie = hamt_promote::promote_tries(&mut specialized);
    let promoted_ring = hamt_promote::promote_hashrings(&mut specialized);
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
    if promoted_trie {
        catalog.force_boxed("Trie", "Trie");
    }
    if promoted_ring {
        catalog.force_boxed("HashRing", "HashRing");
    }
    if options.test_mode {
        catalog.force_boxed("Test", "AssertionFailed");
    }
    let registry = TypeRegistry::build(program, &mut catalog);
    let sigs = build_signatures(program, &specialized, &mut catalog);
    let direct_host_services = host_services::collect_direct_host_services(&specialized, profile);
    let cps_plan = CpsPlan::build_for_target_with_count(
        &specialized,
        typed_memory.map_or(0, |tm| tm.may_suspend_count),
        direct_host_services,
        profile.supports_posix_host,
    );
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
    let ownership_evidence = merge_ownership_evidence(typed_memory, program);
    let wasm_fail_plan = if profile.kind == target::TargetKind::Wasm32 {
        WasmFailPlan::build(program, &specialized)
    } else {
        WasmFailPlan::default()
    };

    let (mut cgus, exports, has_main_entry) = emit_cgu_units(
        program,
        &specialized,
        &sigs,
        &tail_plan,
        &registry,
        &cps_plan,
        &arena_plan,
        &wasm_fail_plan,
        &catalog,
        &ownership_evidence,
        roots,
        profile,
        sources,
        options,
        active_vm_profile,
    )?;
    no_alloc::confirm_no_alloc(program, &specialized, &sigs, &exports, &cgus)?;

    let (wit_exports, wit_component_pack) = if let Some((world, request)) = wit_world {
        let mut seen_wit = BTreeSet::new();
        let mut imported_wit = Vec::new();
        for unit in &cgus {
            for pair in &unit.wit_bridge_imports {
                if seen_wit.insert(pair.clone()) {
                    imported_wit.push(pair.clone());
                }
            }
        }
        let emitted_wit = wit_cabi::emit_wit_cabi_cgu(
            world,
            request,
            program,
            &specialized,
            &sigs,
            &wasm_fail_plan,
            &mut catalog,
            profile,
            sources,
            &imported_wit,
        )?;
        cgus.push(emitted_wit.cgu);
        (emitted_wit.exports, Some(emitted_wit.pack))
    } else {
        (Vec::new(), None)
    };

    drop(specialized);
    drop(sigs);
    drop(tail_plan);
    drop(registry);
    drop(cps_plan);
    drop(arena_plan);
    drop(wasm_fail_plan);
    drop(catalog);
    drop(ownership_evidence);
    drop(program_cow);

    let (runtime_usage, source_map, wasm_imports, llvm_ir) =
        merge_cgu_outputs(&cgus, options.combine_cgu_ir);

    Ok(EmittedModule {
        profile,
        llvm_ir,
        cgus,
        cgu_mode: options.cgu_mode,
        exports,
        wit_exports,
        wit_component_pack,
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
