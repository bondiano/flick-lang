//! Code Generation Unit (CGU) partitioning and per-CGU LLVM IR emission (`#2556`).
//!
//! Partitions reachable specialized definitions by Flick module while keeping
//! every recursive tail-call SCC (`TailScc`) inside a single CGU so `musttail`
//! and `wasm32` trampolines never cross object-file boundaries. Preserves
//! whole-program single-unit emission as a compatible fallback (`CguMode::WholeProgram`).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::mem;

use flick_backend_support::specialize::arena_infer::ArenaPlan;
use flick_backend_support::specialize::{SpecializedProgram, SymbolId};
use flick_ir::{OwnershipEvidence, Program};

use super::cgu_deps::{
    collect_referenced_symbols, declare_external_symbol, sanitize_stem, uf_find, uf_union,
};
use super::cps_analyze::CpsPlan;
use super::dict::emit_specialized_instance;
use super::emit::{
    emit_definition, emit_host_exports, emit_main_wrapper, emit_scc_trampoline, emit_test_main_cgu,
    emit_test_main_wrapper,
};
use super::ir_writer::{ModuleWriter, SourceIndex, SourceMapEntry, WasmImportDecl};
use super::pattern::TypeRegistry;
use super::pgo::CodegenProfile;
use super::runtime_calls::RuntimeEmitter;
use super::tail_trampoline::{FnSig, TailMode, TailPlan};
use super::target::TargetProfile;
use super::unboxed::UnboxedCatalog;
use super::wasm_err::WasmFailPlan;
use super::{ExportedSymbol, Result};
use crate::runtime_assets::RuntimeUsage;

/// Granularity policy for partitioning lowered LLVM IR into object units.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum CguMode {
    /// Partition by Flick module/SCC when 2+ units exist; single whole-program unit otherwise.
    #[default]
    Auto,
    /// Always partition by Flick module and recursive SCC groups.
    Module,
    /// Compatible whole-program fallback emitting one monolithic `module.ll`.
    WholeProgram,
}

impl CguMode {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Module => "module",
            Self::WholeProgram => "whole-program",
        }
    }

    #[must_use]
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "auto" => Some(Self::Auto),
            "module" => Some(Self::Module),
            "whole-program" => Some(Self::WholeProgram),
            _ => None,
        }
    }
}

/// LLVM symbol linkage for top-level lowered Flick definitions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FnLinkage {
    /// Single-unit internal linkage (maximizes intra-module optimization).
    Internal,
    /// Relocatable cross-CGU linkage hidden from dynamic export tables.
    Hidden,
}

impl FnLinkage {
    #[must_use]
    pub const fn ir_keyword(self) -> &'static str {
        match self {
            Self::Internal => "internal",
            Self::Hidden => "hidden",
        }
    }
}

/// One lowered LLVM IR compilation unit ready for independent `opt`/`llc` caching.
#[derive(Debug, Clone)]
pub struct CguUnit {
    /// Stable unit identifier (`"module"` in whole-program mode, `"cgu_00_<name>"` in multi-CGU).
    pub id: String,
    /// Portable relative LLVM IR filename (`"module.ll"` or `"cgu_00_<name>.ll"`).
    pub filename: String,
    /// Sorted Flick module names assigned to this CGU.
    pub modules: Vec<String>,
    /// Number of top-level specialized definitions lowered inside this CGU.
    pub symbol_count: usize,
    /// Sorted identifiers of external CGUs referenced by this unit.
    pub deps: Vec<String>,
    /// Deterministic textual LLVM IR for this compilation unit.
    pub llvm_ir: String,
    /// Source-map entries emitted for definitions in this unit.
    pub source_map: Vec<SourceMapEntry>,
    /// External WebAssembly imports referenced by definitions in this unit.
    pub wasm_imports: Vec<WasmImportDecl>,
    /// `(wit_module, wit_name)` foreign imports routed through the WIT CABI bridge CGU.
    pub wit_bridge_imports: Vec<(String, String)>,
    /// Runtime C99 slices required by this unit.
    pub runtime_usage: RuntimeUsage,
    pub host_stack_records: Vec<super::storage_stack::HostStackRecord>,
    pub has_exports: bool,
    pub has_main: bool,
}

struct Partition {
    id: String,
    filename: String,
    modules: Vec<String>,
    symbols: Vec<SymbolId>,
    scc_ids: Vec<usize>,
}

/// Emits one or more isolated LLVM IR units according to `mode`, aggregating
/// exports, `main` presence, source mappings, and runtime usage.
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "coordinates lowered CGU units over shared immutable program analysis tables"
)]
pub(super) fn emit_cgu_units(
    program: &Program,
    specialized: &SpecializedProgram,
    sigs: &BTreeMap<SymbolId, FnSig>,
    tail_plan: &TailPlan,
    registry: &TypeRegistry,
    cps_plan: &CpsPlan,
    arena_plan: &ArenaPlan,
    wasm_fail_plan: &WasmFailPlan,
    base_catalog: &UnboxedCatalog,
    ownership_evidence: &[OwnershipEvidence],
    roots: &[(String, String)],
    profile: TargetProfile,
    sources: &SourceIndex,
    options: super::EmitOptions,
    vm_profile: Option<&CodegenProfile>,
) -> Result<(Vec<CguUnit>, Vec<ExportedSymbol>, bool)> {
    let partitions = build_partitions(specialized, tail_plan, options.cgu_mode);
    let multi = partitions.len() > 1;
    let is_wit_component = matches!(profile.platform, "wasm32-component" | "wasm32-wasi");
    let linkage = if multi || is_wit_component {
        FnLinkage::Hidden
    } else {
        FnLinkage::Internal
    };

    let mut sym_to_cgu: HashMap<&SymbolId, &str> = HashMap::new();
    for part in &partitions {
        for sym in &part.symbols {
            sym_to_cgu.insert(sym, part.id.as_str());
        }
    }

    let program_uses_mt_rc =
        options.test_mode || super::expr_util::program_uses_par_stream(program, specialized);
    let mut units = Vec::with_capacity(partitions.len());
    let mut all_exports = Vec::new();
    let mut has_main_entry = false;
    let base_layout_len = base_catalog.layouts().len();
    let base_agg_defs = base_catalog.format_type_defs();
    let mut catalog = base_catalog.clone();

    for part in &partitions {
        let owned_set: BTreeSet<SymbolId> = part.symbols.iter().cloned().collect();
        let mut mw = ModuleWriter::new(profile, options.emit_debug);
        mw.sources = sources.clone();
        let mut rt = RuntimeEmitter::new(profile);
        rt.mt_rc = program_uses_mt_rc;
        catalog.reset_to_len(base_layout_len);

        // Declare ONLY external symbols actually referenced by this CGU so
        // edits to unrelated CGUs never perturb this CGU's LLVM IR bytes.
        let mut dep_cgus = BTreeSet::new();
        if multi {
            let mut ext_syms = BTreeSet::new();
            for sym in &part.symbols {
                if let Some(def) = specialized.definitions.get(sym) {
                    collect_referenced_symbols(&def.body, &mut ext_syms);
                }
            }
            for dep_sym in ext_syms {
                if owned_set.contains(&dep_sym) {
                    continue;
                }
                if let Some(sig) = sigs.get(&dep_sym) {
                    declare_external_symbol(&mut mw, sig, cps_plan.fn_may_suspend(&dep_sym));
                }
                if let Some(&owner) = sym_to_cgu.get(&dep_sym) {
                    dep_cgus.insert(owner.to_owned());
                } else if specialized.instances.contains_key(&dep_sym) {
                    dep_cgus.insert("cgu_zz_instances".to_owned());
                }
            }
        }

        for &scc_id in &part.scc_ids {
            let scc = &tail_plan.sccs[scc_id];
            if matches!(
                tail_plan.mode(&scc.members[0]),
                TailMode::TrampolineScc { .. }
            ) && scc.members.iter().all(|m| !cps_plan.fn_may_suspend(m))
            {
                emit_scc_trampoline(
                    program,
                    specialized,
                    sigs,
                    tail_plan,
                    registry,
                    cps_plan,
                    arena_plan,
                    wasm_fail_plan,
                    &mut catalog,
                    &mut mw,
                    &mut rt,
                    scc,
                    ownership_evidence,
                    options,
                    vm_profile,
                )?;
            }
        }

        for sym in &part.symbols {
            let def = &specialized.definitions[sym];
            let sig = &sigs[sym];
            let tail_mode = tail_plan.mode(sym);
            emit_definition(
                program,
                specialized,
                sigs,
                tail_plan,
                registry,
                cps_plan,
                arena_plan,
                wasm_fail_plan,
                &mut catalog,
                &mut mw,
                &mut rt,
                sources,
                sym,
                def,
                sig,
                &tail_mode,
                ownership_evidence,
                options,
                linkage,
                vm_profile,
            )?;
        }

        if !multi {
            for inst in specialized.instances.values() {
                emit_specialized_instance(
                    program,
                    specialized,
                    sigs,
                    tail_plan,
                    registry,
                    cps_plan,
                    arena_plan,
                    wasm_fail_plan,
                    &mut catalog,
                    &mut mw,
                    &mut rt,
                    inst,
                    linkage,
                )?;
            }
        }

        let filter = multi.then_some(&owned_set);
        let (unit_exports, unit_main) = if is_wit_component {
            (Vec::new(), false)
        } else if options.test_mode {
            let main = if multi {
                false
            } else {
                emit_test_main_wrapper(roots, specialized, sigs, profile, &mut mw, &mut rt)?
            };
            (Vec::new(), main)
        } else {
            let ex = emit_host_exports(
                program,
                specialized,
                sigs,
                wasm_fail_plan,
                profile,
                &catalog,
                &mut mw,
                &mut rt,
                filter,
            );
            let main =
                emit_main_wrapper(roots, specialized, sigs, profile, &mut mw, &mut rt, filter)?;
            (ex, main)
        };

        let emit_header = rt.usage.needs_header_type();
        let emit_cps = rt.usage.has_effects();
        let extra_agg;
        let agg_defs: &str = if catalog.layouts().len() == base_layout_len {
            &base_agg_defs
        } else {
            extra_agg = format!(
                "{base_agg_defs}{}",
                catalog.format_type_defs_from(base_layout_len)
            );
            &extra_agg
        };
        let source_map = mem::take(&mut mw.source_map);
        let wasm_imports = mem::take(&mut mw.wasm_imports);
        let wit_bridge_imports = mem::take(&mut mw.wit_bridge_imports);
        let host_stack_records = mem::take(&mut mw.host_stack_records);
        let llvm_ir = mw.finish(sources, emit_header, emit_cps, agg_defs);

        let has_exports = !unit_exports.is_empty();
        all_exports.extend(unit_exports);
        has_main_entry |= unit_main;

        units.push(CguUnit {
            id: part.id.clone(),
            filename: part.filename.clone(),
            modules: part.modules.clone(),
            symbol_count: part.symbols.len(),
            deps: dep_cgus.into_iter().collect(),
            llvm_ir,
            source_map,
            wasm_imports,
            wit_bridge_imports,
            runtime_usage: rt.usage,
            host_stack_records,
            has_exports,
            has_main: unit_main,
        });
    }

    if multi && !specialized.instances.is_empty() {
        let mut mw = ModuleWriter::new(profile, options.emit_debug);
        mw.sources = sources.clone();
        let mut rt = RuntimeEmitter::new(profile);
        rt.mt_rc = program_uses_mt_rc;
        catalog.reset_to_len(base_layout_len);
        let mut ext_syms = BTreeSet::new();
        for inst in specialized.instances.values() {
            for mexpr in inst.methods.values() {
                collect_referenced_symbols(mexpr, &mut ext_syms);
            }
        }
        let mut dep_cgus = BTreeSet::new();
        for dep_sym in ext_syms {
            if let Some(sig) = sigs.get(&dep_sym) {
                declare_external_symbol(&mut mw, sig, cps_plan.fn_may_suspend(&dep_sym));
            }
            if let Some(&owner) = sym_to_cgu.get(&dep_sym) {
                dep_cgus.insert(owner.to_owned());
            }
        }
        for inst in specialized.instances.values() {
            emit_specialized_instance(
                program,
                specialized,
                sigs,
                tail_plan,
                registry,
                cps_plan,
                arena_plan,
                wasm_fail_plan,
                &mut catalog,
                &mut mw,
                &mut rt,
                inst,
                linkage,
            )?;
        }
        for inst in specialized.instances.values() {
            mw.decls.remove(&super::dict::inst_llvm_name(&inst.symbol));
        }
        let emit_header = rt.usage.needs_header_type();
        let emit_cps = rt.usage.has_effects();
        let extra_agg;
        let agg_defs: &str = if catalog.layouts().len() == base_layout_len {
            &base_agg_defs
        } else {
            extra_agg = format!(
                "{base_agg_defs}{}",
                catalog.format_type_defs_from(base_layout_len)
            );
            &extra_agg
        };
        let source_map = mem::take(&mut mw.source_map);
        let wasm_imports = mem::take(&mut mw.wasm_imports);
        let wit_bridge_imports = mem::take(&mut mw.wit_bridge_imports);
        let llvm_ir = mw.finish(sources, emit_header, emit_cps, agg_defs);
        units.push(CguUnit {
            id: "cgu_zz_instances".to_owned(),
            filename: "cgu_zz_instances.ll".to_owned(),
            modules: vec!["<instances>".to_owned()],
            symbol_count: specialized.instances.len(),
            deps: dep_cgus.into_iter().collect(),
            llvm_ir,
            source_map,
            wasm_imports,
            wit_bridge_imports,
            runtime_usage: rt.usage,
            host_stack_records: Vec::new(),
            has_exports: false,
            has_main: false,
        });
    }

    if multi && options.test_mode && !is_wit_component {
        let test_cgu = emit_test_main_cgu(
            roots,
            specialized,
            sigs,
            cps_plan,
            &sym_to_cgu,
            profile,
            sources,
            options.emit_debug,
        )?;
        has_main_entry |= test_cgu.has_main;
        units.push(test_cgu);
    }

    Ok((units, all_exports, has_main_entry))
}

fn build_partitions(
    specialized: &SpecializedProgram,
    tail_plan: &TailPlan,
    mode: CguMode,
) -> Vec<Partition> {
    if mode == CguMode::WholeProgram || specialized.definitions.is_empty() {
        return vec![whole_program_partition(specialized, tail_plan)];
    }

    let mut module_list: Vec<String> = specialized
        .definitions
        .values()
        .map(|d| d.source.0.clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    module_list.sort();

    let module_idx: BTreeMap<String, usize> = module_list
        .iter()
        .enumerate()
        .map(|(i, m)| (m.clone(), i))
        .collect();
    let mut parent: Vec<usize> = (0..module_list.len()).collect();

    // Union every module participating in a mutual tail-call SCC so tailcc /
    // trampoline dispatchers stay strictly intra-CGU.
    for scc in &tail_plan.sccs {
        let mut iter = scc
            .members
            .iter()
            .filter_map(|sym| specialized.definitions.get(sym))
            .filter_map(|def| module_idx.get(&def.source.0).copied());
        if let Some(first) = iter.next() {
            for other in iter {
                uf_union(&mut parent, first, other);
            }
        }
    }

    let mut groups: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
    for (idx, m) in module_list.iter().enumerate() {
        let root = uf_find(&mut parent, idx);
        groups.entry(root).or_default().insert(m.clone());
    }

    if mode == CguMode::Auto && groups.len() <= 1 {
        return vec![whole_program_partition(specialized, tail_plan)];
    }

    let mut sorted_groups: Vec<Vec<String>> = groups
        .into_values()
        .map(|set| set.into_iter().collect())
        .collect();
    sorted_groups.sort();

    let mut mod_to_group: BTreeMap<String, usize> = BTreeMap::new();
    for (gi, mods) in sorted_groups.iter().enumerate() {
        for m in mods {
            mod_to_group.insert(m.clone(), gi);
        }
    }

    let mut group_syms: Vec<Vec<SymbolId>> = vec![Vec::new(); sorted_groups.len()];
    for (sym, def) in &specialized.definitions {
        let gi = mod_to_group[&def.source.0];
        group_syms[gi].push(sym.clone());
    }

    let mut group_sccs: Vec<Vec<usize>> = vec![Vec::new(); sorted_groups.len()];
    for scc in &tail_plan.sccs {
        if let Some(first_sym) = scc.members.first()
            && let Some(def) = specialized.definitions.get(first_sym)
        {
            let gi = mod_to_group[&def.source.0];
            group_sccs[gi].push(scc.id);
        }
    }

    let mut used_ids = BTreeSet::new();
    let mut parts = Vec::with_capacity(sorted_groups.len());
    for (gi, mods) in sorted_groups.into_iter().enumerate() {
        let stem = sanitize_stem(&mods[0]);
        let mut id = format!("cgu_{gi:02}_{stem}");
        while !used_ids.insert(id.clone()) {
            id.push('_');
        }
        let filename = format!("{id}.ll");
        parts.push(Partition {
            id,
            filename,
            modules: mods,
            symbols: mem::take(&mut group_syms[gi]),
            scc_ids: mem::take(&mut group_sccs[gi]),
        });
    }
    parts
}

fn whole_program_partition(specialized: &SpecializedProgram, tail_plan: &TailPlan) -> Partition {
    let modules: Vec<String> = specialized
        .definitions
        .values()
        .map(|d| d.source.0.clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    Partition {
        id: "module".into(),
        filename: "module.ll".into(),
        modules,
        symbols: specialized.definitions.keys().cloned().collect(),
        scc_ids: tail_plan.sccs.iter().map(|s| s.id).collect(),
    }
}

/// Formats a compact JSON metadata summary of emitted CGUs for `exports.json`.
#[must_use]
pub fn cgu_manifest_json(mode: CguMode, units: &[CguUnit]) -> serde_json::Value {
    let items: Vec<serde_json::Value> = units
        .iter()
        .map(|u| {
            serde_json::json!({
                "id": u.id,
                "file": u.filename,
                "modules": u.modules,
                "symbol_count": u.symbol_count,
                "deps": u.deps,
                "ir_bytes": u.llvm_ir.len(),
                "has_exports": u.has_exports,
                "has_main": u.has_main,
            })
        })
        .collect();
    serde_json::json!({
        "mode": mode.as_str(),
        "count": units.len(),
        "units": items,
    })
}
