//! Target specialization, lambda coalescing, LLVM signature construction, and CGU output merging.

use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use flick_backend_support::specialize::dense_loop::collect_ownership_evidence;
use flick_backend_support::specialize::templates::Templates;
use flick_backend_support::specialize::{
    DefMode, SpecExpr, SpecExprKind, SpecializeConfig, SpecializedProgram, SymbolId, ValueRep,
    specialize, specialize_with_profile, specialize_with_templates,
    specialize_with_templates_and_profile,
};
use flick_ir::memory::{SuspensionClass, TypedMemoryProgram};
use flick_ir::{Lit, OwnershipEvidence, Program};

/// Compact facts extracted from a validated [`TypedMemoryProgram`] so the full
/// VM memory-IR payload can be dropped before decoding or specializing `Program`.
#[derive(Debug, Clone, Default)]
pub struct TypedMemorySummary {
    pub may_suspend_count: usize,
    pub ownership_evidence: Vec<OwnershipEvidence>,
}

impl TypedMemorySummary {
    /// Extracts suspension counts and validated ownership claims from `tm`.
    #[must_use]
    pub fn from_program(tm: &TypedMemoryProgram) -> Self {
        let may_suspend_count = tm
            .suspension_sites
            .values()
            .filter(|s| s.class == SuspensionClass::MaySuspend)
            .count();
        let ownership_evidence = collect_ownership_evidence(Some(tm), &[]);
        Self {
            may_suspend_count,
            ownership_evidence,
        }
    }
}

pub(super) fn merge_ownership_evidence(
    summary: Option<&TypedMemorySummary>,
    program: &Program,
) -> Vec<OwnershipEvidence> {
    let mut out = summary.map_or_default(|tm| tm.ownership_evidence.clone());
    for claim in program
        .modules
        .iter()
        .flat_map(|m| &m.exports.ownership_evidence)
    {
        if claim.validate_shape().is_ok() && !out.contains(claim) {
            out.push(claim.clone());
        }
    }
    out
}

use crate::runtime_assets::RuntimeUsage;

use super::cgu::CguUnit;
use super::ir_writer::{SourceMapEntry, WasmImportDecl, mangle_symbol};
use super::pattern::{collect_pat_binders, simple_param_name};
use super::tail_trampoline::FnSig;
use super::target::TargetProfile;
use super::types::{LlvmType, llvm_type_of_rep_unboxed, split_fun_type};
use super::unboxed::UnboxedCatalog;
use super::{CodegenError, Result, kernel_par_tramp, pgo};

pub(super) fn merge_cgu_outputs(
    cgus: &[CguUnit],
    combine_ir: bool,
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
    let llvm_ir = if !combine_ir {
        String::new()
    } else if cgus.len() == 1 {
        cgus[0].llvm_ir.clone()
    } else {
        let cap: usize = cgus
            .iter()
            .map(|u| u.filename.len() + u.llvm_ir.len() + 14)
            .sum();
        let mut combined = String::with_capacity(cap);
        for (i, u) in cgus.iter().enumerate() {
            if i > 0 {
                combined.push('\n');
            }
            combined.push_str("; === ");
            combined.push_str(&u.filename);
            combined.push_str(" ===\n");
            combined.push_str(&u.llvm_ir);
        }
        combined
    };
    (runtime_usage, source_map, wasm_imports, llvm_ir)
}

pub(super) fn specialize_for_target(
    program: &Program,
    roots: &[(String, String)],
    profile: TargetProfile,
    templates: Option<&Templates>,
    vm_profile: Option<&pgo::CodegenProfile>,
    max_instances: Option<usize>,
    optimize_ir: bool,
) -> Result<SpecializedProgram> {
    let primitives = profile.primitive_table();
    let mut config = SpecializeConfig {
        compute_layouts: false,
        fallback_on_budget: vm_profile.is_none(),
        ..SpecializeConfig::default()
    };
    if let Some(limit) = max_instances {
        config.max_instances = limit;
    } else if !optimize_ir && vm_profile.is_none() {
        // Debug builds bound polymorphic monomorphization so large test suites
        // compile rapidly via uniform `$boxed` fallback beyond the first 128
        // polymorphic instantiations while keeping monomorphic code unboxed.
        config.max_instances = 128;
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

pub(super) fn build_signatures(
    program: &Program,
    specialized: &SpecializedProgram,
    catalog: &mut UnboxedCatalog,
) -> BTreeMap<SymbolId, FnSig> {
    let mut sigs = BTreeMap::new();
    for (sym, def) in &specialized.definitions {
        let llvm_name = mangle_symbol(sym.as_str());
        let is_fallback = matches!(def.mode, DefMode::Fallback(_));
        let dict_count = def.runtime_dicts.len();
        let (mut params, ret) = if let SpecExprKind::Lambda { params, body } = &def.body.kind {
            let (fun_param_tys, fun_ret_ty) = match def.ty.as_ref() {
                Some(t) => {
                    let (ps, r) = split_fun_type(t, params.len());
                    (ps, Some(r))
                }
                None => (Vec::new(), None),
            };
            let mut out_params = Vec::with_capacity(dict_count + params.len());
            for dname in &def.runtime_dicts {
                out_params.push((dname.clone(), LlvmType::Ptr));
            }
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
                llvm_type_of_rep_unboxed(
                    program,
                    catalog,
                    &body.rep,
                    body.ty.as_ref().or(fun_ret_ty.as_ref()),
                )
            };
            (out_params, ret_ty)
        } else {
            let mut out_params = Vec::with_capacity(dict_count);
            for dname in &def.runtime_dicts {
                out_params.push((dname.clone(), LlvmType::Ptr));
            }
            let ret_ty = if is_fallback {
                LlvmType::Ptr
            } else {
                llvm_type_of_rep_unboxed(program, catalog, &def.rep, def.ty.as_ref())
            };
            (out_params, ret_ty)
        };
        let _ = &mut params;
        sigs.insert(
            sym.clone(),
            FnSig {
                llvm_name,
                dict_count,
                params,
                ret,
            },
        );
    }
    sigs
}
