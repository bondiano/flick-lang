//! Shared portable release IR optimization pass for `flick/native`.
//!
//! Runs `flick_backend_support::opt::optimize_with_cost` over user modules
//! before pipeline fusion and whole-program specialization, enabling `@inline`
//! stdlib combinator expansion (`Option.*`, `Result.*`), partial evaluation of
//! function-record chains (`Optic.*`), dictionary devirtualization, variant
//! SROA, and dead-code elimination on par with the JS and Go backends.

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::Known;
use flick_backend_support::dict_norm::{InstanceLookup, InstanceSummary, instance_summary};
use flick_backend_support::opt::fuse_list::FusionReport;
use flick_backend_support::opt::{self, InlineCost, OptimizeContext, TransientCaps};
use flick_ir::{Module, Program};

const MAX_GENERIC_CACHE_ENTRIES: usize = 512;

struct NativeInlineCost;

impl InlineCost for NativeInlineCost {
    fn specialize_prim_classes(&self) -> bool {
        false
    }

    fn transient_caps(&self) -> TransientCaps {
        TransientCaps::ALL_NATIVE
    }
}

struct OptimizeIndex<'a> {
    builtin_set: BTreeSet<&'a str>,
    modules_by_name: BTreeMap<&'a str, &'a Module>,
    exports_by_mod: BTreeMap<&'a str, BTreeSet<&'a str>>,
    arities: BTreeMap<(&'a str, &'a str), usize>,
    generics_cache: RefCell<BTreeMap<(String, String), Option<opt::Generic>>>,
}

impl<'a> OptimizeIndex<'a> {
    fn new(program: &'a Program, own_set: &BTreeSet<&'a str>) -> Self {
        let mut builtin_set = BTreeSet::new();
        let mut modules_by_name = BTreeMap::new();
        let mut exports_by_mod = BTreeMap::new();
        let mut arities = BTreeMap::new();
        for m in &program.modules {
            let mname = m.name.as_str();
            modules_by_name.insert(mname, m);
            if !own_set.contains(mname) {
                builtin_set.insert(mname);
            }
            let mut exps = BTreeSet::new();
            for v in &m.exports.values {
                exps.insert(v.name.as_str());
            }
            for h in &m.exports.host {
                exps.insert(h.name.as_str());
            }
            exports_by_mod.insert(mname, exps);
            for (name, arity) in m.items.iter().filter_map(opt::arity) {
                arities.entry((mname, name)).or_insert(arity);
            }
        }
        Self {
            builtin_set,
            modules_by_name,
            exports_by_mod,
            arities,
            generics_cache: RefCell::new(BTreeMap::new()),
        }
    }

    fn lookup_generic(&self, owner: &str, name: &str) -> Option<opt::Generic> {
        if is_native_kernel_item(owner, name) {
            return None;
        }
        let key = (owner.to_owned(), name.to_owned());
        if let Some(cached) = self.generics_cache.borrow().get(&key) {
            return cached.clone();
        }
        let computed = self.modules_by_name.get(owner).and_then(|m| {
            let exports = self.exports_by_mod.get(owner)?;
            opt::names_only(m, name, &|n| exports.contains(n))
        });
        let mut cache = self.generics_cache.borrow_mut();
        if cache.len() < MAX_GENERIC_CACHE_ENTRIES {
            cache.insert(key, computed.clone());
        }
        computed
    }

    fn lookup_definition(&self, owner: &str, name: &str) -> Option<opt::Generic> {
        if is_native_kernel_item(owner, name) {
            return None;
        }
        let module = self.modules_by_name.get(owner)?;
        opt::names_only(module, name, &|_| true)
    }
}

struct NativeInstanceLookup<'a> {
    index: &'a OptimizeIndex<'a>,
    current_module: &'a str,
}

impl InstanceLookup for NativeInstanceLookup<'_> {
    fn lookup_instance(&self, module: &str, name: &str) -> Option<InstanceSummary> {
        let target = self.index.modules_by_name.get(module)?;
        instance_summary(target, name)
    }

    fn is_value_reachable(&self, module: &str, name: &str) -> bool {
        module == self.current_module
            || self
                .index
                .exports_by_mod
                .get(module)
                .is_some_and(|exports| exports.contains(name))
    }
}

/// Runs the shared portable release optimizer over user modules when `enabled`.
pub(super) fn maybe_optimize_program<'p>(
    mut program: Cow<'p, Program>,
    roots: &[(String, String)],
    enabled: bool,
) -> (Cow<'p, Program>, FusionReport) {
    if !enabled {
        return (program, FusionReport::default());
    }
    let (rewritten, fusion_report) = {
        let program_ref = program.as_ref();
        let has_builtin_flag = program_ref.modules.iter().any(|m| m.builtin);
        let has_std_pkg = program_ref
            .modules
            .iter()
            .any(|m| m.package.as_deref() == Some("std"));
        let own: Vec<&str> = program_ref
            .modules
            .iter()
            .filter(|m| is_user_module(m, has_builtin_flag, has_std_pkg))
            .map(|m| m.name.as_str())
            .collect();
        if own.is_empty() {
            return (program, FusionReport::default());
        }
        let own_set: BTreeSet<&str> = own.iter().copied().collect();
        let known = Known::of_program(&program_ref.lang, &own);
        let index = OptimizeIndex::new(program_ref, &own_set);
        let builtin = |owner: &str| index.builtin_set.contains(owner);
        let primitives = opt::eval::ReviewedPrimitives::build(
            &program_ref.modules,
            &builtin,
            &known,
            &|_, foreign, prim| foreign.binding.module_export() == Some(prim.binding()),
        );
        let eval_config = opt::eval::EvalConfig::default();
        let inline_cost = NativeInlineCost;

        let mut fusion_report = FusionReport::default();
        let mut rewritten: Vec<(usize, Module)> = Vec::new();
        for (idx, module) in program_ref.modules.iter().enumerate() {
            if !own_set.contains(module.name.as_str()) {
                continue;
            }
            let mut local_exported: BTreeSet<&str> = index
                .exports_by_mod
                .get(module.name.as_str())
                .cloned()
                .unwrap_or_default();
            for (rmod, rname) in roots {
                if rmod == &module.name {
                    local_exported.insert(rname.as_str());
                }
            }
            local_exported.extend(
                module
                    .initialization
                    .prefixes
                    .iter()
                    .flat_map(|p| p.bindings.iter().map(String::as_str)),
            );
            let exported = |name: &str| local_exported.contains(name);
            let generics = |owner: &str, name: &str| index.lookup_generic(owner, name);
            let definitions = |owner: &str, name: &str| index.lookup_definition(owner, name);
            let arity = |owner: &str, name: &str| index.arities.get(&(owner, name)).copied();
            let instances = NativeInstanceLookup {
                index: &index,
                current_module: &module.name,
            };
            let ctx = OptimizeContext {
                exported: &exported,
                generics: &generics,
                definitions: &definitions,
                arity: &arity,
                lang: &known,
                builtin: &builtin,
                eval_config: &eval_config,
                primitives: &primitives,
                inline_cost: &inline_cost,
                instances: &instances,
                spans: &|_| {},
            };
            let mut out_mod = module.clone();
            let telem = opt::optimize_with_telemetry(&mut out_mod, &ctx);
            fusion_report.merge(telem.telemetry.fusion);
            rewritten.push((idx, out_mod));
        }
        (rewritten, fusion_report)
    };

    if !rewritten.is_empty() {
        let out = program.to_mut();
        for (idx, m) in rewritten {
            out.modules[idx] = m;
        }
    }
    (program, fusion_report)
}

fn is_native_kernel_item(owner: &str, name: &str) -> bool {
    match owner {
        "HashMap" | "HashMap.Trie" | "HashSet" | "Trie" | "Trie.Node" | "HashRing" | "BigInt" => {
            true
        }
        "List" | "List.Core" | "List.Search" => matches!(
            name,
            "sort"
                | "reverse"
                | "range"
                | "zip"
                | "map"
                | "filter"
                | "all"
                | "count_by"
                | "fold_left"
        ),
        "Option" => name == "all",
        _ => false,
    }
}

fn is_user_module(module: &Module, has_builtin_flag: bool, has_std_pkg: bool) -> bool {
    if module.builtin || module.package.as_deref() == Some("std") {
        return false;
    }
    if has_builtin_flag || has_std_pkg {
        return true;
    }
    !matches!(
        module.name.as_str(),
        "Prelude"
            | "Core"
            | "Instances"
            | "Option"
            | "Result"
            | "Int"
            | "Float"
            | "String"
            | "Bool"
            | "Collections"
            | "Proven"
            | "List"
            | "Bytes"
            | "OwnedArray"
            | "Seq"
            | "Ref"
            | "Atomic"
            | "Scope"
            | "Effect"
            | "Local"
    ) && !module.name.starts_with("List.")
        && !module.name.starts_with("OwnedArray.")
        && !module.name.starts_with("Seq.")
        && !module.name.starts_with("Std.")
        && !module.name.starts_with("Local.")
}
