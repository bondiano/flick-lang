//! Polymorphic specialization for the Go backend (`#1049`).
//!
//! Runs `#743` (`flick_backend_support::specialize`) over each of the `own`
//! and `builtins` modules in `Profile::Release`, materializing the concrete
//! specialized copies its code needs in that module while keeping `#743`'s
//! fallback forms over erased `flickrt.Value`.

mod aliases;
mod materialize;
mod one_module;
mod parts;
mod post_opt;
mod post_opt_fuse;
mod post_opt_walk;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;
use std::rc::Rc;

use flick_backend_support::Known;
use flick_backend_support::reach::{self, Key};
pub use flick_backend_support::specialize::{
    BudgetKind, FallbackReason, SpecializeConfig, SpecializeError, SpecializeStats,
};
use flick_ir::{Item, ItemKind, LangItem, Module, Span};

use crate::codegen::around::{Around, Whole};
use crate::codegen::{DerivedInstances, ListConversionSite, Output, TypeDecls, Unsupported};
#[cfg(feature = "component")]
pub(crate) use one_module::instances;
pub(crate) use one_module::{Types, home};

/// Per-build specialization and Go output report for one program entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GoSpecializeReport {
    /// Specialization statistics recorded by `#743`.
    pub stats: SpecializeStats,
    /// Total emitted Go source size in bytes across all generated `.go` files.
    pub go_output_bytes: usize,
    /// Number of generated `.go` source files in the entry's Go module.
    pub go_file_count: usize,
    /// Recorded `[]T <-> []flickrt.Value` list boundary conversion sites.
    pub list_conversions: Vec<ListConversionSite>,
}

impl fmt::Display for GoSpecializeReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} specialized instance(s), {} fallback definition(s), {} direct dict call(s), {} list conversion site(s), {} Go bytes across {} file(s)",
            self.stats.specialized_instances,
            self.stats.fallback_definitions,
            self.stats.direct_dict_calls,
            self.list_conversions.len(),
            self.go_output_bytes,
            self.go_file_count,
        )
    }
}

/// Specialized `own` and `builtins` module sets ready for Go code generation.
pub struct SpecializedModules {
    pub own: Vec<Module>,
    pub builtins: Vec<Module>,
    pub stats: SpecializeStats,
}

/// Entry root keys for an app or test Go build.
#[must_use]
pub fn entry_roots(entry: &str, suites: &[String], test: bool) -> Vec<(String, String)> {
    if !test && suites.is_empty() {
        vec![(entry.to_owned(), "main".to_owned())]
    } else {
        suites
            .iter()
            .map(|m| (m.clone(), "tests".to_owned()))
            .collect()
    }
}

/// Root keys for `flick inspect --emit output --target go --profile release`.
#[must_use]
pub fn inspect_roots(
    own: &[&Module],
    builtins: &[&Module],
    module_name: &str,
) -> Vec<(String, String)> {
    let Some(module) = own
        .iter()
        .chain(builtins)
        .copied()
        .find(|m| m.name == module_name)
    else {
        return Vec::new();
    };
    module
        .items
        .iter()
        .flat_map(|item| {
            reach::defined(item)
                .into_iter()
                .map(|name| (module.name.clone(), name))
        })
        .collect()
}

/// Root keys for source-only builds without a `main` entry: every item defined
/// in `own`, plus referenced keys of binderless top-level destructures.
#[must_use]
pub fn own_roots(own: &[&Module]) -> Vec<(String, String)> {
    let mut roots = Vec::new();
    for module in own {
        for item in &module.items {
            let defined = reach::defined(item);
            if defined.is_empty() {
                reach::uses(item, &mut roots);
            } else {
                for name in defined {
                    roots.push((module.name.clone(), name));
                }
            }
        }
    }
    roots
}

/// Specializes `own` and `builtins` from `roots`, returning `Ok(None)` when no
/// requested root exists in the program (so `codegen::go` can emit its standard
/// missing-entry diagnostic).
///
/// # Errors
///
/// Returns [`Unsupported`] carrying `#743`'s budget diagnostic when
/// [`SpecializeConfig::max_instances`] or [`SpecializeConfig::max_output_bytes`]
/// is exceeded.
pub fn specialize_program(
    own: &[&Module],
    builtins: &[&Module],
    lang: &[LangItem],
    roots: &[Key],
    config: &SpecializeConfig,
) -> Result<Option<SpecializedModules>, Unsupported> {
    let mut modules: Vec<Module> = own.iter().chain(builtins).copied().cloned().collect();
    let is_own: Vec<bool> = (0..modules.len()).map(|m| m < own.len()).collect();
    let stats = specialize_in_place(&mut modules, &is_own, lang, roots, config)?;
    Ok(stats.map(|stats| {
        let builtins = modules.split_off(own.len());
        SpecializedModules {
            own: modules,
            builtins,
            stats,
        }
    }))
}

/// Specializes `modules` in place, each by itself.
///
/// # Errors
///
/// Returns [`Unsupported`] carrying `#743`'s budget diagnostic when a budget
/// in `config` is exceeded.
pub fn specialize_in_place(
    modules: &mut [Module],
    is_own: &[bool],
    lang: &[LangItem],
    roots: &[Key],
    config: &SpecializeConfig,
) -> Result<Option<SpecializeStats>, Unsupported> {
    let refs: Vec<&Module> = modules.iter().collect();
    let index = reach::index(&refs);
    let roots: Vec<Key> = (roots.iter().filter(|key| index.contains_key(*key)))
        .cloned()
        .collect();
    if roots.is_empty() {
        return Ok(None);
    }
    prune_unreachable_builtin_values(modules, is_own, &roots);

    let (made, stats) = specialize_each(modules, is_own, lang, &roots, config)?;
    for (module, items) in modules.iter_mut().zip(made) {
        one_module::apply(module, items);
    }
    Ok(Some(stats))
}

/// The items of one module that a specialization made.
type Made = Vec<(String, Item)>;

fn specialize_each(
    modules: &[Module],
    is_own: &[bool],
    lang: &[LangItem],
    roots: &[Key],
    config: &SpecializeConfig,
) -> Result<(Vec<Made>, SpecializeStats), Unsupported> {
    let refs: Vec<&Module> = modules.iter().collect();
    let of_role = |own: bool| {
        let modules = refs.iter().zip(is_own).filter(move |&(_, is)| *is == own);
        modules.map(|(module, _)| *module).collect::<Vec<_>>()
    };
    let own = of_role(true);
    let (reached, _) = reach::reachable(&refs, &reach::index(&refs), roots);
    let whole: Rc<dyn Around> = Rc::new(Whole::new(&own, &of_role(false)));
    let known = Known::of(lang);
    let types = Types {
        lang: &known,
        decls: &TypeDecls::among(Rc::clone(&whole)),
        derived: &DerivedInstances::among(Rc::clone(&whole), &known),
    };
    let mut stats = SpecializeStats::default();
    let mut made = Vec::with_capacity(modules.len());
    for (&module, roots) in refs.iter().zip(one_module::roots(&refs, &reached)) {
        let (items, of_module) = one_module::specialize(module, &roots, &*whole, types, config)
            .map_err(|err| error_to_unsupported(&err, &own))?;
        add(&mut stats, of_module);
        made.push(items);
    }
    Ok((made, stats))
}

fn add(sum: &mut SpecializeStats, of_module: SpecializeStats) {
    sum.specialized_instances += of_module.specialized_instances;
    sum.fallback_definitions += of_module.fallback_definitions;
    sum.polymorphic_foreigns += of_module.polymorphic_foreigns;
    sum.box_count += of_module.box_count;
    sum.unbox_count += of_module.unbox_count;
    sum.boxed_cells += of_module.boxed_cells;
    sum.direct_dict_calls += of_module.direct_dict_calls;
    sum.runtime_dict_calls += of_module.runtime_dict_calls;
    sum.offset_field_reads += of_module.offset_field_reads;
    sum.label_field_reads += of_module.label_field_reads;
    sum.estimated_output_bytes += of_module.estimated_output_bytes;
    for (def, count) in of_module.instances_per_def {
        *sum.instances_per_def.entry(def).or_default() += count;
    }
}

fn prune_unreachable_builtin_values(
    modules: &mut [Module],
    is_own: &[bool],
    roots: &[(String, String)],
) {
    let mut loc_map: BTreeMap<(String, String), (usize, usize)> = BTreeMap::new();
    let mut pending: Vec<(String, String)> = roots.to_vec();
    for (m_idx, module) in modules.iter().enumerate() {
        for prefix in &module.initialization.prefixes {
            for b in &prefix.bindings {
                pending.push((module.name.clone(), b.clone()));
            }
        }
        for (i_idx, item) in module.items.iter().enumerate() {
            for name in reach::defined(item) {
                loc_map.insert((module.name.clone(), name), (m_idx, i_idx));
            }
        }
    }
    let mut seen = BTreeSet::new();
    while let Some(key) = pending.pop() {
        if let Some(&slot) = loc_map.get(&key)
            && seen.insert(slot)
        {
            reach::uses(&modules[slot.0].items[slot.1], &mut pending);
        }
    }
    for (m_idx, (module, &own_flag)) in modules.iter_mut().zip(is_own).enumerate() {
        if own_flag {
            continue;
        }
        let mut i_idx = 0;
        module.items.retain(|item| {
            let keep =
                !matches!(item.kind, ItemKind::Value { .. }) || seen.contains(&(m_idx, i_idx));
            i_idx += 1;
            keep
        });
    }
}

/// Validates actual emitted Go output size against [`SpecializeConfig::max_output_bytes`]
/// and constructs the per-build [`GoSpecializeReport`].
///
/// # Errors
///
/// Returns [`Unsupported`] carrying `#743`'s [`SpecializeError::BudgetExceeded`]
/// message when total generated `.go` source bytes exceed `max_output_bytes`.
pub fn finish_report(
    output: &Output,
    stats: SpecializeStats,
    config: &SpecializeConfig,
    own: &[&Module],
    roots: &[(String, String)],
) -> Result<GoSpecializeReport, Unsupported> {
    let files = &output.files;
    let is_go_file = |(path, _): &&(String, String)| {
        Path::new(path)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("go"))
    };
    let go_output_bytes: usize = files
        .iter()
        .filter(is_go_file)
        .map(|(_, contents)| contents.len())
        .sum();
    let go_file_count = files.iter().filter(is_go_file).count();

    if let Some(limit) = config.max_output_bytes
        && go_output_bytes > limit
    {
        let def = roots.first().cloned().unwrap_or_else(|| {
            let m = own.first().map_or("main", |m| m.name.as_str());
            (m.to_owned(), "main".to_owned())
        });
        let err = SpecializeError::BudgetExceeded {
            def,
            kind: BudgetKind::MaxOutputBytes,
            limit,
            count: go_output_bytes,
        };
        return Err(error_to_unsupported(&err, own));
    }

    Ok(GoSpecializeReport {
        stats,
        go_output_bytes,
        go_file_count,
        list_conversions: output.list_conversions.clone(),
    })
}

pub(crate) fn error_to_unsupported(err: &SpecializeError, own: &[&Module]) -> Unsupported {
    let span = match err {
        SpecializeError::BudgetExceeded { def, .. } | SpecializeError::UnknownRoot(def) => {
            find_own_item_span(own, def)
        }
        SpecializeError::Layout(_) => None,
    };
    Unsupported {
        message: err.to_string(),
        span,
    }
}

fn find_own_item_span(own: &[&Module], (mod_name, item_name): &(String, String)) -> Option<Span> {
    let module = own.iter().copied().find(|m| &m.name == mod_name)?;
    module
        .items
        .iter()
        .find(|item| reach::defined(item).iter().any(|n| n == item_name))
        .map(|item| item.span)
}
