//! Whole-program polymorphic specialization for the Go backend (`#1049`).
//!
//! Runs `#743` (`flick_backend_support::specialize`) over the combined `own`
//! and `builtins` modules in `Profile::Release`, materializing concrete
//! specialized copies into their defining modules while keeping `#743`'s
//! fallback forms over erased `flickrt.Value`.

mod materialize;
mod parts;
mod post_opt;
mod post_opt_fuse;
mod post_opt_walk;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;

use flick_backend_support::Known;
use flick_backend_support::layout::PrimitiveTable;
use flick_backend_support::reach;
use flick_backend_support::specialize as core_spec;
pub use flick_backend_support::specialize::{
    BudgetKind, FallbackReason, SpecializeConfig, SpecializeError, SpecializeStats,
};
use flick_ir::{Item, ItemKind, LangItem, Module, Span};

use crate::codegen::{ListConversionSite, Output, Unsupported, derived_instances, type_decls};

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

/// Runs deterministic whole-program specialization over `own` and `builtins`
/// from `roots`, returning `Ok(None)` when no requested root exists in the
/// program (so `codegen::go` can emit its standard missing-entry diagnostic).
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
    roots: &[(String, String)],
    config: &SpecializeConfig,
) -> Result<Option<SpecializedModules>, Unsupported> {
    specialize_program_with_templates(own, builtins, lang, roots, config, None)
}

/// Specializes split modules using compatible templates from a host session.
pub(super) fn specialize_program_with_templates(
    own: &[&Module],
    builtins: &[&Module],
    lang: &[LangItem],
    roots: &[(String, String)],
    config: &SpecializeConfig,
    templates: Option<&core_spec::templates::Templates>,
) -> Result<Option<SpecializedModules>, Unsupported> {
    let mut defined_keys = BTreeSet::new();
    for m in own.iter().chain(builtins) {
        for item in &m.items {
            for name in reach::defined(item) {
                defined_keys.insert((m.name.clone(), name));
            }
        }
    }
    let existing_roots: Vec<(String, String)> = roots
        .iter()
        .filter(|k| defined_keys.contains(*k))
        .cloned()
        .collect();
    if existing_roots.is_empty() {
        return Ok(None);
    }

    let all_refs: Vec<&Module> = own.iter().chain(builtins).copied().collect();
    let known = Known::of(lang);
    let decls = type_decls(own, builtins);
    let derived = derived_instances(&all_refs, &known);
    let mut go_cfg = config.clone();
    go_cfg.retain_fallback_bodies = false;
    go_cfg.compute_layouts = false;

    let mut staged: Vec<(String, String, Item)> = Vec::new();
    let stats = core_spec::stream_with_templates(
        &all_refs,
        lang,
        &existing_roots,
        &PrimitiveTable::target_64(),
        &go_cfg,
        &mut |def, stream_idx| {
            let sym_map = materialize::SymbolMap {
                index: stream_idx,
                lang: &known,
                decls: &decls,
                derived: &derived,
            };
            if let Some(entry) = materialize::materialize_one_def(def, &sym_map) {
                staged.push(entry);
            }
        },
        templates,
    )
    .map_err(|err| error_to_unsupported(&err, own))?;

    let own_names: BTreeSet<&str> = own.iter().map(|m| m.name.as_str()).collect();
    post_opt::simplify_staged(&mut staged, &own_names);
    let (own_out, builtins_out) = materialize::apply_staged_to_split(own, builtins, staged);

    Ok(Some(SpecializedModules {
        own: own_out,
        builtins: builtins_out,
        stats,
    }))
}

/// Specializes `modules` in place without cloning untouched modules.
///
/// # Errors
///
/// Returns [`Unsupported`] carrying `#743`'s budget diagnostic when a budget
/// in `config` is exceeded.
pub fn specialize_in_place(
    modules: &mut [Module],
    is_own: &[bool],
    lang: &[LangItem],
    roots: &[(String, String)],
    config: &SpecializeConfig,
) -> Result<Option<SpecializeStats>, Unsupported> {
    specialize_in_place_with_templates(modules, is_own, lang, roots, config, None)
}

/// Specializes in place with a session shared across the entry points of this build.
pub(super) fn specialize_in_place_with_templates(
    modules: &mut [Module],
    is_own: &[bool],
    lang: &[LangItem],
    roots: &[(String, String)],
    config: &SpecializeConfig,
    templates: Option<&core_spec::templates::Templates>,
) -> Result<Option<SpecializeStats>, Unsupported> {
    let mut defined_keys = BTreeSet::new();
    for m in modules.iter() {
        for item in &m.items {
            for name in reach::defined(item) {
                defined_keys.insert((m.name.clone(), name));
            }
        }
    }
    let existing_roots: Vec<(String, String)> = roots
        .iter()
        .filter(|k| defined_keys.contains(*k))
        .cloned()
        .collect();
    if existing_roots.is_empty() {
        return Ok(None);
    }

    prune_unreachable_builtin_values(modules, is_own, &existing_roots);

    let (stats, staged) = {
        let mut own_refs = Vec::new();
        let mut builtin_refs = Vec::new();
        for (m, &own_flag) in modules.iter().zip(is_own) {
            if own_flag {
                own_refs.push(m);
            } else {
                builtin_refs.push(m);
            }
        }
        let all_refs: Vec<&Module> = own_refs.iter().chain(&builtin_refs).copied().collect();
        let known = Known::of(lang);
        let decls = type_decls(&own_refs, &builtin_refs);
        let derived = derived_instances(&all_refs, &known);
        let mut go_cfg = config.clone();
        go_cfg.retain_fallback_bodies = false;
        go_cfg.compute_layouts = false;
        let mut staged: Vec<(String, String, Item)> = Vec::new();
        let stats = core_spec::stream_with_templates(
            &all_refs,
            lang,
            &existing_roots,
            &PrimitiveTable::target_64(),
            &go_cfg,
            &mut |def, stream_idx| {
                let sym_map = materialize::SymbolMap {
                    index: stream_idx,
                    lang: &known,
                    decls: &decls,
                    derived: &derived,
                };
                if let Some(entry) = materialize::materialize_one_def(def, &sym_map) {
                    staged.push(entry);
                }
            },
            templates,
        )
        .map_err(|err| error_to_unsupported(&err, &own_refs))?;
        (stats, staged)
    };

    let mut staged = staged;
    {
        let own_names: BTreeSet<&str> = modules
            .iter()
            .zip(is_own)
            .filter(|&(_, &own)| own)
            .map(|(m, _)| m.name.as_str())
            .collect();
        post_opt::simplify_staged(&mut staged, &own_names);
    }
    materialize::apply_staged_in_place(modules, staged);
    Ok(Some(stats))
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

fn error_to_unsupported(err: &SpecializeError, own: &[&Module]) -> Unsupported {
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
