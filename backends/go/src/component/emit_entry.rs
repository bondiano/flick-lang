//! Per-module release optimization, whole-program specialization, and `inspect`
//! entry helpers for [`super::emit`].

use std::collections::{BTreeMap, HashSet};

use flick_backend::{
    Artifact, ArtifactKind, BuildRequest, BuildResult, Diagnostic, ModuleRole, Profile,
};
use flick_backend_support::Known;
use flick_backend_support::opt::ModuleInlineStats;
use flick_backend_support::reach::{self, Key};
use flick_ir::Module;

use super::data::{Command, Data};
use super::emit::diagnostic;
use super::{failure, optimize};
use crate::codegen::{self, Input, Output, Unsupported};
use crate::specialize::{self, SpecializeConfig};

pub(super) fn split_module_refs<'a>(
    modules: &'a [Module],
    is_own: &[bool],
) -> (Vec<&'a Module>, Vec<&'a Module>) {
    let mut own = Vec::new();
    let mut builtins = Vec::new();
    for (m, &own_flag) in modules.iter().zip(is_own) {
        if own_flag {
            own.push(m);
        } else {
            builtins.push(m);
        }
    }
    (own, builtins)
}

pub(super) fn inspect_module_output(
    request: &BuildRequest,
    data: &mut Data,
    is_own: &[bool],
    paths: &BTreeMap<String, String>,
) -> Result<BuildResult, Vec<Diagnostic>> {
    let module = data
        .inspect_module
        .clone()
        .or_else(|| request.module_root.clone())
        .ok_or_else(|| failure("P012", "inspect requires a module name"))?;
    let output = if request.target.profile == Profile::Release {
        let config = SpecializeConfig::default();
        let roots = {
            let (own, builtins) = split_module_refs(&data.program.modules, is_own);
            specialize::inspect_roots(&own, &builtins, &module)
        };
        let stats = specialize::specialize_in_place_with_templates(
            &mut data.program.modules,
            is_own,
            &data.program.lang,
            &roots,
            &config,
            Some(&data.templates),
        )
        .map_err(|u| vec![diagnostic(u)])?;
        let lang = Known::of(&data.program.lang);
        let lines: Vec<&[u32]> = data.lines.iter().map(Vec::as_slice).collect();
        let sources: Vec<&str> = data.sources.iter().map(String::as_str).collect();
        let (own, builtins) = split_module_refs(&data.program.modules, is_own);
        let out = codegen::go_module_release(
            &Input {
                own: &own,
                builtins: &builtins,
                entry: "",
                suites: &[],
                test: false,
                paths,
                lines: &lines,
                sources: &sources,
                foreign: &data.foreign,
                bindings: &data.bindings,
                lang: &lang,
            },
            &module,
        );
        if let Some(st) = stats {
            specialize::finish_report(&out, st, &config, &own, &roots)
                .map_err(|u| vec![diagnostic(u)])?;
        }
        out
    } else {
        let lang = Known::of(&data.program.lang);
        let lines: Vec<&[u32]> = data.lines.iter().map(Vec::as_slice).collect();
        let sources: Vec<&str> = data.sources.iter().map(String::as_str).collect();
        let (own, builtins) = split_module_refs(&data.program.modules, is_own);
        codegen::go_module(
            &Input {
                own: &own,
                builtins: &builtins,
                entry: "",
                suites: &[],
                test: false,
                paths,
                lines: &lines,
                sources: &sources,
                foreign: &data.foreign,
                bindings: &data.bindings,
                lang: &lang,
            },
            &module,
        )
    };
    if !output.diagnostics.is_empty() {
        return Err(output.diagnostics.into_iter().map(diagnostic).collect());
    }
    Ok(BuildResult {
        artifacts: output
            .files
            .into_iter()
            .map(|(path, contents)| Artifact {
                id: format!("go:inspect/{path}"),
                path,
                kind: ArtifactKind::Source,
                bytes: contents.into_bytes(),
            })
            .collect(),
        steps: vec![],
        runtime_dependencies: vec![],
        launches: vec![],
        diagnostics: vec![],
    })
}

/// The modules of which a program from `roots` has a part. The optimizer makes
/// code name only what it named, so no other module can come to have one.
fn reached_modules(modules: &[Module], roots: &[Key]) -> HashSet<usize> {
    let modules: Vec<&Module> = modules.iter().collect();
    let prefixes =
        (modules.iter()).flat_map(|m| m.initialization.prefixes.iter().map(move |p| (m, p)));
    let initialized = prefixes.flat_map(|(m, prefix)| {
        (prefix.bindings.iter()).map(|name| (m.name.clone(), name.clone()))
    });
    let roots: Vec<Key> = roots.iter().cloned().chain(initialized).collect();
    let (reached, _) = reach::reachable(&modules, &reach::index(&modules), &roots);
    reached.into_iter().map(|(module, _)| module).collect()
}

/// Keeps the modules the program may have, and in a release build optimizes
/// its own: all, or those it has a part of from `roots`.
pub(super) fn prepare_modules_in_place(
    request: &BuildRequest,
    data: &mut Data,
    roots: Option<&[Key]>,
) -> (Vec<bool>, BTreeMap<String, ModuleInlineStats>) {
    let roles: BTreeMap<&str, ModuleRole> = request
        .modules
        .iter()
        .map(|i| (i.name.as_str(), i.role))
        .collect();
    data.program.modules.retain(|m| {
        matches!(
            roles.get(m.name.as_str()),
            Some(ModuleRole::Own | ModuleRole::Builtin)
        )
    });
    let is_own: Vec<bool> = data
        .program
        .modules
        .iter()
        .map(|m| roles.get(m.name.as_str()) == Some(&ModuleRole::Own))
        .collect();
    if request.target.profile != Profile::Release {
        return (is_own, BTreeMap::new());
    }
    let mut inline_stats = BTreeMap::new();
    let optimized_own: Vec<(usize, Module)> = {
        let lang = Known::of(&data.program.lang);
        let opt_index = optimize::OptimizeIndex::new(request, data);
        let (raw_own, builtins) = split_module_refs(&data.program.modules, &is_own);
        let prims = optimize::primitives(data, &opt_index, &lang);
        let cost = codegen::GoInlineCost::new(&lang, &raw_own, &builtins, &data.bindings);
        let reached = roots.map(|roots| reached_modules(&data.program.modules, roots));
        data.program
            .modules
            .iter()
            .enumerate()
            .zip(&is_own)
            .filter_map(|((idx, m), &own)| {
                if !own
                    || reached
                        .as_ref()
                        .is_some_and(|reached| !reached.contains(&idx))
                {
                    return None;
                }
                let (opt_mod, stats) =
                    optimize::module(request, &opt_index, m, &lang, &prims, &cost);
                inline_stats.insert(opt_mod.name.clone(), stats);
                Some((idx, opt_mod))
            })
            .collect()
    };
    for (idx, opt_mod) in optimized_own {
        data.program.modules[idx] = opt_mod;
    }
    (is_own, inline_stats)
}

pub(super) fn emit_program_entry(
    request: &BuildRequest,
    data: &mut Data,
    (is_own, inline_stats, in_place_release): (&[bool], &BTreeMap<String, ModuleInlineStats>, bool),
    paths: &BTreeMap<String, String>,
    (entry, suites): (&str, &[String]),
    unsupported: &mut Vec<Unsupported>,
) -> Option<Output> {
    if in_place_release {
        return emit_in_place_release(
            data,
            (is_own, inline_stats),
            paths,
            (entry, suites),
            unsupported,
        );
    }
    emit_shared_entry(
        request,
        data,
        (is_own, inline_stats),
        paths,
        (entry, suites),
        unsupported,
    )
}

fn emit_in_place_release(
    data: &mut Data,
    (is_own, inline_stats): (&[bool], &BTreeMap<String, ModuleInlineStats>),
    paths: &BTreeMap<String, String>,
    (entry, suites): (&str, &[String]),
    unsupported: &mut Vec<Unsupported>,
) -> Option<Output> {
    let is_test = data.command == Command::Test;
    let config = SpecializeConfig::default();
    let roots = specialize::entry_roots(entry, suites, is_test);
    let stats = match specialize::specialize_in_place_with_templates(
        &mut data.program.modules,
        is_own,
        &data.program.lang,
        &roots,
        &config,
        Some(&data.templates),
    ) {
        Ok(s) => s,
        Err(u) => {
            unsupported.push(u);
            return None;
        }
    };
    let out = {
        let lang = Known::of(&data.program.lang);
        let lines: Vec<&[u32]> = data.lines.iter().map(Vec::as_slice).collect();
        let sources: Vec<&str> = data.sources.iter().map(String::as_str).collect();
        let (own, builtins) = split_module_refs(&data.program.modules, is_own);
        let out = codegen::go_release(&Input {
            own: &own,
            builtins: &builtins,
            entry,
            suites,
            test: is_test,
            paths,
            lines: &lines,
            sources: &sources,
            foreign: &data.foreign,
            bindings: &data.bindings,
            lang: &lang,
        });
        if let Some(st) = stats
            && let Err(u) = specialize::finish_report(&out, st, &config, &own, &roots)
        {
            unsupported.push(u);
        }
        check_inline_size_report(&out, &own, inline_stats);
        out
    };
    // Release decoded IR and source buffers before assembling runtime artifacts
    // and lifting `BuildResult` across the WASM component boundary.
    data.program.modules = Vec::new();
    data.program.files = Vec::new();
    data.lines = Vec::new();
    data.sources = Vec::new();
    data.facts.clear();
    data.foreign.clear();
    unsupported.extend(out.diagnostics.iter().cloned());
    Some(out)
}

fn emit_shared_entry(
    request: &BuildRequest,
    data: &Data,
    (is_own, inline_stats): (&[bool], &BTreeMap<String, ModuleInlineStats>),
    paths: &BTreeMap<String, String>,
    (entry, suites): (&str, &[String]),
    unsupported: &mut Vec<Unsupported>,
) -> Option<Output> {
    let is_test = data.command == Command::Test;
    let config = SpecializeConfig::default();
    let roots = specialize::entry_roots(entry, suites, is_test);
    let lang = Known::of(&data.program.lang);
    let lines: Vec<&[u32]> = data.lines.iter().map(Vec::as_slice).collect();
    let sources: Vec<&str> = data.sources.iter().map(String::as_str).collect();
    let (own, builtins) = split_module_refs(&data.program.modules, is_own);
    let output = if request.target.profile == Profile::Release {
        let spec = match specialize::specialize_program_with_templates(
            &own,
            &builtins,
            &data.program.lang,
            &roots,
            &config,
            Some(&data.templates),
        ) {
            Ok(s) => s,
            Err(u) => {
                unsupported.push(u);
                return None;
            }
        };
        let spec_own: Vec<&Module>;
        let spec_builtins: Vec<&Module>;
        let (emit_own, emit_builtins) = match &spec {
            Some(s) => {
                spec_own = s.own.iter().collect();
                spec_builtins = s.builtins.iter().collect();
                (&spec_own[..], &spec_builtins[..])
            }
            None => (&own[..], &builtins[..]),
        };
        let out = codegen::go_release(&Input {
            own: emit_own,
            builtins: emit_builtins,
            entry,
            suites,
            test: is_test,
            paths,
            lines: &lines,
            sources: &sources,
            foreign: &data.foreign,
            bindings: &data.bindings,
            lang: &lang,
        });
        if let Some(s) = spec
            && let Err(u) = specialize::finish_report(&out, s.stats, &config, &own, &roots)
        {
            unsupported.push(u);
        }
        out
    } else {
        codegen::go(&Input {
            own: &own,
            builtins: &builtins,
            entry,
            suites,
            test: is_test,
            paths,
            lines: &lines,
            sources: &sources,
            foreign: &data.foreign,
            bindings: &data.bindings,
            lang: &lang,
        })
    };
    check_inline_size_report(&output, &own, inline_stats);
    unsupported.extend(output.diagnostics.iter().cloned());
    Some(output)
}

pub(super) fn emit_library_sources(
    request: &BuildRequest,
    data: &mut Data,
    (is_own, inline_stats): (&[bool], &BTreeMap<String, ModuleInlineStats>),
    paths: &BTreeMap<String, String>,
    unsupported: &mut Vec<Unsupported>,
) -> Option<Output> {
    if request.target.profile == Profile::Release {
        let config = SpecializeConfig::default();
        let roots = {
            let (own, _) = split_module_refs(&data.program.modules, is_own);
            specialize::own_roots(&own)
        };
        let stats = match specialize::specialize_in_place_with_templates(
            &mut data.program.modules,
            is_own,
            &data.program.lang,
            &roots,
            &config,
            Some(&data.templates),
        ) {
            Ok(s) => s,
            Err(u) => {
                unsupported.push(u);
                return None;
            }
        };
        let out = {
            let lang = Known::of(&data.program.lang);
            let lines: Vec<&[u32]> = data.lines.iter().map(Vec::as_slice).collect();
            let sources: Vec<&str> = data.sources.iter().map(String::as_str).collect();
            let (own, builtins) = split_module_refs(&data.program.modules, is_own);
            let out = codegen::go_sources_release(&Input {
                own: &own,
                builtins: &builtins,
                entry: "",
                suites: &[],
                test: false,
                paths,
                lines: &lines,
                sources: &sources,
                foreign: &data.foreign,
                bindings: &data.bindings,
                lang: &lang,
            });
            if let Some(st) = stats
                && let Err(u) = specialize::finish_report(&out, st, &config, &own, &roots)
            {
                unsupported.push(u);
            }
            check_inline_size_report(&out, &own, inline_stats);
            out
        };
        data.program.modules = Vec::new();
        data.program.files = Vec::new();
        data.lines = Vec::new();
        data.sources = Vec::new();
        data.facts.clear();
        data.foreign.clear();
        unsupported.extend(out.diagnostics.iter().cloned());
        Some(out)
    } else {
        let lang = Known::of(&data.program.lang);
        let lines: Vec<&[u32]> = data.lines.iter().map(Vec::as_slice).collect();
        let sources: Vec<&str> = data.sources.iter().map(String::as_str).collect();
        let (own, builtins) = split_module_refs(&data.program.modules, is_own);
        let out = codegen::go_sources(&Input {
            own: &own,
            builtins: &builtins,
            entry: "",
            suites: &[],
            test: false,
            paths,
            lines: &lines,
            sources: &sources,
            foreign: &data.foreign,
            bindings: &data.bindings,
            lang: &lang,
        });
        check_inline_size_report(&out, &own, inline_stats);
        unsupported.extend(out.diagnostics.iter().cloned());
        Some(out)
    }
}

fn check_inline_size_report(
    output: &Output,
    own: &[&Module],
    inline_stats: &BTreeMap<String, ModuleInlineStats>,
) {
    let size_report = codegen::ModuleSizeReport::from_output(output, own, inline_stats);
    debug_assert!(
        size_report.modules.iter().all(|m| {
            m.inline_stats
                .is_none_or(|s| s.inline_node_growth <= s.max_module_growth)
        }),
        "module inline growth exceeded configured budget: {size_report:?}"
    );
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use flick_ir::{Initialization, Prefix};

    use super::super::session::tests::{global_expr, int_lit, sample_module, value_item};
    use super::reached_modules;

    #[test]
    fn a_module_counts_when_the_program_or_its_start_reaches_it() {
        let started = Initialization {
            prefixes: vec![Prefix {
                before: 0,
                bindings: vec!["ready".into()],
            }],
        };
        let mut modules = [
            sample_module("Main", vec![value_item("main", global_expr("Near", "one"))]),
            sample_module("Near", vec![value_item("one", global_expr("Far", "two"))]),
            sample_module("Far", vec![value_item("two", int_lit(2))]),
            sample_module(
                "Other",
                vec![value_item("three", global_expr("Far", "two"))],
            ),
            sample_module("Started", vec![value_item("ready", int_lit(3))]),
        ];
        modules[4].initialization = started;
        let reached = reached_modules(&modules, &[("Main".into(), "main".into())]);
        assert_eq!(reached, HashSet::from([0, 1, 2, 4]));
    }
}
