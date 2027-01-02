//! Standard-library and official-package documentation generation, coverage
//! checks, and doctest execution (`flick doc --std`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::{Severity, codes};
use flick_core::doc::{self, DocComment, DocModuleInput};
use flick_core::iface::{Export, Interface};
use flick_core::project::{self, Compilation, Project};
use flick_core::source::{FileId, SourceMap};
use flick_core::types::{builtin_sources, builtins};

use super::super::doc_official::{LoadedOfficialDocs, load_official_source_docs};
use super::super::doc_run::{DocOrigin, check_doc_origins};
use super::super::{Checked, failure, write};
use super::{builtin_source_file, coverage_failure, package_of_module};
use crate::args::{DocArguments, DocFormat};
use crate::builtins as builtin_cache;
use crate::command::Outcome;
use crate::commands::run_flick::{self, PreparedTarget};
use crate::sources::FsHost;

pub(super) fn doc_std(options: &DocArguments, explicit: Option<&str>) -> Outcome {
    let host = FsHost::new();
    let mut project_sources = SourceMap::default();
    let project = match project::discover(
        &host,
        &mut project_sources,
        &host.cwd,
        explicit.map(Path::new),
    ) {
        Ok(project) => project,
        Err(diagnostic) => {
            return Outcome {
                sources: project_sources,
                diagnostics: vec![diagnostic],
            };
        }
    };
    let prepared = if options.check_examples {
        match run_flick::prepare_target(&host, project.as_ref(), options.target.as_deref()) {
            Ok(prepared) => Some(prepared),
            Err((sources, diagnostics)) => {
                return Outcome {
                    sources,
                    diagnostics,
                };
            }
        }
    } else {
        if let Err(diagnostic) = builtin_cache::prepare() {
            return Outcome {
                diagnostics: vec![diagnostic],
                ..Outcome::default()
            };
        }
        None
    };

    let mut sources: Vec<(String, String)> = builtin_sources()
        .iter()
        .map(|(name, text)| ((*name).to_owned(), (*text).to_owned()))
        .collect();
    let mut interfaces: Vec<Interface> = builtins().to_vec();
    let LoadedOfficialDocs {
        module_packages,
        libraries: extra_libraries,
    } = match load_official_source_docs(
        &host,
        project.as_ref(),
        explicit,
        &mut interfaces,
        &mut sources,
    ) {
        Ok(loaded) => loaded,
        Err(outcome) => return outcome,
    };

    if let Some(prepared) = prepared.as_ref()
        && let Some(outcome) = check_std_examples(
            host,
            project,
            prepared,
            &interfaces,
            &sources,
            &module_packages,
            extra_libraries,
            options.examples_cache.as_deref(),
        )
    {
        return outcome;
    }

    if options.check_coverage {
        let catalog = build_std_catalog(options, &interfaces, &sources, &module_packages);
        let filter: Vec<&str> = options
            .coverage_packages
            .iter()
            .map(String::as_str)
            .collect();
        let gaps = doc::check_coverage(&catalog, &filter);
        if !gaps.is_empty() {
            return coverage_failure(&gaps);
        }
    }

    match options.format {
        DocFormat::Markdown => write_std_docs(options, &interfaces, &sources, &module_packages),
        DocFormat::Json => write_std_json(options, &interfaces, &sources, &module_packages),
    }
}

#[allow(clippy::too_many_arguments)]
fn check_std_examples(
    host: FsHost,
    project: Option<Project>,
    prepared: &PreparedTarget,
    interfaces: &[Interface],
    sources: &[(String, String)],
    module_packages: &BTreeMap<String, String>,
    libraries: Vec<(String, PathBuf)>,
    cache_path: Option<&Path>,
) -> Option<Outcome> {
    let mut example_context = Checked {
        host,
        sources: SourceMap::default(),
        project,
        compilation: Compilation {
            libraries,
            ..Compilation::default()
        },
    };
    let mut builtin_files: BTreeMap<String, FileId> = BTreeMap::new();
    let mut top_cache: BTreeMap<String, BTreeMap<String, DocComment>> = BTreeMap::new();
    let mut member_cache: BTreeMap<String, BTreeMap<(String, String), DocComment>> =
        BTreeMap::new();
    let mut seen_owners: BTreeSet<(String, String)> = BTreeSet::new();
    let mut origins: Vec<DocOrigin> = Vec::new();

    for interface in interfaces.iter().filter(|i| !i.private) {
        let text = sources
            .iter()
            .find(|(name, _)| name == &interface.module)
            .map_or("", |(_, text)| text.as_str());
        if let Some(comment) = doc::located_module_comment(text) {
            let file = builtin_source_file(
                &mut example_context.sources,
                &mut builtin_files,
                module_packages,
                &interface.module,
                text,
            );
            origins.push(DocOrigin {
                owner: interface.module.clone(),
                file,
                expansion: None,
                comment,
            });
        }
        for export in interface.exports.iter().filter(|e| e.parent.is_none()) {
            let origin_mod = &export.entity.module;
            let origin_name = &export.entity.name;
            if !seen_owners.insert((origin_mod.clone(), origin_name.clone())) {
                continue;
            }
            let Some((_, source)) = sources.iter().find(|(name, _)| name == origin_mod) else {
                continue;
            };
            let docs = top_cache
                .entry(origin_mod.clone())
                .or_insert_with(|| doc::located_comments(source).into_iter().collect());
            if let Some(comment) = docs.get(origin_name).cloned() {
                let file = builtin_source_file(
                    &mut example_context.sources,
                    &mut builtin_files,
                    module_packages,
                    origin_mod,
                    source,
                );
                origins.push(DocOrigin {
                    owner: format!("{}.{}", interface.module, origin_name),
                    file,
                    expansion: None,
                    comment,
                });
            }
            let members = member_cache
                .entry(origin_mod.clone())
                .or_insert_with(|| doc::located_member_docs(source).into_iter().collect());
            for ((parent, member), comment) in members {
                if parent != origin_name {
                    continue;
                }
                let file = builtin_source_file(
                    &mut example_context.sources,
                    &mut builtin_files,
                    module_packages,
                    origin_mod,
                    source,
                );
                origins.push(DocOrigin {
                    owner: format!("{}.{}.{}", interface.module, parent, member),
                    file,
                    expansion: None,
                    comment: comment.clone(),
                });
            }
        }
    }

    let diagnostics = check_doc_origins(&mut example_context, prepared, &origins, cache_path);
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return Some(Outcome {
            sources: example_context.sources,
            diagnostics,
        });
    }
    None
}

fn std_export_url(
    options: &DocArguments,
    interfaces: &[Interface],
    sources: &[(String, String)],
    module_packages: &BTreeMap<String, String>,
    export: &Export,
) -> Option<String> {
    let base = options.source_base_url.as_ref()?;
    let (_, source) = sources
        .iter()
        .find(|(name, _)| name == &export.entity.module)?;
    let original = interfaces
        .iter()
        .find(|i| i.module == export.entity.module)?
        .exports
        .iter()
        .find(|e| e.entity == export.entity)?;
    let at = original.at?;
    let line = source
        .get(..at[0] as usize)?
        .bytes()
        .filter(|b| *b == b'\n')
        .count()
        + 1;
    let path = project::module_path(&export.entity.module)
        .to_string_lossy()
        .replace('\\', "/");
    let package = package_of_module(&export.entity.module, module_packages);
    Some(format!(
        "{}/packages/{package}/src/{path}#L{line}",
        base.trim_end_matches('/')
    ))
}

fn build_std_catalog(
    options: &DocArguments,
    interfaces: &[Interface],
    sources: &[(String, String)],
    module_packages: &BTreeMap<String, String>,
) -> doc::DocCatalog {
    let source_map: BTreeMap<&str, &str> = sources
        .iter()
        .map(|(name, text)| (name.as_str(), text.as_str()))
        .collect();
    let all_interfaces: Vec<&Interface> = interfaces.iter().collect();

    let inputs: Vec<DocModuleInput<'_>> = interfaces
        .iter()
        .filter(|i| !i.private)
        .map(|interface| {
            let package = package_of_module(&interface.module, module_packages);
            let source = source_map
                .get(interface.module.as_str())
                .copied()
                .unwrap_or("");
            let module_source_url = options.source_base_url.as_ref().map(|base| {
                let path = project::module_path(&interface.module)
                    .to_string_lossy()
                    .replace('\\', "/");
                format!(
                    "{}/packages/{package}/src/{path}",
                    base.trim_end_matches('/')
                )
            });
            DocModuleInput {
                interface,
                package,
                source,
                module_source_url,
            }
        })
        .collect();

    doc::catalog(
        &inputs,
        &all_interfaces,
        &|mod_name| source_map.get(mod_name).copied(),
        &|export| std_export_url(options, interfaces, sources, module_packages, export),
    )
}

fn write_std_json(
    options: &DocArguments,
    interfaces: &[Interface],
    sources: &[(String, String)],
    module_packages: &BTreeMap<String, String>,
) -> Outcome {
    let catalog = build_std_catalog(options, interfaces, sources, module_packages);
    let out = Path::new(&options.output.out_dir);
    let json = match serde_json::to_string_pretty(&catalog) {
        Ok(json) => json,
        Err(err) => {
            return failure(
                SourceMap::default(),
                codes::P013,
                format!("cannot serialize `api.json`: {err}"),
            );
        }
    };
    if let Err(err) = write(&out.join("api.json"), &json) {
        return failure(
            SourceMap::default(),
            codes::P013,
            format!("cannot write `api.json`: {err}"),
        );
    }
    Outcome::default()
}

fn write_std_docs(
    options: &DocArguments,
    interfaces: &[Interface],
    sources: &[(String, String)],
    module_packages: &BTreeMap<String, String>,
) -> Outcome {
    let out = Path::new(&options.output.out_dir);
    let mut index = String::from("# API\n\n");
    for interface in interfaces.iter().filter(|i| !i.private) {
        let text = sources
            .iter()
            .find(|(name, _)| name == &interface.module)
            .map_or("", |(_, text)| text.as_str());
        let page = doc::page_with_metadata(interface, text, &|export| {
            let Some((_, source)) = sources
                .iter()
                .find(|(name, _)| name == &export.entity.module)
            else {
                return (None, None);
            };
            let comment = doc::comments(source).remove(&export.entity.name);
            let link = std_export_url(options, interfaces, sources, module_packages, export);
            (comment, link)
        });
        let file = format!("{}.md", interface.module);
        if let Err(err) = write(&out.join(&file), &page) {
            return failure(
                SourceMap::default(),
                codes::P013,
                format!("cannot write `{file}`: {err}"),
            );
        }
        let _ = writeln!(index, "- [{}]({file})", interface.module);
    }
    if let Err(err) = write(&out.join("index.md"), &index) {
        return failure(
            SourceMap::default(),
            codes::P013,
            format!("cannot write index: {err}"),
        );
    }
    Outcome::default()
}
