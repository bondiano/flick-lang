//! Public API Markdown/JSON generation, coverage verification, and
//! package-context documentation examples.
#[path = "doc_std.rs"]
mod doc_std;

use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::Path;
use std::sync::Arc;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::doc::{self, DocComment, DocModuleInput};
use flick_core::iface::{Export, Interface};
use flick_core::implicit_packages::moved_to;
use flick_core::plugin::expansion::Expansion;
use flick_core::project;
use flick_core::source::{FileId, SourceMap, Span};
use flick_core::types::{builtin_sources, builtins, implicit_package_of};

use super::doc_run::{DocOrigin, check_doc_origins};
use super::{Checked, compile_with_extra, failure, write};
use crate::args::{DocArguments, DocFormat};
use crate::command::Outcome;
use crate::commands::check::select;
use crate::commands::run_flick::{self, PreparedTarget};
use crate::sources::FsHost;

pub fn doc(options: &DocArguments, explicit: Option<&str>) -> Outcome {
    if options.std {
        return doc_std::doc_std(options, explicit);
    }
    let (mut checked, prepared) = match prepare_project_doc(options, explicit) {
        Ok(pair) => pair,
        Err(outcome) => return outcome,
    };

    if let Some(prepared) = prepared.as_ref() {
        let diagnostics =
            check_project_examples(&mut checked, prepared, options.examples_cache.as_deref());
        if diagnostics.iter().any(|d| d.severity == Severity::Error) {
            return Outcome {
                sources: checked.sources,
                diagnostics,
            };
        }
    }

    if options.check_coverage
        && let Some(outcome) = check_project_coverage(&checked, options)
    {
        return outcome;
    }

    match options.format {
        DocFormat::Markdown => write_project_docs(checked, options),
        DocFormat::Json => write_project_json(checked, options),
    }
}

fn prepare_project_doc(
    options: &DocArguments,
    explicit: Option<&str>,
) -> Result<(Checked, Option<PreparedTarget>), Outcome> {
    if !options.check_examples {
        let checked = compile_with_extra(explicit, &[], &[], None, true)?;
        return Ok((checked, None));
    }
    let host = FsHost::new();
    let mut sources = SourceMap::default();
    let (project, _) = select(&host, &mut sources, explicit, &[]).map_err(|d| Outcome {
        sources,
        diagnostics: vec![d],
    })?;
    let prepared = run_flick::prepare_target(&host, project.as_ref(), options.target.as_deref())
        .map_err(|(err_sources, diagnostics)| Outcome {
            sources: err_sources,
            diagnostics,
        })?;
    let override_cfg = super::target_override(
        &prepared.backend,
        &prepared.choice,
        prepared.target_overridden,
        &prepared.options,
        prepared.stages_by_class,
        false,
        Vec::new(),
    );
    let checked = compile_with_extra(explicit, &[], &[], Some(&override_cfg), true)?;
    Ok((checked, Some(prepared)))
}

fn build_project_catalog(checked: &Checked, options: &DocArguments) -> doc::DocCatalog {
    let builtins_list = builtins();
    let builtin_src = builtin_sources();
    let root = checked
        .project
        .as_ref()
        .map_or(checked.host.cwd.as_path(), |p| p.root.as_path());
    let pkg_name = checked
        .project
        .as_ref()
        .and_then(|p| p.config.package.as_ref().map(|pkg| pkg.name.as_str()))
        .unwrap_or("project");

    let mut all_interfaces: Vec<&Interface> = builtins_list.iter().collect();
    for m in &checked.compilation.modules {
        if !m.test {
            all_interfaces.push(&m.interface);
        }
    }

    let inputs: Vec<DocModuleInput<'_>> = checked
        .compilation
        .modules
        .iter()
        .filter(|m| !m.test && !m.interface.private)
        .map(|module| {
            let text = module.expansion.as_ref().map_or_else(
                || checked.sources.get(module.file).text.as_str(),
                |e| e.text.as_str(),
            );
            let module_source_url = options.source_base_url.as_ref().and_then(|base| {
                let relative = module.path.strip_prefix(root).ok()?;
                let path = relative
                    .to_string_lossy()
                    .replace('\\', "/")
                    .replace(' ', "%20");
                Some(format!("{}/{path}", base.trim_end_matches('/')))
            });
            DocModuleInput {
                interface: &module.interface,
                package: pkg_name,
                source: text,
                module_source_url,
            }
        })
        .collect();

    doc::catalog(
        &inputs,
        &all_interfaces,
        &|mod_name| {
            if let Some(m) = checked
                .compilation
                .modules
                .iter()
                .find(|m| m.name == mod_name)
            {
                return Some(m.expansion.as_ref().map_or_else(
                    || checked.sources.get(m.file).text.as_str(),
                    |e| e.text.as_str(),
                ));
            }
            builtin_src
                .iter()
                .find(|(name, _)| *name == mod_name)
                .map(|(_, text)| *text)
        },
        &|export| project_export_url(checked, options, root, export),
    )
}

fn project_export_url(
    checked: &Checked,
    options: &DocArguments,
    root: &Path,
    export: &Export,
) -> Option<String> {
    let base = options.source_base_url.as_ref()?;
    let origin = checked
        .compilation
        .modules
        .iter()
        .find(|m| m.name == export.entity.module)?;
    let relative = origin.path.strip_prefix(root).ok()?;
    let original = origin
        .interface
        .exports
        .iter()
        .find(|e| e.entity == export.entity)?;
    let at = original.at?;
    let source = checked.sources.get(origin.file);
    let span = Span::new(origin.file, at[0], at[1]);
    let span = origin.expansion.as_ref().map_or(span, |e| e.place(span));
    let line = source.line_col(span.start).0 + 1;
    let path = relative
        .to_string_lossy()
        .replace('\\', "/")
        .replace(' ', "%20");
    Some(format!("{}/{path}#L{line}", base.trim_end_matches('/')))
}

fn check_project_coverage(checked: &Checked, options: &DocArguments) -> Option<Outcome> {
    let catalog = build_project_catalog(checked, options);
    let filter: Vec<&str> = options
        .coverage_packages
        .iter()
        .map(String::as_str)
        .collect();
    let gaps = doc::check_coverage(&catalog, &filter);
    if gaps.is_empty() {
        return None;
    }
    Some(coverage_failure(&gaps))
}

fn write_project_json(checked: Checked, options: &DocArguments) -> Outcome {
    let catalog = build_project_catalog(&checked, options);
    let out = checked.host.cwd.join(&options.output.out_dir);
    let json = match serde_json::to_string_pretty(&catalog) {
        Ok(json) => json,
        Err(err) => {
            return failure(
                checked.sources,
                codes::P013,
                format!("cannot serialize `api.json`: {err}"),
            );
        }
    };
    if let Err(err) = write(&out.join("api.json"), &json) {
        return failure(
            checked.sources,
            codes::P013,
            format!("cannot write `api.json`: {err}"),
        );
    }
    Outcome::default()
}

fn write_project_docs(checked: Checked, options: &DocArguments) -> Outcome {
    let out = checked.host.cwd.join(&options.output.out_dir);
    let root = checked
        .project
        .as_ref()
        .map_or(checked.host.cwd.as_path(), |p| p.root.as_path());
    let mut index = String::from("# API\n\n");
    for module in checked
        .compilation
        .modules
        .iter()
        .filter(|m| !m.test && !m.interface.private)
    {
        // the expanded text has the documentation of generated declarations
        let text =
            (module.expansion.as_ref()).map_or(&checked.sources.get(module.file).text, |e| &e.text);
        let page = doc::page_with_metadata(&module.interface, text, &|export| {
            let origin = checked
                .compilation
                .modules
                .iter()
                .find(|m| m.name == export.entity.module);
            let Some(origin) = origin else {
                let comment = builtin_sources()
                    .iter()
                    .find(|(name, _)| *name == export.entity.module)
                    .and_then(|(_, text)| doc::comments(text).remove(&export.entity.name));
                // The caller's project root is not the builtin package's repository.
                return (comment, None);
            };
            let source = checked.sources.get(origin.file);
            let expanded = origin
                .expansion
                .as_ref()
                .map_or(source.text.as_str(), |e| e.text.as_str());
            let comment = doc::comments(expanded).remove(&export.entity.name);
            let link = project_export_url(&checked, options, root, export);
            (comment, link)
        });
        let file = format!("{}.md", module.name);
        if let Err(err) = write(&out.join(&file), &page) {
            return failure(
                checked.sources,
                codes::P013,
                format!("cannot write `{file}`: {err}"),
            );
        }
        let _ = writeln!(index, "- [{}]({file})", module.name);
    }
    if let Err(err) = write(&out.join("index.md"), &index) {
        return failure(
            checked.sources,
            codes::P013,
            format!("cannot write `index.md`: {err}"),
        );
    }
    Outcome::default()
}

fn package_of_module<'a>(
    module_name: &str,
    module_packages: &'a BTreeMap<String, String>,
) -> &'a str {
    if let Some(pkg) = module_packages.get(module_name) {
        return pkg.as_str();
    }
    implicit_package_of(module_name)
        .or_else(|| moved_to(module_name))
        .unwrap_or("core")
}

fn builtin_source_file(
    sources: &mut SourceMap,
    cache: &mut BTreeMap<String, FileId>,
    module_packages: &BTreeMap<String, String>,
    module_name: &str,
    text: &str,
) -> FileId {
    if let Some(&id) = cache.get(module_name) {
        return id;
    }
    let rel = project::module_path(module_name)
        .to_string_lossy()
        .replace('\\', "/");
    let package = package_of_module(module_name, module_packages);
    let display = format!("packages/{package}/src/{rel}");
    let id = sources.add(display, text);
    cache.insert(module_name.to_owned(), id);
    id
}

fn collect_project_origins(checked: &mut Checked) -> Vec<DocOrigin> {
    let mut origins: Vec<DocOrigin> = Vec::new();
    let mut builtin_files: BTreeMap<String, FileId> = BTreeMap::new();
    let empty_pkgs = BTreeMap::new();
    let builtins = builtin_sources();
    let mut module_comments_cache: BTreeMap<usize, BTreeMap<String, DocComment>> = BTreeMap::new();

    for module in &checked.compilation.modules {
        if module.test || module.interface.private {
            continue;
        }
        let text = module.expansion.as_ref().map_or_else(
            || checked.sources.get(module.file).text.as_str(),
            |e| e.text.as_str(),
        );
        if let Some(comment) = doc::located_module_comment(text) {
            origins.push(DocOrigin {
                owner: module.name.clone(),
                file: module.file,
                expansion: module.expansion.as_ref().map(Arc::clone),
                comment,
            });
        }
        let exports: Vec<(String, String)> = module
            .interface
            .exports
            .iter()
            .filter(|e| e.parent.is_none())
            .map(|e| (e.entity.module.clone(), e.entity.name.clone()))
            .collect();
        let owner_module = module.name.clone();
        for (entity_module, entity_name) in exports {
            if let Some(origin_idx) = checked
                .compilation
                .modules
                .iter()
                .position(|m| m.name == entity_module)
            {
                let origin_file = checked.compilation.modules[origin_idx].file;
                let origin_expansion = checked.compilation.modules[origin_idx]
                    .expansion
                    .as_ref()
                    .map(Arc::clone);
                let comments = module_comments_cache.entry(origin_idx).or_insert_with(|| {
                    let origin_mod = &checked.compilation.modules[origin_idx];
                    let text = origin_mod.expansion.as_ref().map_or_else(
                        || checked.sources.get(origin_mod.file).text.as_str(),
                        |e| e.text.as_str(),
                    );
                    doc::located_comments(text).into_iter().collect()
                });
                if let Some(comment) = comments.get(&entity_name).cloned() {
                    origins.push(DocOrigin {
                        owner: format!("{owner_module}.{entity_name}"),
                        file: origin_file,
                        expansion: origin_expansion,
                        comment,
                    });
                }
            } else if let Some((_, text)) = builtins.iter().find(|(name, _)| *name == entity_module)
                && let Some(comment) = doc::located_comments(text).remove(&entity_name)
            {
                let file = builtin_source_file(
                    &mut checked.sources,
                    &mut builtin_files,
                    &empty_pkgs,
                    &entity_module,
                    text,
                );
                origins.push(DocOrigin {
                    owner: format!("{owner_module}.{entity_name}"),
                    file,
                    expansion: None::<Arc<Expansion>>,
                    comment,
                });
            }
        }
    }
    origins
}

fn check_project_examples(
    checked: &mut Checked,
    prepared: &PreparedTarget,
    cache_path: Option<&Path>,
) -> Vec<Diagnostic> {
    let origins = collect_project_origins(checked);
    check_doc_origins(checked, prepared, &origins, cache_path)
}

fn coverage_failure(gaps: &[doc::CoverageGap]) -> Outcome {
    let total = gaps.len();
    let preview: Vec<String> = gaps.iter().take(40).map(ToString::to_string).collect();
    let suffix = if total > 40 {
        format!("\n... and {} more undocumented item(s)", total - 40)
    } else {
        String::new()
    };
    failure(
        SourceMap::default(),
        codes::P062,
        format!(
            "documentation coverage failed with {total} undocumented public item(s):\n{}{suffix}",
            preview.join("\n")
        ),
    )
}
