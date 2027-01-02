//! Target generation consumes the reference program and explicit projections.

use super::{
    data::{BuildKind, Data},
    failure, launch, library, optimize, selected,
    spans::{self, Work},
};
use crate::codegen::{self, Known, Options, ReachedBuiltins, RuntimeLayout};
use flick_backend::{
    Artifact, ArtifactKind, BuildRequest, BuildResult, Diagnostic, InputRef, JavascriptSource,
    ModuleRole, Profile, StepOutput, ToolchainStep,
};
use flick_backend_support::{opt::eval::ReviewedPrimitives, reach, sourcemap};
use flick_ir::Module;
use std::collections::{BTreeSet, HashMap, HashSet};

/// The program's lang items, which count only in its built-in modules.
pub(super) fn known<'a>(request: &BuildRequest, data: &'a Data) -> Known<'a> {
    let sourced: Vec<_> = (request.modules.iter())
        .filter(|m| m.role != ModuleRole::Builtin)
        .map(|m| m.name.as_str())
        .collect();
    Known::of_program(&data.program.lang, &sourced)
}

pub(super) fn generate(
    request: &BuildRequest,
    data: &Data,
) -> Result<BuildResult, Vec<Diagnostic>> {
    let builtins: Vec<_> = request
        .modules
        .iter()
        .filter(|m| m.role == ModuleRole::Builtin)
        .map(|m| m.name.as_str())
        .collect();
    let lang = known(request, data);
    let (workers, direct) = optimize::exports(request, data);
    let builtin_names: Vec<_> = data
        .facts
        .iter()
        .filter(|(_, facts)| facts.builtin)
        .map(|(name, _)| name.as_str())
        .collect();
    let adapter_stubs =
        codegen::collect_adapter_stubs(&data.program.modules, &data.foreign, data.rt, data.bridge);
    let types = codegen::collect_type_decls(&data.program.modules);
    let sync_calls =
        codegen::collect_sync_calls(&data.program.modules, &data.foreign, data.rt, data.bridge);
    let options = Options {
        builtins: &builtin_names,
        paths: Some(&data.paths),
        packages: &data.packages,
        resolved: &data.foreign,
        typescript: data.typescript.then_some(&data.typed),
        release: request.target.profile == Profile::Release,
        workers: &workers,
        direct: &direct,
        labels: data.labels,
        rt: data.rt,
        effect_bridge: data.bridge,
        lang: &lang,
        adapter_stubs: Some(&adapter_stubs),
        types: Some(&types),
        sync_calls: Some(&sync_calls),
    };
    let own = |name: &str| {
        request
            .modules
            .iter()
            .any(|m| m.name == name && m.role == ModuleRole::Own)
    };
    let layout = RuntimeLayout::new(data.program.modules.iter().filter(|m| own(&m.name)));
    if data.kind == BuildKind::Library && !data.inspect {
        return library::generate(request, data, &options, &builtins, &own, &layout, &lang);
    }
    let mut artifacts = Vec::new();
    let mut pending: Vec<_> = request
        .entries
        .iter()
        .filter(|e| selected(request, &e.symbol.module))
        .filter_map(|e| e.runner.clone())
        .collect();
    let primitives = (request.target.profile == Profile::Release)
        .then(|| optimize::primitives(request, data, &lang));
    let optimized_own = emit_own_modules(
        request,
        data,
        &options,
        &own,
        &layout,
        &lang,
        primitives.as_ref(),
        &mut pending,
        &mut artifacts,
    )?;
    if data.inspect {
        return inspect_result(
            request,
            data,
            &builtins,
            &options,
            &lang,
            primitives.as_ref(),
            artifacts,
        );
    }
    artifacts.extend(emit_library(
        request,
        data,
        &builtins,
        &options,
        &lang,
        primitives.as_ref(),
        &own,
        &optimized_own,
        &pending,
    )?);
    finish_app_build(request, data, &options, artifacts)
}

fn finish_app_build(
    request: &BuildRequest,
    data: &Data,
    options: &Options<'_>,
    mut artifacts: Vec<Artifact>,
) -> Result<BuildResult, Vec<Diagnostic>> {
    artifacts.push(package_json(request, data.typescript));
    let steps = schema_aot_steps(request, data, options, &artifacts)?;
    let launches = launch::generate(request, data, options, &mut artifacts)?;
    Ok(BuildResult {
        artifacts,
        steps,
        runtime_dependencies: request.runtime_dependencies.clone(),
        launches,
        diagnostics: vec![],
    })
}

#[allow(clippy::too_many_arguments)]
fn emit_own_modules(
    request: &BuildRequest,
    data: &Data,
    options: &Options<'_>,
    own: &dyn Fn(&str) -> bool,
    layout: &RuntimeLayout,
    lang: &Known<'_>,
    primitives: Option<&ReviewedPrimitives>,
    pending: &mut Vec<String>,
    artifacts: &mut Vec<Artifact>,
) -> Result<HashMap<usize, Module>, Vec<Diagnostic>> {
    let mut optimized_own: HashMap<usize, Module> = HashMap::new();
    for (idx, module) in data.program.modules.iter().enumerate() {
        if !own(&module.name) || !selected(request, &module.name) {
            continue;
        }
        let optimized =
            primitives.map(|prims| optimize::module(request, data, module, lang, prims, None));
        let emitted = optimized.as_ref().unwrap_or(module);
        for (physical, output) in spans::timed(data.spans, Work::Print, || {
            codegen::js_parts(emitted, options, layout)
        }) {
            pending.extend(output.imports.iter().cloned());
            let facts = data.facts[&module.name]
                .files
                .iter()
                .find(|f| f.module == physical)
                .ok_or_else(|| failure("missing physical JavaScript file projection"))?;
            mapped(request, data, facts, &output, artifacts);
        }
        if let Some(opt_mod) = optimized {
            optimized_own.insert(idx, opt_mod);
        }
    }
    Ok(optimized_own)
}

fn inspect_result(
    request: &BuildRequest,
    data: &Data,
    builtins: &[&str],
    options: &Options<'_>,
    lang: &Known<'_>,
    primitives: Option<&ReviewedPrimitives>,
    mut artifacts: Vec<Artifact>,
) -> Result<BuildResult, Vec<Diagnostic>> {
    if artifacts.is_empty()
        && let Some(root) = request.module_root.as_deref()
        && builtins.contains(&root)
    {
        let single = vec![root.to_owned()];
        (artifacts, _) = emit_builtins(
            request,
            data,
            builtins,
            options,
            lang,
            primitives,
            None,
            single,
            &mut HashMap::new(),
        )?;
        let expected = options.path(root);
        artifacts.retain(|a| a.path == expected);
    }
    Ok(BuildResult {
        artifacts,
        steps: vec![],
        runtime_dependencies: vec![],
        launches: vec![],
        diagnostics: vec![],
    })
}

/// Items of built-in modules reachable from the program's own modules, entry
/// runners, re-exports, explicit exports, and optimizer-synthesized lang hooks (#1079).
fn reachable_builtin_items(
    request: &BuildRequest,
    data: &Data,
    lang: &Known<'_>,
    own: &dyn Fn(&str) -> bool,
    optimized_own: &HashMap<usize, Module>,
    seeds: &[reach::Key],
) -> ReachedBuiltins {
    let modules: Vec<&Module> = data
        .program
        .modules
        .iter()
        .enumerate()
        .map(|(i, m)| optimized_own.get(&i).unwrap_or(m))
        .collect();
    let runner_modules: HashSet<&str> = request
        .entries
        .iter()
        .filter(|e| selected(request, &e.symbol.module))
        .filter_map(|e| e.runner.as_deref())
        .collect();
    let is_root =
        |name: &str| (own(name) && selected(request, name)) || runner_modules.contains(name);
    codegen::reachable_builtin_items(&modules, &is_root, seeds, lang)
}

/// The library modules the program uses, or all of them with declarations.
#[allow(clippy::too_many_arguments)]
fn emit_library(
    request: &BuildRequest,
    data: &Data,
    builtins: &[&str],
    options: &Options<'_>,
    lang: &Known<'_>,
    primitives: Option<&ReviewedPrimitives>,
    own: &dyn Fn(&str) -> bool,
    optimized_own: &HashMap<usize, Module>,
    pending: &[String],
) -> Result<Vec<Artifact>, Vec<Diagnostic>> {
    if data.declarations {
        let all = builtins.iter().map(|m| (*m).to_owned()).collect();
        let none = &mut HashMap::new();
        let emitted = emit_builtins(
            request, data, builtins, options, lang, None, None, all, none,
        );
        return Ok(emitted?.0);
    }
    let mut seeds: Vec<reach::Key> = (request.exports.iter())
        .map(|e| (e.symbol.module.clone(), e.symbol.name.clone()))
        .collect();
    let mut done = HashMap::new();
    // The optimizer can make a library module call a function that was left out:
    // the modules that have more to keep then are emitted again.
    loop {
        let reached = reachable_builtin_items(request, data, lang, own, optimized_own, &seeds);
        let (artifacts, missing) = emit_builtins(
            request,
            data,
            builtins,
            options,
            lang,
            primitives,
            Some(&reached),
            pending.to_vec(),
            &mut done,
        )?;
        if missing.is_empty() {
            return Ok(artifacts);
        }
        seeds.extend(missing);
    }
}

/// A library module as it was emitted, with what it kept: its items and the
/// names other modules use.
struct Emitted {
    kept: (Vec<usize>, BTreeSet<String>),
    imports: Vec<String>,
    artifact: Artifact,
}

/// The library modules `pending` leads to, and the functions the optimizer calls
/// in them that `reached` does not have. A module that keeps what it did in
/// `done` is taken from there.
#[allow(clippy::too_many_arguments)]
fn emit_builtins(
    request: &BuildRequest,
    data: &Data,
    builtins: &[&str],
    options: &Options<'_>,
    lang: &Known<'_>,
    primitives: Option<&ReviewedPrimitives>,
    reached: Option<&ReachedBuiltins>,
    mut pending: Vec<String>,
    done: &mut HashMap<String, Emitted>,
) -> Result<(Vec<Artifact>, Vec<reach::Key>), Vec<Diagnostic>> {
    let mut artifacts = Vec::new();
    let mut missing = Vec::new();
    let mut written = HashSet::new();
    while let Some(name) = pending.pop() {
        if !builtins.contains(&name.as_str()) || !written.insert(name.clone()) {
            continue;
        }
        let (mod_idx, module): (usize, &Module) = data
            .program
            .modules
            .iter()
            .enumerate()
            .find(|(_, m)| m.name == name)
            .ok_or_else(|| failure("missing builtin IR"))?;
        let kept = reached.map_or_default(|r| r.of_module(mod_idx, module));
        if let Some(same) = done.get(&name).filter(|m| m.kept == kept) {
            pending.extend(same.imports.iter().cloned());
            artifacts.push((mod_idx, same.artifact.clone()));
            continue;
        }
        let pruned = reached.map(|_| Module {
            items: kept.0.iter().map(|&i| module.items[i].clone()).collect(),
            ..module.clone()
        });
        let candidate = pruned.as_ref().unwrap_or(module);
        let extra = reached.map(|r| &r.external_refs);
        let optimized =
            primitives.map(|prims| optimize::module(request, data, candidate, lang, prims, extra));
        let emitted = optimized.as_ref().unwrap_or(candidate);
        if let Some(reached) = reached {
            missing.extend(reached.missing(emitted));
        }
        let output = spans::timed(data.spans, Work::Print, || codegen::js(emitted, options));
        pending.extend(output.imports.iter().cloned());
        let artifact = artifact(options.path(&name), ArtifactKind::Source, output.code);
        artifacts.push((mod_idx, artifact.clone()));
        let imports = output.imports;
        done.insert(
            name,
            Emitted {
                kept,
                imports,
                artifact,
            },
        );
    }
    // in the order of the program, as an emission in units has them
    artifacts.sort_by_key(|(at, _)| *at);
    let artifacts = artifacts.into_iter().map(|(_, artifact)| artifact);
    Ok((artifacts.collect(), missing))
}

fn schema_aot_steps(
    request: &BuildRequest,
    data: &Data,
    options: &Options<'_>,
    artifacts: &[Artifact],
) -> Result<Vec<ToolchainStep>, Vec<Diagnostic>> {
    if !data.schema_aot {
        return Ok(vec![]);
    }
    let selected_entries: Vec<_> = request
        .entries
        .iter()
        .filter(|e| selected(request, &e.symbol.module))
        .collect();
    if selected_entries.is_empty() {
        return Ok(vec![]);
    }
    let Some(node) = request.toolchains.iter().find(|t| t.id == "node") else {
        return Err(failure(
            "`--schema-aot` requires the host tool `node` on PATH",
        ));
    };
    let inputs: Vec<InputRef> = artifacts
        .iter()
        .filter(|a| matches!(a.kind, ArtifactKind::Source | ArtifactKind::Metadata))
        .map(|a| InputRef::Artifact(a.id.clone()))
        .collect();
    let script = "import { writeSchemaAot } from \"@flick-lang/effect-ts\";\nawait writeSchemaAot(process.argv[1], process.argv[2]);\n";
    let mut steps = Vec::new();
    for entry in selected_entries {
        let facts = data
            .facts
            .get(&entry.symbol.module)
            .and_then(|f| f.entries.iter().find(|e| e.name == entry.name))
            .ok_or_else(|| failure("missing entry classification"))?;
        let module_path = options.path(&facts.module);
        let aot_file = if entry.name == "main" {
            "schemas.aot.js".to_owned()
        } else {
            format!("schemas.{}.aot.js", entry.name)
        };
        steps.push(ToolchainStep {
            id: format!("schema-aot:{}", entry.name),
            dependencies: vec![],
            toolchain: node.clone(),
            arguments: vec![
                "--input-type=module".into(),
                "-e".into(),
                script.into(),
                module_path,
                aot_file.clone(),
            ],
            environment: vec![],
            inputs: inputs.clone(),
            outputs: vec![StepOutput {
                id: format!("schema-aot-out:{}", entry.name),
                path: aot_file,
                kind: ArtifactKind::Source,
            }],
        });
    }
    Ok(steps)
}

pub(super) fn artifact(path: String, kind: ArtifactKind, text: String) -> Artifact {
    Artifact {
        id: format!("js:{path}"),
        path,
        kind,
        bytes: text.into_bytes(),
    }
}

pub(super) fn mapped(
    request: &BuildRequest,
    data: &Data,
    facts: &flick_backend::JavascriptFile,
    output: &codegen::Output,
    artifacts: &mut Vec<Artifact>,
) {
    mapped_with_path(request, data, facts, &facts.output, output, artifacts);
}

/// How the source map of the file at `output` names `source`.
fn source_from(output: &str, source: &JavascriptSource) -> String {
    match source {
        JavascriptSource::Named(name) => name.clone(),
        JavascriptSource::FromOutput(path) => {
            let path = codegen::relative(output, path);
            match path.strip_prefix("./") {
                Some(up) if up.starts_with("../") => up.to_owned(),
                _ => path,
            }
        }
    }
}

pub(super) fn mapped_with_path(
    request: &BuildRequest,
    data: &Data,
    facts: &flick_backend::JavascriptFile,
    file: &str,
    output: &codegen::Output,
    artifacts: &mut Vec<Artifact>,
) {
    let base = file.rsplit('/').next().unwrap_or(file);
    let source_path =
        |id: flick_ir::FileId| source_from(&facts.output, &data.source_paths[id.index() as usize]);
    let position = |span: flick_ir::Span| {
        let source = &request.sources[span.file.index() as usize];
        let text = &data.sources[span.file.index() as usize];
        let line = source
            .line_starts
            .partition_point(|&start| start <= span.start)
            .saturating_sub(1);
        let start = source.line_starts[line] as usize;
        (
            u32::try_from(line).expect("source line count"),
            text[start..span.start as usize].encode_utf16().count(),
        )
    };
    let map = spans::timed(data.spans, Work::Map, || {
        sourcemap::source_map(base, &output.mappings, &source_path, &position)
    });
    artifacts.push(artifact(
        file.to_owned(),
        ArtifactKind::Source,
        format!("{}//# sourceMappingURL={base}.map\n", output.code),
    ));
    artifacts.push(artifact(
        format!("{file}.map"),
        ArtifactKind::SourceMap,
        map,
    ));
}

pub(super) fn package_json(request: &BuildRequest, typescript: bool) -> Artifact {
    let ext = if typescript { "ts" } else { "js" };
    let runners: Vec<_> = request
        .entries
        .iter()
        .map(|e| format!("\"./flick-{}.{ext}\"", e.name))
        .collect();
    let side_effects = if runners.is_empty() {
        "false".into()
    } else {
        format!("[{}]", runners.join(", "))
    };
    artifact(
        "package.json".into(),
        ArtifactKind::Metadata,
        format!("{{ \"type\": \"module\", \"sideEffects\": {side_effects} }}\n"),
    )
}

#[cfg(test)]
mod tests {
    use super::{JavascriptSource, source_from};

    #[test]
    fn a_source_map_names_a_source_from_its_own_directory() {
        for (output, path, expected) in [
            ("Main.js", "../src/Main.fl", "../src/Main.fl"),
            ("App/A/Main.js", "../src/Main.fl", "../../../src/Main.fl"),
            ("App/Main.js", "App/Main.fl", "./Main.fl"),
            ("App/Main.js", "Lib/Main.fl", "../Lib/Main.fl"),
        ] {
            let source = JavascriptSource::FromOutput(path.into());
            assert_eq!(source_from(output, &source), expected, "{output}: {path}");
        }
        let named = JavascriptSource::Named("file:///Main.fl".into());
        assert_eq!(source_from("App/Main.js", &named), "file:///Main.fl");
    }
}
