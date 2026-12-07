//! Target generation consumes the reference program and explicit projections.

use super::{
    data::{BuildKind, Data},
    failure, launch, library, optimize, selected,
};
use crate::codegen::{self, Known, Options, RuntimeLayout};
use flick_backend::{
    Artifact, ArtifactKind, BuildRequest, BuildResult, Diagnostic, InputRef, ModuleRole, Profile,
    StepOutput, ToolchainStep,
};
use flick_backend_support::{opt::eval::ReviewedPrimitives, reach, sourcemap};
use flick_ir::{Expr, ExprKind, ItemKind, Lang, Module};
use std::collections::{HashMap, HashSet};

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
    let lang = Known::of(&data.program.lang);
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
    let sync_foreigns =
        codegen::collect_sync_foreigns(&data.program.modules, &data.foreign, data.rt, data.bridge);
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
        sync_foreigns: Some(&sync_foreigns),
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
    let reached = (!data.declarations)
        .then(|| reachable_builtin_items(request, data, &lang, &own, &optimized_own));
    if data.declarations {
        pending = builtins.iter().map(|m| (*m).to_owned()).collect();
    }
    let builtin_primitives = (!data.declarations)
        .then_some(primitives.as_ref())
        .flatten();
    emit_builtins(
        request,
        data,
        &builtins,
        &options,
        &lang,
        builtin_primitives,
        reached.as_ref(),
        &mut pending,
        &mut artifacts,
    )?;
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
        for (physical, output) in codegen::js_parts(emitted, options, layout) {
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
        let mut single = vec![root.to_owned()];
        emit_builtins(
            request,
            data,
            builtins,
            options,
            lang,
            primitives,
            None,
            &mut single,
            &mut artifacts,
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

struct ReachedBuiltins {
    items: HashSet<(usize, usize)>,
    external_refs: HashSet<reach::Key>,
}

/// Items of built-in modules reachable from the program's own modules, entry
/// runners, re-exports, explicit exports, and optimizer-synthesized lang hooks (#1079).
fn reachable_builtin_items(
    request: &BuildRequest,
    data: &Data,
    lang: &Known<'_>,
    own: &dyn Fn(&str) -> bool,
    optimized_own: &HashMap<usize, Module>,
) -> ReachedBuiltins {
    let modules: Vec<&Module> = data
        .program
        .modules
        .iter()
        .enumerate()
        .map(|(i, m)| optimized_own.get(&i).unwrap_or(m))
        .collect();
    let val_index = reach::index(&modules);
    let (service_index, ctor_index) = index_services_and_ctors(&modules);

    let runner_modules: HashSet<&str> = request
        .entries
        .iter()
        .filter(|e| selected(request, &e.symbol.module))
        .filter_map(|e| e.runner.as_deref())
        .collect();

    let mut seen: HashSet<(usize, usize)> = HashSet::new();
    let mut external_refs: HashSet<reach::Key> = HashSet::new();
    let mut pending_items: Vec<(usize, usize)> = Vec::new();
    let mut pending_val: Vec<reach::Key> = Vec::new();
    let mut pending_svc: Vec<reach::Key> = Vec::new();
    let mut pending_ctor: Vec<reach::Key> = Vec::new();

    let mut seed_key = |key: reach::Key| {
        external_refs.insert(key.clone());
        pending_val.push(key.clone());
        pending_svc.push(key.clone());
        pending_ctor.push(key);
    };

    for (m, module) in modules.iter().enumerate() {
        let is_root_module = (own(&module.name) && selected(request, &module.name))
            || runner_modules.contains(module.name.as_str());
        if !is_root_module {
            continue;
        }
        for i in 0..module.items.len() {
            pending_items.push((m, i));
        }
        for re in &module.exports.reexports {
            seed_key((re.module.clone(), re.name.clone()));
        }
    }
    // Seed only zero-import lang constructors that release evaluation may materialize;
    // lazy optimization helpers are seeded lazily below only when `LazyMake`/`LazyForce` is reached.
    for role in [Lang::Some, Lang::None, Lang::Ok, Lang::Err] {
        if let Some((module, name)) = lang.get(role) {
            seed_key((module.to_owned(), name.to_owned()));
        }
    }
    let mut seeded_lazy = false;
    for exp in &request.exports {
        seed_key((exp.symbol.module.clone(), exp.symbol.name.clone()));
    }

    loop {
        while let Some(key) = pending_val.pop() {
            if !seeded_lazy && is_lazy_trigger(lang, &key) {
                seeded_lazy = true;
                seed_lazy_helpers(lang, &mut external_refs, &mut pending_val);
            }
            if let Some(&at) = val_index.get(&key) {
                pending_items.push(at);
            }
        }
        while let Some(key) = pending_svc.pop() {
            if let Some(&at) = service_index.get(&key) {
                pending_items.push(at);
            }
        }
        while let Some(key) = pending_ctor.pop() {
            if let Some(&at) = ctor_index.get(&key) {
                pending_items.push(at);
            }
        }
        let Some(at) = pending_items.pop() else {
            break;
        };
        if !seen.insert(at) {
            continue;
        }
        let source_mod = &modules[at.0].name;
        let item = &modules[at.0].items[at.1];
        let before = pending_val.len();
        reach::uses(item, &mut pending_val);
        for key in &pending_val[before..] {
            if key.0 != *source_mod {
                external_refs.insert(key.clone());
            }
        }
        item.each_body(&mut |e| collect_js_refs(e, &mut pending_svc, &mut pending_ctor));
    }
    ReachedBuiltins {
        items: seen,
        external_refs,
    }
}

type ItemIndex = HashMap<reach::Key, (usize, usize)>;

fn index_services_and_ctors(modules: &[&Module]) -> (ItemIndex, ItemIndex) {
    let mut services = HashMap::new();
    let mut ctors = HashMap::new();
    for (m, module) in modules.iter().enumerate() {
        for (i, item) in module.items.iter().enumerate() {
            match &item.kind {
                ItemKind::Service { name, .. } => {
                    services.insert((module.name.clone(), name.clone()), (m, i));
                }
                ItemKind::Constructor(c) => {
                    ctors.insert((module.name.clone(), c.name.clone()), (m, i));
                }
                _ => {}
            }
        }
    }
    (services, ctors)
}

fn is_lazy_trigger(lang: &Known<'_>, key: &reach::Key) -> bool {
    lang.is(Lang::LazyMake, &key.0, &key.1) || lang.is(Lang::LazyForce, &key.0, &key.1)
}

fn seed_lazy_helpers(
    lang: &Known<'_>,
    external_refs: &mut HashSet<reach::Key>,
    pending_val: &mut Vec<reach::Key>,
) {
    for role in [
        Lang::LazyMakeLocal,
        Lang::LazyDone,
        Lang::LazyRead,
        Lang::LazyForce,
    ] {
        if let Some((module, name)) = lang.get(role) {
            let lazy_key = (module.to_owned(), name.to_owned());
            external_refs.insert(lazy_key.clone());
            pending_val.push(lazy_key);
        }
    }
}

/// Collects constructor and service tag references that JS codegen emits as
/// cross-module globals in addition to `reach::uses`.
fn collect_js_refs(
    root: &Expr,
    pending_svc: &mut Vec<reach::Key>,
    pending_ctor: &mut Vec<reach::Key>,
) {
    let mut stack = vec![root];
    let mut children = Vec::new();
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::Con(c) => {
                pending_ctor.push((c.module.clone(), c.name.clone()));
            }
            ExprKind::Perform { effect: key, .. } | ExprKind::ServiceTag(key) => {
                if let Some((module, name)) = key.rsplit_once('.') {
                    pending_svc.push((module.to_owned(), name.to_owned()));
                }
            }
            ExprKind::Handle(h) => {
                for handled in &h.effects {
                    if let Some((module, name)) = handled.effect.rsplit_once('.') {
                        pending_svc.push((module.to_owned(), name.to_owned()));
                    }
                }
            }
            _ => {}
        }
        e.each_child(&mut |c| children.push(c));
        while let Some(c) = children.pop() {
            stack.push(c);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_builtins(
    request: &BuildRequest,
    data: &Data,
    builtins: &[&str],
    options: &Options<'_>,
    lang: &Known<'_>,
    primitives: Option<&ReviewedPrimitives>,
    reached: Option<&ReachedBuiltins>,
    pending: &mut Vec<String>,
    artifacts: &mut Vec<Artifact>,
) -> Result<(), Vec<Diagnostic>> {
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
        let pruned = reached.map(|r| {
            let mut copy = module.clone();
            copy.items = module
                .items
                .iter()
                .enumerate()
                .filter(|(i, _)| r.items.contains(&(mod_idx, *i)))
                .map(|(_, item)| item.clone())
                .collect();
            copy
        });
        let candidate = pruned.as_ref().unwrap_or(module);
        let extra = reached.map(|r| &r.external_refs);
        let optimized =
            primitives.map(|prims| optimize::module(request, data, candidate, lang, prims, extra));
        let emitted = optimized.as_ref().unwrap_or(candidate);
        let output = codegen::js(emitted, options);
        pending.extend(output.imports);
        artifacts.push(artifact(
            options.path(&name),
            ArtifactKind::Source,
            output.code,
        ));
    }
    Ok(())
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

fn mapped(
    request: &BuildRequest,
    data: &Data,
    facts: &flick_backend::JavascriptFile,
    output: &codegen::Output,
    artifacts: &mut Vec<Artifact>,
) {
    mapped_with_path(request, data, facts, &facts.output, output, artifacts);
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
    let paths = &data.source_paths[facts.source_paths as usize];
    let source_path = |id: flick_ir::FileId| paths[id.index() as usize].clone();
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
    let map = sourcemap::source_map(base, &output.mappings, &source_path, &position);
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

fn package_json(request: &BuildRequest, typescript: bool) -> Artifact {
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
