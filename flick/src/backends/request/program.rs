//! Zero-clone request program assembly and reachable built-in module closure.
//!
//! A build request sends the project's own modules together with only the
//! built-in modules they reach (or every built-in module under
//! `--declarations`). Modules are borrowed rather than deep-cloned, with spans
//! remapped onto `Program.files` via [`FileMap`] during validation and encoding.

use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

use flick_backend::{Descriptor, Entry, Environment, Symbol};
use flick_core::build::{self, BuiltinModules};
use flick_core::iface::{self, Interface};
use flick_core::project::{Compilation, Project};
use flick_core::source::{FileId, SourceMap};
use flick_core::{ir, types};
use flick_ir::{FileMap, LangItem, ModuleView, ProgramView, VERSION};

use super::edges::builtin_edges_of;
use super::reached::with_items;
use crate::commands::build::BuildPlan;
use crate::toolchain;

enum ModuleStorage {
    Own(Arc<ir::Module>),
    BuiltinBorrowed(&'static ir::Module),
    BuiltinOwned(Box<ir::Module>),
}

impl ModuleStorage {
    fn from_builtin(module: Cow<'static, ir::Module>) -> Self {
        match module {
            Cow::Borrowed(m) => Self::BuiltinBorrowed(m),
            Cow::Owned(m) => Self::BuiltinOwned(Box::new(m)),
        }
    }

    fn as_module(&self) -> &ir::Module {
        match self {
            Self::Own(module) => module,
            Self::BuiltinBorrowed(module) => module,
            Self::BuiltinOwned(module) => module,
        }
    }
}

pub(in crate::backends) struct PreparedModule {
    storage: ModuleStorage,
    builtin: bool,
    files: FileMap,
}

impl PreparedModule {
    fn as_view(&self) -> ModuleView<'_> {
        ModuleView {
            module: self.storage.as_module(),
            builtin: self.builtin,
            files: self.files.clone(),
        }
    }
}

/// Borrowed-IR representation of a backend request's portable [`flick_ir::Program`].
pub(in crate::backends) struct PreparedProgram {
    pub(in crate::backends) ir_version: String,
    pub(in crate::backends) compiler: String,
    pub(in crate::backends) files: Vec<String>,
    modules: Vec<PreparedModule>,
    pub(in crate::backends) lang: Vec<LangItem>,
    names: HashSet<String>,
}

impl PreparedProgram {
    pub(in crate::backends) fn as_view(&self) -> ProgramView<'_> {
        ProgramView {
            ir_version: self.ir_version.clone(),
            compiler: self.compiler.clone(),
            files: self.files.clone(),
            modules: self.modules.iter().map(PreparedModule::as_view).collect(),
            lang: self.lang.clone(),
        }
    }

    pub(in crate::backends) fn contains(&self, name: &str) -> bool {
        self.names.contains(name)
    }

    /// Each module, with whether it is a built-in one.
    pub(super) fn modules(&self) -> impl Iterator<Item = (&ir::Module, bool)> {
        (self.modules.iter()).map(|m| (m.storage.as_module(), m.builtin))
    }

    /// Keeps of each built-in module only the items `kept` has by module and
    /// item index, and of the claims on its exports only those about them.
    pub(super) fn keep_builtin_items(&mut self, kept: &HashSet<(usize, usize)>) {
        for (m, prepared) in self.modules.iter_mut().enumerate() {
            let module = prepared.storage.as_module();
            if prepared.builtin && !(0..module.items.len()).all(|i| kept.contains(&(m, i))) {
                let pruned = with_items(module, |i| kept.contains(&(m, i)));
                prepared.storage = ModuleStorage::BuiltinOwned(Box::new(pruned));
            }
        }
    }

    #[cfg(test)]
    pub(super) fn module_names(&self) -> Vec<&str> {
        self.modules
            .iter()
            .map(|m| m.storage.as_module().name.as_str())
            .collect()
    }
}

/// Extra reachability inputs beyond the project's own compiled modules.
pub(super) struct Reachability<'a> {
    /// When true (`--declarations`), include every non-shadowed built-in module.
    pub(super) all_builtins: bool,
    /// When true (`--typescript`), also follow type-only interface dependencies
    /// so generated `import type` lines always resolve within the request graph.
    pub(super) include_type_deps: bool,
    /// Extra root module names: entry modules, entry runners, test roots, and
    /// any inspected built-in module.
    pub(super) extra_roots: Vec<&'a str>,
    /// Environment root handler edges `(service_module, handler_module)`.
    pub(super) root_handlers: Vec<(&'a str, &'a str)>,
    /// Lang items declared on the program (`Program.lang`).
    pub(super) lang: Vec<LangItem>,
}

impl<'a> Reachability<'a> {
    /// Build reachability inputs for a normal build request (`Prepared`) or `--emit-ir`.
    pub(super) fn for_request(
        compilation: &Compilation,
        output: &'a BuildPlan,
        entries: &'a [Entry],
        test_roots: &'a [Symbol],
        environment: &Environment,
        descriptor: Option<&Descriptor>,
    ) -> Self {
        let own: Vec<&str> = compilation
            .modules
            .iter()
            .map(|m| m.name.as_str())
            .collect();
        let lang = ir::lang_items_of(&own);
        let mut extra_roots: Vec<&str> = Vec::new();
        for entry in entries {
            extra_roots.push(entry.symbol.module.as_str());
            if let Some(runner) = &entry.runner {
                extra_roots.push(runner.as_str());
            }
        }
        for root in test_roots {
            extra_roots.push(root.module.as_str());
        }
        if let Some(inspect) = &output.inspect_module {
            extra_roots.push(inspect.as_str());
        }
        let root_handlers = descriptor.map_or_else(Vec::new, |desc| {
            let services: Vec<&str> = desc
                .handled_services
                .iter()
                .filter(|entry| {
                    entry.environment.backend == environment.backend
                        && entry.environment.platform == environment.platform
                })
                .flat_map(|entry| entry.services.iter().map(String::as_str))
                .collect();
            build::target_preflight::std_root_handlers_for(services)
                .into_iter()
                .map(|(service_module, _, handler_module, _)| (service_module, handler_module))
                .collect()
        });
        Self {
            all_builtins: output.extras.dts || output.options.flag("declarations"),
            include_type_deps: output.typescript,
            extra_roots,
            root_handlers,
            lang,
        }
    }
}

fn collect_builtin_edges(
    iface: Option<&Interface>,
    include_type_deps: bool,
    builtin_index: &HashMap<&str, usize>,
    out: &mut Vec<usize>,
) {
    if let Some(iface) = iface {
        for q in &iface.qualifiers {
            if let Some(&target) = builtin_index.get(q.as_str()) {
                out.push(target);
            }
        }
        for export in &iface.exports {
            if let Some(&target) = builtin_index.get(export.entity.module.as_str()) {
                out.push(target);
            }
            for via in &export.via {
                if let Some(&target) = builtin_index.get(via.as_str()) {
                    out.push(target);
                }
            }
        }
        if include_type_deps {
            for entity in iface::referenced_entities(iface) {
                if let Some(&target) = builtin_index.get(entity.module.as_str()) {
                    out.push(target);
                }
            }
        }
    }
}

/// Adds the built-in modules a selected one names: `edges` has them unless
/// its `@native` selection changed it.
fn referenced_builtins(
    selected: Option<&Cow<'static, ir::Module>>,
    builtins: &BuiltinModules,
    edges: &[usize],
    builtin_index: &HashMap<&str, usize>,
    out: &mut Vec<usize>,
) {
    if let Some(Cow::Owned(module)) = selected {
        module.each_referenced_module(&mut |name| out.extend(builtin_index.get(name)));
    } else {
        let named = (edges.iter()).map(|&i| builtins.modules[i].name.as_str());
        out.extend(named.filter_map(|name| builtin_index.get(name)));
    }
}

/// Computes which built-in modules are included in the request program, returning
/// each selected built-in's environment-resolved IR (borrowed when `@native`
/// selection is unchanged, cloned only when an alternative clause differs).
pub(super) fn select_builtins(
    (builtins, edges): (&'static BuiltinModules, &[Vec<usize>]),
    interfaces: &[Interface],
    compilation: &Compilation,
    reachability: &Reachability<'_>,
) -> Vec<Option<Cow<'static, ir::Module>>> {
    let own_names: HashSet<&str> = compilation
        .modules
        .iter()
        .map(|m| m.name.as_str())
        .collect();
    let env = compilation.native_overrides.as_ref();
    let mut selected: Vec<Option<Cow<'static, ir::Module>>> =
        (0..builtins.modules.len()).map(|_| None).collect();

    if reachability.all_builtins {
        for (idx, module) in builtins.modules.iter().enumerate() {
            if !own_names.contains(module.name.as_str()) {
                selected[idx] = Some(builtins.module_for_cow(idx, env));
            }
        }
        return selected;
    }

    let builtin_index: HashMap<&str, usize> = builtins
        .modules
        .iter()
        .enumerate()
        .filter(|(_, m)| !own_names.contains(m.name.as_str()))
        .map(|(i, m)| (m.name.as_str(), i))
        .collect();
    let mut in_set: HashSet<&str> = own_names;
    let mut pending: Vec<usize> = Vec::new();

    let mark = |name: &str,
                selected: &mut [Option<Cow<'static, ir::Module>>],
                in_set: &mut HashSet<&str>,
                pending: &mut Vec<usize>|
     -> bool {
        let Some(&idx) = builtin_index.get(name) else {
            return false;
        };
        if selected[idx].is_some() {
            return false;
        }
        selected[idx] = Some(builtins.module_for_cow(idx, env));
        in_set.insert(builtins.modules[idx].name.as_str());
        pending.push(idx);
        true
    };

    for &root in &reachability.extra_roots {
        mark(root, &mut selected, &mut in_set, &mut pending);
    }
    for item in &reachability.lang {
        mark(&item.module, &mut selected, &mut in_set, &mut pending);
    }
    for module in &compilation.modules {
        for imp in &module.imports {
            mark(imp, &mut selected, &mut in_set, &mut pending);
        }
        for dep in module.interface.dependencies.keys() {
            mark(dep, &mut selected, &mut in_set, &mut pending);
        }
        for q in &module.interface.qualifiers {
            mark(q, &mut selected, &mut in_set, &mut pending);
        }
        module.ir.each_referenced_module(&mut |dep| {
            mark(dep, &mut selected, &mut in_set, &mut pending);
        });
        if reachability.include_type_deps {
            for entity in iface::referenced_entities(&module.interface) {
                mark(&entity.module, &mut selected, &mut in_set, &mut pending);
            }
        }
    }

    let mut scratch: Vec<usize> = Vec::new();
    loop {
        while let Some(idx) = pending.pop() {
            scratch.clear();
            let module = selected[idx].as_ref();
            referenced_builtins(module, builtins, &edges[idx], &builtin_index, &mut scratch);
            collect_builtin_edges(
                interfaces.get(idx),
                reachability.include_type_deps,
                &builtin_index,
                &mut scratch,
            );
            for &target in &scratch {
                if selected[target].is_none() {
                    selected[target] = Some(builtins.module_for_cow(target, env));
                    in_set.insert(builtins.modules[target].name.as_str());
                    pending.push(target);
                }
            }
        }
        let mut added = false;
        for &(service_module, handler_module) in &reachability.root_handlers {
            if in_set.contains(service_module)
                && mark(handler_module, &mut selected, &mut in_set, &mut pending)
            {
                added = true;
            }
        }
        if !added {
            break;
        }
    }

    selected
}

fn module_has_spans(module: &ir::Module) -> bool {
    !module.items.is_empty() || !module.preambles.is_empty() || !module.exports.host.is_empty()
}

/// Builds a borrowed [`PreparedProgram`] containing own modules and the
/// reachable built-in modules selected by `reachability`, remapping spans to
/// `Program.files` without cloning module IR.
pub(super) fn build_program(
    sources: &mut SourceMap,
    compilation: &Compilation,
    stages_by_class: bool,
    reachability: &Reachability<'_>,
) -> (PreparedProgram, Vec<FileId>) {
    let builtins = build::builtin_bundle_of(stages_by_class);
    let interfaces = types::builtins_of(stages_by_class);
    let edges = builtin_edges_of(stages_by_class);
    let selected = select_builtins((builtins, edges), interfaces, compilation, reachability);

    let mut seen_files: BTreeMap<FileId, FileId> = BTreeMap::new();
    let mut file_names: Vec<String> = Vec::new();
    let mut source_files: Vec<FileId> = Vec::new();
    let mut modules: Vec<PreparedModule> = Vec::with_capacity(
        compilation.modules.len() + selected.iter().filter(|m| m.is_some()).count(),
    );
    let mut names: HashSet<String> = HashSet::with_capacity(modules.capacity());

    // Own modules: borrow via `Arc::clone` and map spans in first-seen file order.
    for own in &compilation.modules {
        let mut local_map: BTreeMap<FileId, FileId> = BTreeMap::new();
        own.ir.each_span(&mut |span| {
            let mapped = *seen_files.entry(span.file).or_insert_with(|| {
                let id = FileId::new(u32::try_from(file_names.len()).expect("file count fits u32"));
                source_files.push(span.file);
                file_names.push(sources.get(span.file).path.clone());
                id
            });
            local_map.entry(span.file).or_insert(mapped);
        });
        let files = if local_map.is_empty() {
            FileMap::Identity
        } else if local_map.len() == 1 {
            FileMap::Constant(*local_map.values().next().expect("single file entry"))
        } else {
            FileMap::Map(local_map)
        };
        names.insert(own.name.clone());
        modules.push(PreparedModule {
            storage: ModuleStorage::Own(Arc::clone(&own.ir)),
            builtin: false,
            files,
        });
    }

    // Index any built-in sources already present in `sources` once so repeated
    // preparations reuse file identities in O(1) per built-in.
    let existing_builtins: HashMap<String, FileId> = sources
        .files()
        .enumerate()
        .filter(|(_, f)| f.path.starts_with("<builtin>/"))
        .map(|(i, f)| {
            (
                f.path.clone(),
                FileId::new(u32::try_from(i).expect("source count fits u32")),
            )
        })
        .collect();

    // Included built-in modules: borrow directly unless `@native` selection changed;
    // every span in a built-in module belongs to its one source file (`builtins.sources[idx]`).
    for (idx, chosen) in selected.into_iter().enumerate() {
        let Some(module) = chosen else {
            continue;
        };
        let files = if module_has_spans(module.as_ref()) {
            let src = &builtins.sources[idx];
            let source_id = existing_builtins
                .get(&src.name)
                .copied()
                .filter(|&id| sources.get(id).text == src.text)
                .unwrap_or_else(|| sources.add(&src.name, &src.text));
            let mapped = *seen_files.entry(source_id).or_insert_with(|| {
                let id = FileId::new(u32::try_from(file_names.len()).expect("file count fits u32"));
                source_files.push(source_id);
                file_names.push(sources.get(source_id).path.clone());
                id
            });
            FileMap::Constant(mapped)
        } else {
            FileMap::Identity
        };
        names.insert(module.name.clone());
        modules.push(PreparedModule {
            storage: ModuleStorage::from_builtin(module),
            builtin: true,
            files,
        });
    }

    let mut lang = reachability.lang.clone();
    lang.sort_by(|a, b| a.lang.cmp(&b.lang));

    (
        PreparedProgram {
            ir_version: VERSION.to_owned(),
            compiler: format!("flick {}", toolchain::COMPILER),
            files: file_names,
            modules,
            lang,
            names,
        },
        source_files,
    )
}

/// Builds the exact reachable [`PreparedProgram`] for `--emit-ir`, matching
/// what the backend receives for `output`.
pub(in crate::backends) fn reference_program(
    sources: &mut SourceMap,
    project: Option<&Project>,
    compilation: &Compilation,
    output: &BuildPlan,
    descriptor: &Descriptor,
) -> PreparedProgram {
    let pruned = compilation.prune_for_environment(sources, output.stages_by_class);
    let (target_request, _) = super::target::target(project, &pruned, output, descriptor);
    let entries = super::request_entries(output, project);
    let test_roots: Vec<Symbol> = output
        .suites
        .iter()
        .map(|module| Symbol {
            module: module.clone(),
            name: "tests".into(),
        })
        .collect();
    let reachability = Reachability::for_request(
        &pruned,
        output,
        &entries,
        &test_roots,
        &target_request.environment,
        Some(descriptor),
    );
    build_program(sources, &pruned, output.stages_by_class, &reachability).0
}

/// Builds the reachable [`PreparedProgram`] for `check-target` on backends
/// (such as `flick/wasm`) that check whole programs including built-in IR.
pub(in crate::backends) fn check_program(
    sources: &mut SourceMap,
    compilation: &Compilation,
    stages_by_class: bool,
    entries: &[Entry],
    environment: &Environment,
    descriptor: Option<&Descriptor>,
) -> (PreparedProgram, Vec<FileId>) {
    let own: Vec<&str> = compilation
        .modules
        .iter()
        .map(|m| m.name.as_str())
        .collect();
    let lang = ir::lang_items_of(&own);
    let mut extra_roots: Vec<&str> = Vec::new();
    for entry in entries {
        extra_roots.push(entry.symbol.module.as_str());
        if let Some(runner) = &entry.runner {
            extra_roots.push(runner.as_str());
        }
    }
    let root_handlers = descriptor.map_or_else(Vec::new, |desc| {
        let services: Vec<&str> = desc
            .handled_services
            .iter()
            .filter(|entry| {
                entry.environment.backend == environment.backend
                    && entry.environment.platform == environment.platform
            })
            .flat_map(|entry| entry.services.iter().map(String::as_str))
            .collect();
        build::target_preflight::std_root_handlers_for(services)
            .into_iter()
            .map(|(service_module, _, handler_module, _)| (service_module, handler_module))
            .collect()
    });
    let reachability = Reachability {
        all_builtins: false,
        include_type_deps: false,
        extra_roots,
        root_handlers,
        lang,
    };
    build_program(sources, compilation, stages_by_class, &reachability)
}

#[cfg(test)]
#[path = "program_tests.rs"]
mod tests;
