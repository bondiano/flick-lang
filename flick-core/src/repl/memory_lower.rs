//! Counted memory-IR lowering for VM execution, shared by `flick` and `flick-wasm`.

mod edges;
mod reachability;
#[cfg(test)]
mod tests;
mod typed;

pub use typed::{LoweredTypedProgram, lower_compilation_typed};

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::mem;

use super::Phrase;
use crate::build::{self, LoweredBuiltin};
use crate::iface::{Decl, Interface, Namespace};
use crate::ir::memory::{self, Name as MemoryName};
use crate::ir::{Item, ItemKind, Module, Pat};
use crate::opt::perceus::{self, LowerError};
#[cfg(not(target_arch = "wasm32"))]
use crate::parallel::parallel;
use crate::project::{Compilation, Compiled};
use crate::sort::filled;
use crate::types::{self, NativeOverrideEnv};
use reachability::{CORE_SEED_BUILTINS, reachable_builtins};

impl Phrase {
    /// The globals a declaration phrase gives the VM: its own values (and
    /// exported values of companion inline modules it declared), but not
    /// class method signatures, whose code lives in the instances.
    pub fn value_globals(&self) -> Vec<MemoryName> {
        let own = (self.names.iter())
            .filter(|e| e.entity.module == self.module && e.entity.namespace == Namespace::Value)
            .filter(|e| e.decl != Decl::Method)
            .map(|e| MemoryName::new(&self.module, &e.entity.name));
        let sub = self.sub_modules.iter().flat_map(|iface| {
            iface
                .exports
                .iter()
                .filter(|e| {
                    e.entity.module == iface.module && e.entity.namespace == Namespace::Value
                })
                .filter(|e| e.decl != Decl::Method)
                .map(|e| MemoryName::new(&iface.module, &e.entity.name))
        });
        own.chain(sub).collect()
    }
}

/// A lowered memory-IR program and its optional `Host.live` root layer.
#[derive(Debug, Clone)]
pub struct LoweredProgram {
    pub program: memory::Program,
    pub root: Option<MemoryName>,
}

/// Lowers module `step` of those every phrase reaches; false past the last.
/// They are kept for the process and no session changes, so a host that takes
/// the steps before its first phrase spares that phrase the wait, and may
/// answer others in between. The modules come in their order: each is checked
/// with what the ones before it taught.
pub fn prepare_builtin(step: usize) -> bool {
    let next = (types::builtin_sources().iter().enumerate())
        .filter(|(_, (name, _))| CORE_SEED_BUILTINS.contains(name))
        .nth(step);
    next.is_some_and(|(idx, _)| build::builtin_module_at(idx, false).is_some())
}

/// Lowers `entries` (plus `Host.live` when present) from `compilation` to
/// `flick_ir::memory::Program`.
///
/// # Errors
///
/// Returns an error message when declaration contexts conflict or Perceus
/// lowering rejects an unsupported construct.
pub fn lower_compilation(
    compilation: &Compilation,
    entries: &[MemoryName],
    release: bool,
) -> Result<LoweredProgram, LowerError> {
    let modules = &compilation.modules;
    let explicit_ir = explicit_modules(modules, release);
    let reachable = reachable_builtins(&explicit_ir, modules, &[], &[]);
    let declarations = declarations_from(modules, &reachable)?;
    #[cfg(not(target_arch = "wasm32"))]
    let ir = combined_modules_from(
        &explicit_ir,
        &reachable,
        compilation.native_overrides.as_ref(),
    );
    #[cfg(target_arch = "wasm32")]
    let ir = {
        let vm_env = vm_native_env();
        combined_modules_from(&explicit_ir, &reachable, Some(&vm_env))
    };
    let root_layer = MemoryName::new("Host", "live");
    let has_root = ir.iter().any(|m| {
        m.name == root_layer.module
            && m.items.iter().any(
                |i| matches!(&i.kind, ItemKind::Value { name, .. } if *name == root_layer.name),
            )
    });
    let root = has_root.then_some(root_layer);
    let roots: Vec<&MemoryName> = entries.iter().chain(&root).collect();
    let policy = perceus::AggregatePolicy {
        specialize_record_reads: release,
        ..Default::default()
    };
    let module_dirs = module_dirs(modules);
    #[cfg(not(target_arch = "wasm32"))]
    let copies = release.then(|| specialized(&ir, &roots));
    #[cfg(not(target_arch = "wasm32"))]
    let ir = copies.as_ref().unwrap_or(&ir);
    let program = perceus::lower_roots_for_vm(
        ir.iter().map(AsRef::as_ref),
        declarations.iter().map(AsRef::as_ref),
        &roots,
        module_dirs,
        policy,
        cfg!(not(target_arch = "wasm32")),
    )?;
    Ok(LoweredProgram { program, root })
}

/// Lowers `entries` for `flick run --target vm`, falling back to bridged `flick:*`
/// stdlib modules (such as `Http.Server`) when closed-world lowering rejects a
/// `flick:*` foreign binding while still rejecting unknown user foreign modules.
///
/// When `include_all_module_globals` is `true` (used when `--attach` is active),
/// all lowerable top-level globals of `compilation.modules` are included as
/// roots so an attached REPL can inspect and call bindings not yet referenced
/// by `main`.
///
/// # Errors
///
/// Returns an error message when declaration contexts conflict or Perceus
/// lowering rejects an unsupported construct.
pub fn lower_compilation_for_vm_run(
    compilation: &Compilation,
    entries: &[MemoryName],
    release: bool,
    include_all_module_globals: bool,
) -> Result<LoweredProgram, LowerError> {
    let modules = &compilation.modules;
    let explicit_ir = explicit_modules(modules, release);
    let reachable = reachable_builtins(&explicit_ir, modules, &[], &[]);
    let declarations = declarations_from(modules, &reachable)?;
    #[cfg(not(target_arch = "wasm32"))]
    let ir = combined_modules_from(
        &explicit_ir,
        &reachable,
        compilation.native_overrides.as_ref(),
    );
    #[cfg(target_arch = "wasm32")]
    let ir = {
        let vm_env = vm_native_env();
        combined_modules_from(&explicit_ir, &reachable, Some(&vm_env))
    };
    let root_layer = MemoryName::new("Host", "live");
    let has_root = ir.iter().any(|m| {
        m.name == root_layer.module
            && m.items.iter().any(
                |i| matches!(&i.kind, ItemKind::Value { name, .. } if *name == root_layer.name),
            )
    });
    let root = has_root.then_some(root_layer);
    let extra_globals = if include_all_module_globals {
        collect_extra_globals(&explicit_ir, entries, root.as_ref())
    } else {
        Vec::new()
    };
    let policy = perceus::AggregatePolicy {
        specialize_record_reads: release,
        ..Default::default()
    };
    let module_dirs = module_dirs(modules);
    let base_roots: Vec<&MemoryName> = entries.iter().chain(&root).collect();
    #[cfg(not(target_arch = "wasm32"))]
    let copies = (release && !include_all_module_globals).then(|| specialized(&ir, &base_roots));
    #[cfg(not(target_arch = "wasm32"))]
    let ir = copies.as_ref().unwrap_or(&ir);

    let try_lower_set = |target_roots: &[&MemoryName]| -> Result<memory::Program, LowerError> {
        match perceus::lower_roots_for_vm(
            ir.iter().map(AsRef::as_ref),
            declarations.iter().map(AsRef::as_ref),
            target_roots,
            module_dirs.clone(),
            policy.clone(),
            cfg!(not(target_arch = "wasm32")),
        ) {
            Ok(program) => Ok(program),
            Err(closed_err) => perceus::lower_roots_with_stdlib_bridge(
                ir.iter().map(AsRef::as_ref),
                declarations.iter().map(AsRef::as_ref),
                target_roots,
                module_dirs.clone(),
                policy.clone(),
            )
            .map_err(|_| closed_err),
        }
    };

    if extra_globals.is_empty() {
        let program = try_lower_set(&base_roots)?;
        return Ok(LoweredProgram { program, root });
    }

    let mut full_roots = base_roots.clone();
    full_roots.extend(extra_globals.iter());
    if let Ok(program) = try_lower_set(&full_roots) {
        return Ok(LoweredProgram { program, root });
    }
    // Ensure base entry errors surface directly, then add each lowerable extra global.
    let mut working_roots = base_roots;
    let mut last_program = try_lower_set(&working_roots)?;
    for extra in &extra_globals {
        working_roots.push(extra);
        if let Ok(program) = try_lower_set(&working_roots) {
            last_program = program;
        } else {
            working_roots.pop();
        }
    }
    Ok(LoweredProgram {
        program: last_program,
        root,
    })
}

/// `ir` with copies of the generic functions for the instances they are called
/// with. A program that needs too many copies keeps passing the instances.
#[cfg(not(target_arch = "wasm32"))]
fn specialized<'a>(ir: &'a [Cow<Module>], roots: &[&MemoryName]) -> Vec<Cow<'a, Module>> {
    let modules: Vec<&Module> = ir.iter().map(AsRef::as_ref).collect();
    perceus::specialize_for_vm(&modules, roots)
        .unwrap_or_else(|_| modules.into_iter().map(Cow::Borrowed).collect())
}

fn collect_extra_globals(
    explicit_ir: &[Cow<Module>],
    entries: &[MemoryName],
    root: Option<&MemoryName>,
) -> Vec<MemoryName> {
    let mut extra_globals = Vec::new();
    let mut seen: HashSet<MemoryName> = entries.iter().chain(root).cloned().collect();
    for module in explicit_ir {
        for item in &module.items {
            for g in globals(module, item) {
                if seen.insert(g.clone()) {
                    extra_globals.push(g);
                }
            }
        }
    }
    extra_globals
}

/// Lowers `entries` from a client-side `flick repl --attach` compilation against
/// `external_globals` and `extra_declarations` reported by the remote VM process.
///
/// # Errors
///
/// Returns an error message when declaration contexts conflict or Perceus
/// lowering rejects an unsupported construct.
pub fn lower_compilation_against_externals(
    compilation: &Compilation,
    extra_declarations: &[Interface],
    entries: &[MemoryName],
    external_globals: &BTreeSet<MemoryName>,
    allow_stdlib_bridge: bool,
) -> Result<LoweredProgram, LowerError> {
    let modules = &compilation.modules;
    let explicit_ir = explicit_modules(modules, false);
    let extra_seeds: Vec<&str> = external_globals.iter().map(|g| g.module.as_str()).collect();
    let reachable = reachable_builtins(&explicit_ir, modules, extra_declarations, &extra_seeds);
    let mut resolved = declarations_from(modules, &reachable)?;
    let mut seen_mods: HashMap<String, usize> = resolved
        .iter()
        .enumerate()
        .map(|(idx, d)| (d.module.clone(), idx))
        .collect();
    for extra in extra_declarations {
        if let Some(&idx) = seen_mods.get(&extra.module) {
            fill_builtin(resolved[idx].to_mut(), extra);
        } else {
            seen_mods.insert(extra.module.clone(), resolved.len());
            resolved.push(Cow::Borrowed(extra));
        }
    }
    #[cfg(not(target_arch = "wasm32"))]
    let ir = combined_modules_from(
        &explicit_ir,
        &reachable,
        compilation.native_overrides.as_ref(),
    );
    #[cfg(target_arch = "wasm32")]
    let ir = {
        let vm_env = vm_native_env();
        combined_modules_from(&explicit_ir, &reachable, Some(&vm_env))
    };
    let roots: Vec<&MemoryName> = entries.iter().collect();
    let program = perceus::lower_roots_for_attach_client(
        ir.iter().map(AsRef::as_ref),
        resolved.iter().map(AsRef::as_ref),
        &roots,
        external_globals.clone(),
        allow_stdlib_bridge,
    )?;
    Ok(LoweredProgram {
        program,
        root: None,
    })
}

fn declarations_from<'a>(
    modules: &'a [Compiled],
    reachable: &[&'static LoweredBuiltin],
) -> Result<Vec<Cow<'a, Interface>>, LowerError> {
    let mut roots = HashMap::new();
    let mut resolved = Vec::new();
    for module in modules {
        let declaration = module.declarations.as_ref();
        if roots
            .insert(declaration.module.as_str(), resolved.len())
            .is_some()
        {
            return Err(LowerError::Declarations(format!(
                "duplicate declaration context {}",
                declaration.module
            )));
        }
        resolved.push(Cow::Borrowed(declaration));
    }
    for builtin in reachable {
        let decl = builtin.declarations.as_ref();
        if let Some(&index) = roots.get(decl.module.as_str()) {
            fill_builtin(resolved[index].to_mut(), decl);
        } else {
            resolved.push(Cow::Borrowed(decl));
        }
    }
    Ok(resolved)
}

fn fill_builtin(explicit: &mut Interface, builtin: &Interface) {
    let mut entities: HashSet<_> = explicit
        .exports
        .iter()
        .map(|export| export.entity.clone())
        .chain(
            explicit
                .support_types
                .iter()
                .map(|support| support.entity.clone()),
        )
        .collect();
    for export in &builtin.exports {
        if entities.insert(export.entity.clone()) {
            explicit.exports.push(export.clone());
        }
    }
    for support in &builtin.support_types {
        if entities.insert(support.entity.clone()) {
            let index = explicit
                .support_types
                .iter()
                .position(|previous| previous.entity > support.entity)
                .unwrap_or(explicit.support_types.len());
            explicit.support_types.insert(index, support.clone());
        }
    }
    for (name, child) in &builtin.modules {
        explicit
            .modules
            .entry(name.clone())
            .or_insert_with(|| child.clone());
    }
    explicit.incomplete |= builtin.incomplete;
}

fn globals(module: &Module, item: &Item) -> Vec<MemoryName> {
    match &item.kind {
        ItemKind::Value { name, .. } => vec![MemoryName::new(&module.name, name)],
        ItemKind::Foreign(foreign) => vec![MemoryName::new(&module.name, &foreign.name)],
        ItemKind::Destructure { pattern, .. } => {
            let mut names = Vec::new();
            pattern.binders(&mut names);
            names
                .into_iter()
                .map(|name| MemoryName::new(&module.name, name))
                .collect()
        }
        ItemKind::Instance { info, .. } => {
            vec![MemoryName::new(
                &info.module,
                &format!("instance {}", info.name),
            )]
        }
        ItemKind::Constructor(_) | ItemKind::Service { .. } => Vec::new(),
    }
}

#[cfg(target_arch = "wasm32")]
fn vm_native_env() -> NativeOverrideEnv {
    let mut env = NativeOverrideEnv::official_js();
    let mut tags = BTreeSet::new();
    tags.insert("vm".to_owned());
    tags.insert("native".to_owned());
    env.active_tags = Some(tags);
    env.active_backend_id = Some("flick/vm".to_owned());
    env
}

/// The code of `modules`, which a release build optimizes first.
fn explicit_modules(modules: &[Compiled], release: bool) -> Vec<Cow<'_, Module>> {
    #[cfg(not(target_arch = "wasm32"))]
    if release {
        let all: Vec<usize> = (0..modules.len()).collect();
        return parallel(&all, |i| {
            Cow::Owned(build::optimized(modules, &modules[i], false))
        });
    }
    let _ = release;
    modules.iter().map(|m| Cow::Borrowed(&*m.ir)).collect()
}

/// The directory each module's file is in, by module name.
fn module_dirs(modules: &[Compiled]) -> BTreeMap<String, String> {
    filled(modules.iter().filter_map(|m| {
        let dir = m.path.parent()?;
        Some((m.name.clone(), dir.display().to_string()))
    }))
}

fn combined_modules_from<'a>(
    explicit: &'a [Cow<'a, Module>],
    reachable: &[&'static LoweredBuiltin],
    env: Option<&NativeOverrideEnv>,
) -> Vec<Cow<'a, Module>> {
    let shadowed: HashSet<_> = explicit
        .iter()
        .flat_map(|module| module.items.iter().flat_map(|item| globals(module, item)))
        .collect();
    let shadowed_modules: HashSet<&str> = shadowed.iter().map(|n| n.module.as_str()).collect();
    let has_explicit_instances = explicit.iter().any(|m| {
        m.items
            .iter()
            .any(|i| matches!(i.kind, ItemKind::Instance { .. }))
    });
    let mut resolved: Vec<Cow<'a, Module>> = (explicit.iter())
        .map(|module| Cow::Borrowed(&**module))
        .collect();
    for builtin in reachable {
        let selected = if env.is_some() && !builtin.alternatives.is_empty() {
            Cow::Owned(builtin.module_for(env))
        } else {
            Cow::Borrowed(&builtin.module)
        };
        if !has_explicit_instances && !shadowed_modules.contains(selected.name.as_str()) {
            resolved.push(selected);
        } else {
            resolved.push(fallback_module(selected, &shadowed));
        }
    }
    resolved
}

#[cfg(test)]
pub(crate) fn reachable_builtin_names_for_compilation(compilation: &Compilation) -> Vec<String> {
    let explicit_ir = explicit_modules(&compilation.modules, false);
    reachable_builtins(&explicit_ir, &compilation.modules, &[], &[])
        .into_iter()
        .map(|b| b.module.name.clone())
        .collect()
}

fn fallback_module<'a>(
    builtin: Cow<'a, Module>,
    shadowed: &HashSet<MemoryName>,
) -> Cow<'a, Module> {
    if !builtin.items.iter().any(|item| {
        globals(&builtin, item)
            .iter()
            .any(|name| shadowed.contains(name))
    }) {
        return builtin;
    }
    let mut fallback = builtin.into_owned();
    let module_name = fallback.name.clone();
    fallback.items.retain_mut(|item| {
        let names = item_globals(&module_name, item);
        if names.is_empty() || names.iter().all(|name| !shadowed.contains(name)) {
            return true;
        }
        if names.iter().all(|name| shadowed.contains(name)) {
            return false;
        }
        if let ItemKind::Destructure { pattern, .. } = &mut item.kind {
            omit_shadowed(pattern, &module_name, shadowed);
        }
        true
    });
    Cow::Owned(fallback)
}

fn item_globals(module_name: &str, item: &Item) -> Vec<MemoryName> {
    match &item.kind {
        ItemKind::Value { name, .. } => vec![MemoryName::new(module_name, name)],
        ItemKind::Foreign(foreign) => vec![MemoryName::new(module_name, &foreign.name)],
        ItemKind::Destructure { pattern, .. } => {
            let mut names = Vec::new();
            pattern.binders(&mut names);
            names
                .into_iter()
                .map(|name| MemoryName::new(module_name, name))
                .collect()
        }
        ItemKind::Instance { info, .. } => {
            vec![MemoryName::new(
                &info.module,
                &format!("instance {}", info.name),
            )]
        }
        ItemKind::Constructor(_) | ItemKind::Service { .. } => Vec::new(),
    }
}

fn omit_shadowed(pattern: &mut Pat, module: &str, shadowed: &HashSet<MemoryName>) {
    match pattern {
        Pat::Bind(name) if shadowed.contains(&MemoryName::new(module, name)) => {
            *pattern = Pat::Wild;
        }
        Pat::Bind(_) | Pat::Wild | Pat::Lit(_) => {}
        Pat::Tuple(items) | Pat::Con(_, items) | Pat::Or(items) => {
            for item in items {
                omit_shadowed(item, module, shadowed);
            }
        }
        Pat::List(items, rest) => {
            for item in items.iter_mut().chain(rest.as_deref_mut()) {
                omit_shadowed(item, module, shadowed);
            }
        }
        Pat::Record(fields) => {
            for (_, item) in fields {
                omit_shadowed(item, module, shadowed);
            }
        }
        Pat::As(inner, name) => {
            omit_shadowed(inner, module, shadowed);
            if shadowed.contains(&MemoryName::new(module, name)) {
                *pattern = mem::replace(inner.as_mut(), Pat::Wild);
            }
        }
    }
}
