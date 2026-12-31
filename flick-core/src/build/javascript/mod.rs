//! Native JavaScript build orchestration and its shared frontend inputs.

#[cfg(feature = "native-js")]
mod emit;
#[cfg(feature = "native-js")]
pub use emit::emit;
#[cfg(feature = "native-js")]
use emit::{Context, typed_options};
mod module;
pub use module::shared_files;
#[cfg(feature = "native-project")]
pub use module::{map_dir, source_path, source_paths};
mod runner;
pub use runner::{EntryFacts, entry_facts};

use std::collections::HashSet;

use super::{
    Backend, Settings, builtin_module_at, effects, specifier, unconfirmed_host_stack,
    unconfirmed_no_alloc,
};
use crate::codegen::{self, Resolved};
use crate::diagnostics::{Diagnostic, codes};
use crate::project::{Compilation, ModuleIr, normalize};
use crate::source::SourceMap;
use crate::{ir, types};

/// Common runtime capability and environment checks before generation.
pub fn preflight(
    compilation: &Compilation,
    sources: &SourceMap,
    settings: &Settings,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let modules = || compilation.modules.iter().map(|m| &m.ir);
    // without a built-in module among them every item runs
    let reached = modules().any(ModuleIr::builtin).then(|| {
        let modules: Vec<_> = modules().map(AsRef::as_ref).collect();
        flick_ir::Program::reached_items_from(&modules, [], [])
    });
    let demanding = modules().enumerate().filter(|(_, m)| m.demands_storage());
    for (at, module) in demanding {
        let items = match &reached {
            Some(reached) => reached[at].clone(),
            None => vec![true; module.items.len()],
        };
        let mut stacks = Vec::new();
        module.each_storage_requirement_in(&items, |name, span| {
            if name == flick_ir::HOST_STACK_CAPABILITY && !stacks.contains(&span) {
                stacks.push(span);
                diagnostics.push(unconfirmed_host_stack("flick/js", span));
            }
        });
        // a host stack buffer also demands its alignment and no allocation
        module.each_storage_requirement_in(&items, |name, span| {
            if stacks.contains(&span) {
                return;
            }
            if name == flick_ir::NO_ALLOC_CAPABILITY {
                diagnostics.push(unconfirmed_no_alloc("flick/js", span));
            } else if name != flick_ir::STORAGE_REUSE_CAPABILITY
                && !flick_ir::PRIVATE_STORAGE_CAPABILITIES.contains(&name)
            {
                diagnostics.push(Diagnostic::error(
                    codes::P012,
                    format!("unsupported JavaScript storage capability `{name}`"),
                    span,
                ));
            }
        });
        module.each_unsupported_private_storage_in(&items, |name, span| {
            if stacks.contains(&span) {
                return;
            }
            diagnostics.push(Diagnostic::error(
                codes::P012,
                format!("unsupported JavaScript storage capability `{name}`"),
                span,
            ));
        });
    }
    #[cfg(not(target_arch = "wasm32"))]
    super::target_preflight::check_settings(compilation, settings, sources, diagnostics);
    #[cfg(target_arch = "wasm32")]
    let _ = (compilation, sources, settings, diagnostics);
}

/// Where a build of `compilation` writes a module. One with the path of an
/// official module has the file of the path, unless the official one is
/// compiled from its source too.
pub fn module_paths(compilation: &Compilation, typescript: bool) -> impl Fn(&str) -> String + '_ {
    let builtins: Vec<&str> = types::builtin_sources().iter().map(|(n, _)| *n).collect();
    move |id| {
        let compiled = |path: &str| compilation.modules.iter().any(|m| m.name == path);
        match types::own_path(id).filter(|(official, _)| !compiled(official)) {
            Some((_, path)) => codegen::module_path(&[], typescript, &path),
            None => codegen::module_path(&builtins, typescript, id),
        }
    }
}

/// Host-resolved foreign specifiers as plain data. A component never needs
/// a filesystem lookup or a callback to the compiler to reproduce them. Of the
/// built-in modules only those `used` names are read.
pub fn foreign_inputs(
    compilation: &Compilation,
    settings: &Settings,
    used: impl Fn(&str) -> bool,
) -> Vec<Resolved> {
    let path = module_paths(compilation, settings.typescript);
    let foreign = |module: &str, spec: &str| {
        if compilation.shipped_foreign(module, spec).is_some() {
            spec.to_owned()
        } else {
            foreign_specifier(settings, &path, module, spec)
        }
    };
    let own = (compilation.modules.iter())
        .flat_map(|m| m.ir.foreign_items().map(|(_, f)| (m.ir.name(), f)));
    let builtin = (types::builtin_sources().iter().enumerate())
        .filter(|(_, (name, _))| used(name))
        .filter_map(|(at, _)| builtin_module_at(at, settings.backend == Backend::Rt))
        .flat_map(|lowered| {
            let module = &lowered.module;
            (module.items.iter()).filter_map(|item| match &item.kind {
                ir::ItemKind::Foreign(f) => Some((module.name.as_str(), f)),
                _ => None,
            })
        });
    let mut seen = HashSet::new();
    let mut out: Vec<Resolved> = Vec::new();
    for (module, f) in own.chain(builtin) {
        if let Some(spec) = f.binding.from()
            && seen.insert((module, spec))
        {
            out.push(Resolved {
                module: module.to_owned(),
                spec: spec.to_owned(),
                specifier: foreign(module, spec),
            });
        }
    }
    out
}

pub fn foreign_specifier(
    settings: &Settings,
    path: &dyn Fn(&str) -> String,
    module: &str,
    spec: &str,
) -> String {
    let dir = (settings.source_dir)(module);
    let relative = spec.starts_with("./") || spec.starts_with("../");
    // a foreign module may have a version for Flick's own runtime beside it
    let beside = spec
        .strip_suffix(".mjs")
        .map(|stem| format!("{stem}.rt.mjs"))
        .filter(|_| settings.backend == Backend::Rt && relative)
        .filter(|rt| dir.as_ref().is_some_and(|d| d.join(rt).is_file()));
    let spec = beside.as_deref().unwrap_or(spec);
    if !relative {
        return effects::runtime_specifier(settings.backend == Backend::Rt, spec);
    }
    match (relative, dir) {
        (true, Some(dir)) => {
            let target = normalize(&dir.join(spec));
            let from = settings.out_dir.join(path(module));
            specifier(from.parent().unwrap_or(settings.out_dir), &target)
        }
        _ => spec.to_owned(),
    }
}
