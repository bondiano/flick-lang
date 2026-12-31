//! What besides the project's modules leads to a built-in module.

use flick_backend::{Descriptor, Entry, Environment, Symbol};
use flick_core::project::Compilation;
use flick_core::{build, ir};
use flick_ir::LangItem;

use crate::commands::build::BuildPlan;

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
