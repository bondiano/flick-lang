//! Report the path from an entry to an unavailable item once per use site.

use super::{Preflight, Unavailable};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::effects::bindings;
use crate::source::Span;
use crate::types::implicit_package_of;

impl Preflight<'_> {
    pub(super) fn report_unavailable(
        &mut self,
        reason: &Unavailable,
        span: Option<Span>,
        from_node: usize,
        leaf: Option<&str>,
    ) {
        if !self.reported_p064.insert((reason.clone(), span)) {
            return;
        }
        let path = self.format_path(from_node, leaf);
        let active = self.env.format_tags();
        let env_name = format!("{}/{}", self.env.backend, self.env.platform);
        let message = match reason {
            Unavailable::ModuleWhen { module, condition } => format!(
                "`{module}` is not available in environment `{env_name}` (requires `{condition}`; active tags: {active}; path: {path})"
            ),
            Unavailable::PackageWhen {
                module,
                package,
                condition,
            } => format!(
                "`{module}` (from package `{package}`) is not available in environment `{env_name}` (requires `{condition}`; active tags: {active}; path: {path})"
            ),
            Unavailable::HostConstructor(symbol) => format!(
                "constructor `{symbol}` is not supported by host `{env_name}` (path: {path})"
            ),
            Unavailable::EffectAdapter { module, item } => format!(
                "`{module}.{item}`{} requires `effect || effect-adapter` (the optional `{}` adapter on JS `rt`, or `[target.js] runtime = \"effect\"`; active tags: {active}; path: {path})",
                self.package_of(module)
                    .map_or_else(String::new, |p| format!(" (from package `{p}`)")),
                bindings::ADAPTER_PREFIX
            ),
        };
        let diag = match span {
            Some(at) => Diagnostic::error(codes::P064, message, at),
            None => Diagnostic::new(codes::P064, Severity::Error, message),
        };
        self.diagnostics.push(diag);
    }

    /// The package of the graph that owns `module`: an official one built
    /// in, or a source package; `None` for the project's own.
    fn package_of(&self, module: &str) -> Option<String> {
        implicit_package_of(module).map(str::to_owned).or_else(|| {
            (self.compilation.modules.iter())
                .find(|m| m.name == module)
                .and_then(|m| m.package.clone())
        })
    }
}
