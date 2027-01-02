//! The runner of an app: a module that exports `Main`, the type `main` of
//! each entry has, and `run`, which starts it on its host.

use super::{Loader, Root, Shared};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::iface::Namespace;
use crate::plugin::first_party;
use crate::project::module_path;
use crate::resolve;
use crate::source::{SourceMap, Span};
use crate::types::{Form, Watched, show_type};
use crate::{syntax, types};

impl Loader<'_> {
    /// Loads the runner each entry of the project names from the source
    /// packages that have it: a runner is a dependency root of its entry
    /// even where no module imports it. A built-in runner is checked
    /// against the declared packages instead.
    pub(super) fn load_runners(&mut self) {
        let Some(project) = self.project else {
            return;
        };
        let mut runners: Vec<&str> = (project.config.entries.iter())
            .filter_map(|e| e.runner.as_ref().map(|(r, _)| r.as_str()))
            .collect();
        runners.sort_unstable();
        runners.dedup();
        for runner in runners {
            if self.by_name.contains_key(runner) {
                continue;
            }
            for dir in self.sources_of(runner) {
                // a package without it is simply not a candidate
                let _ = self.load(&dir.join(module_path(runner)));
            }
        }
    }

    /// The interface of the built-in module `name`, which the run may not
    /// have taken in.
    pub(super) fn built_in(&self, name: &str) -> Option<Shared> {
        let found = self.builtins().iter().find(|i| i.module == name);
        found
            .filter(|_| !self.by_name.contains_key(name))
            .map(Shared::BuiltIn)
    }

    /// P026 unless `main` of `module`, at `main_at`, has the type `Main` of
    /// the runner `runner`, named at `runner_at`: the checker decides, on a
    /// module that binds the one to the other.
    pub(super) fn check_runner(
        &self,
        module: &str,
        main_at: Span,
        (runner, runner_at): (&str, Span),
        interfaces: &dyn Fn(&str) -> Option<Shared>,
    ) -> Option<Diagnostic> {
        let error = |message: String, at: Span| Some(Diagnostic::error(codes::P026, message, at));
        let seen = self.packages_of(&Root::Source);
        if let Err(Some(owner)) = first_party::applies(Some(&seen), runner) {
            let message = format!(
                "runner `{runner}` belongs to the package `{owner}`, which is not declared"
            );
            return Some(self.undeclared_by_project(owner, message, runner_at));
        }
        let Some(interface) = interfaces(runner).or_else(|| self.built_in(runner)) else {
            let message = format!(
                "runner `{runner}` not found: a built-in runner module, or a module of the program or of an installed package"
            );
            return error(message, runner_at);
        };
        let Some(expected) = interface
            .find(Namespace::Type, "Main")
            .filter(|_| interface.exports_value("run"))
        else {
            let message = format!("runner `{runner}` does not export `Main` and `run`");
            return error(message, runner_at);
        };
        let shown = match expected.definition.as_ref().map(|d| &d.form) {
            Some(Form::Alias { body, .. }) => format!(", `{}`", show_type(body)),
            _ => String::new(),
        };
        let text = format!(
            "module Flick.Runner exposing (check)\n\nimport {runner}\nimport {module}\n\ncheck : {runner}.Main\nlet check = {module}.main\n"
        );
        let mut sources = SourceMap::default();
        let file = sources.add(format!("<runner {runner}>"), text);
        let text = &sources.get(file).text;
        let parse = syntax::parse(text, file);
        let syntax = resolve::module_syntax(&parse.tree, text, file);
        let checked = resolve::Module {
            name: "Flick.Runner",
            file,
            text,
            tree: &parse.tree,
            syntax: &syntax,
            generated: resolve::NO_GENERATED,
        };
        let lookup = |name: &str| {
            let found = interfaces(name).or_else(|| self.built_in(name).filter(|_| name == runner));
            found.map(|interface| (*interface).clone())
        };
        let (mut interface, mut diagnostics) = resolve::resolve(&checked, &lookup);
        let options = types::Options {
            local: &|_| false,
            limits: types::Limits::default(),
            no_let_assert: false,
            thresholds: types::Thresholds::default(),
            watched: Watched::none(),
            stages_by_class: self.stages_by_class,
            foreign_backend: &self.env_ctx.foreign_backend,
            validate_foreign_metadata: self.env_ctx.validate_foreign_metadata,
            native_overrides: Some(self.env_ctx.native_overrides()),
            plugin_attributes: &self.plugin_attributes,
        };
        diagnostics.extend(types::check(
            &checked,
            &lookup,
            self.builtins(),
            options,
            &mut interface,
        ));
        let problem = diagnostics.iter().find(|d| d.severity == Severity::Error)?;
        let message = format!(
            "entry `main` is not a `{runner}.Main`{shown}: {}",
            problem.message
        );
        error(message, main_at)
    }
}
