//! The runner of an app: a module that exports `Main`, the type `main` of
//! each entry has, and `run`, which starts it on its host.

use super::{Loader, Root};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::iface::Namespace;
use crate::plugin::first_party;
use crate::project::module_path;
use crate::resolve::{self, Interface};
use crate::source::Span;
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
            if self.by_name.contains_key(runner) || super::imports::built_in(runner) {
                continue;
            }
            for (_, dir) in self.package_sources() {
                // a package without it is simply not a candidate
                let _ = self.load(&dir.join(module_path(runner)));
            }
        }
    }

    /// The interface of the runner `name`: a module of the program, of an
    /// installed package or a built-in one.
    fn runner_interface(
        &mut self,
        name: &str,
        interfaces: &[Option<Interface>],
    ) -> Option<Interface> {
        if let Some(&i) = self.by_name.get(name) {
            return interfaces.get(i).cloned().flatten();
        }
        if let Some(interface) = self.from_packages.get(name) {
            return Some(interface.clone());
        }
        let interface = self.builtins().iter().find(|i| i.module == name)?.clone();
        self.from_packages
            .insert(name.to_owned(), interface.clone());
        Some(interface)
    }

    /// P026 unless `main` of `module`, at `main_at`, has the type `Main` of
    /// the runner `runner`, named at `runner_at`: the checker decides, on a
    /// module that binds the one to the other.
    pub(super) fn check_runner(
        &mut self,
        module: &str,
        main_at: Span,
        (runner, runner_at): (&str, Span),
        interfaces: &[Option<Interface>],
    ) {
        let error = |message: String, at: Span| Diagnostic::error(codes::P026, message, at);
        let seen = self.packages_of(&Root::Source);
        if let Err(Some(owner)) = first_party::applies(seen.as_deref(), runner) {
            let message = format!(
                "runner `{runner}` belongs to the package `{owner}`, which is not declared"
            );
            let undeclared = self.undeclared_by_project(owner, message, runner_at);
            self.diagnostics.push(undeclared);
            return;
        }
        let Some(interface) = self.runner_interface(runner, interfaces) else {
            let message = format!(
                "runner `{runner}` not found: a built-in runner module, or a module of the program or of an installed package"
            );
            self.diagnostics.push(error(message, runner_at));
            return;
        };
        let Some(expected) = interface
            .find(Namespace::Type, "Main")
            .filter(|_| interface.exports_value("run"))
        else {
            let message = format!("runner `{runner}` does not export `Main` and `run`");
            self.diagnostics.push(error(message, runner_at));
            return;
        };
        let shown = match expected.definition.as_ref().map(|d| &d.form) {
            Some(Form::Alias { body, .. }) => format!(", `{}`", show_type(body)),
            _ => String::new(),
        };
        let text = format!(
            "module Flick.Runner exposing (check)\n\nimport {runner}\nimport {module}\n\ncheck : {runner}.Main\nlet check = {module}.main\n"
        );
        let file = self.sources.add(format!("<runner {runner}>"), text);
        let text = &self.sources.get(file).text;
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
        let lookup = |name: &str| match self.by_name.get(name) {
            Some(&i) => interfaces.get(i).cloned().flatten(),
            None => self.from_packages.get(name).cloned(),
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
        if let Some(problem) = diagnostics.iter().find(|d| d.severity == Severity::Error) {
            let message = format!(
                "entry `main` is not a `{runner}.Main`{shown}: {}",
                problem.message
            );
            self.diagnostics.push(error(message, main_at));
        }
    }
}
