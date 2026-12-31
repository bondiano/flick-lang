//! Committing checked REPL phrases into session scope and undo history.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use super::check::PhraseOwn;
use super::errors::declared_modules;
use super::inline_modules::ExtractedInline;
use super::let_bang::is_internal_binding;
use super::project_scope::{collect_ir_evidence, collect_ir_global_deps, find_compiled_module};
use super::render::{Layout, Name, Space, imported, name_of};
use super::{Phrase, Session, UndoState};
use crate::iface::{Export, Interface, Namespace};
use crate::project::{Compilation, normalize};
use crate::resolve::{Import, declarations, module_syntax};
use crate::source::{FileId, Span};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind;
use crate::types::{builtins, written};

impl Session {
    #[expect(clippy::too_many_arguments, reason = "phrase commit metadata fields")]
    pub(super) fn commit_phrase(
        &mut self,
        path: &Path,
        module: String,
        input: FileId,
        layout: &Layout,
        extras: &[ExtractedInline],
        compilation: &Compilation,
        imports: &[Import],
        brought: Vec<(Name, String, Option<Export>)>,
        def_spans: BTreeMap<Name, Span>,
    ) {
        let compiled = find_compiled_module(compilation, &module);
        let interface = compiled.map_or_default(|m| (*m.interface).clone());
        let child_prefix = format!("{module}.");
        let sub_modules: Vec<Interface> = compilation
            .modules
            .iter()
            .filter(|m| m.name.starts_with(&child_prefix))
            .map(|m| (*m.interface).clone())
            .collect();
        let deps: BTreeSet<(String, String)> =
            compiled.map_or_default(|m| collect_ir_global_deps(&m.ir));
        let evidence = compiled.map_or_default(|m| collect_ir_evidence(&m.ir));
        let mut names: Vec<Export> = interface
            .exports
            .iter()
            .filter(|e| !is_internal_binding(&e.entity.name))
            .cloned()
            .collect();
        self.save_undo_with_extras(path, extras);
        self.clear_failed();
        if let Some(mod_file) = self.file_of(path) {
            self.module_layouts
                .insert(mod_file, (input, layout.clone()));
        }
        for extra in extras {
            if let Some(extra_file) = self.file_of(&extra.path) {
                self.module_layouts
                    .insert(extra_file, (input, extra.layout.clone()));
            }
        }
        let index = self.phrases.len();
        let mut derived_schema = false;
        for export in &names {
            if export.entity.name.ends_with("$schema") {
                derived_schema = true;
            }
            if !export.entity.name.contains('$') {
                (self.scope.names).insert(name_of(export), (index, module.clone()));
            }
            if export.entity.namespace == Namespace::Value {
                self.lost_bindings.remove(&export.entity.name);
            }
        }
        if derived_schema {
            for mod_name in ["Codec", "Schema"] {
                if !self.scope.modules.contains_key(mod_name)
                    && builtins().iter().any(|i| i.module == mod_name)
                {
                    self.scope.modules.insert(mod_name.to_owned(), None);
                }
            }
        }
        for import in imports {
            self.scope
                .modules
                .insert(import.module.clone(), import.alias.clone());
            if !import.plugins.is_empty() {
                let entry = self.scope.plugins.entry(import.module.clone()).or_default();
                for item in &import.plugins {
                    entry.insert(item.name.clone());
                }
            }
        }
        // a module the phrase declares (inline module, functor, application,
        // or alias) is imported under its own name and replaces any earlier
        // module bound to that name
        let declared = def_spans
            .keys()
            .filter(|(space, _)| *space == Space::Module);
        for (_, name) in declared {
            let path = format!("{module}.{name}");
            if find_compiled_module(compilation, &path).is_some() {
                let alias = Some(name.clone());
                self.scope.modules.retain(|_, a| *a != alias);
                self.scope.modules.insert(path, alias);
            }
        }
        for (name, from, export) in brought {
            names.extend(export);
            if name.0 == Space::Value {
                self.lost_bindings.remove(&name.1);
            }
            if !name.1.contains('$') {
                self.scope.names.insert(name, (index, from));
            }
        }
        if let Some(focus) = self.active_module.clone() {
            self.focused_phrases.insert(module.clone(), focus);
        }
        self.phrases.push(Phrase {
            imports_at_entry: self.live_schemes.clone(),
            module,
            input,
            names,
            interface,
            sub_modules,
            def_spans,
            deps,
            evidence,
        });
    }

    pub(super) fn phrase_own(
        &self,
        tree: &Node,
        input: &str,
        file: FileId,
        expression: bool,
    ) -> PhraseOwn {
        let imports = if expression {
            Vec::new()
        } else {
            let mut imports = self.with_ids(module_syntax(tree, input, file)).imports;
            for import in &mut imports {
                let path = written(&import.module);
                import.alias.take_if(|alias| *alias == path);
            }
            imports
        };
        let mut own: BTreeSet<Name> = BTreeSet::new();
        let mut brought: Vec<(Name, String, Option<Export>)> = Vec::new();
        if expression {
            own.insert((Space::Value, "it".to_owned()));
        } else {
            for d in declarations(tree, input, file) {
                own.insert((Space::of(d.namespace), d.name));
            }
            for (m, _) in declared_modules(tree, input, file) {
                own.insert((Space::Module, m));
            }
            // `test` / `suite` plugin declarations expand into a top-level `tests` binding.
            if tree.nodes().any(|n| {
                n.kind == SyntaxKind::PluginDecl
                    && n.child_tokens()
                        .next()
                        .is_some_and(|t| matches!(t.text(input), "suite" | "test"))
            }) {
                own.insert((Space::Value, "tests".to_owned()));
            }
            // External `component <name>` plugin declarations expand into a value binding `<name>`.
            if let Some(rest) = input.trim_start().strip_prefix("component")
                && rest.starts_with(char::is_whitespace)
            {
                let name: String = rest
                    .trim_start()
                    .chars()
                    .take_while(|c| c.is_alphanumeric() || *c == '_')
                    .collect();
                if !name.is_empty() {
                    own.insert((Space::Value, name));
                }
            }
            for import in &imports {
                let exports = self
                    .loaded_module_interface(&import.module)
                    .or_else(|| builtins().iter().find(|i| i.module == import.module))
                    .map_or(&[][..], |i| &i.exports[..]);
                for (name, export) in imported(import, exports) {
                    own.insert(name.clone());
                    brought.push((name, import.module.clone(), export.cloned()));
                }
            }
        }
        PhraseOwn {
            imports,
            own,
            brought,
        }
    }

    pub(super) fn save_undo(&mut self, path: &Path) {
        self.save_undo_with_extras(path, &[]);
    }

    pub(super) fn save_undo_with_extras(&mut self, path: &Path, extras: &[ExtractedInline]) {
        let mut extra_paths = Vec::with_capacity(extras.len());
        let mut extra_mod_files = Vec::with_capacity(extras.len());
        for extra in extras {
            extra_paths.push(normalize(&extra.path));
            if let Some(fid) = self.file_of(&extra.path) {
                extra_mod_files.push(fid);
            }
        }
        self.undo_stack.push(UndoState {
            path: path.to_owned(),
            mod_file: self.file_of(path),
            extra_paths,
            extra_mod_files,
            prev_scope: self.scope.clone(),
            prev_handled_len: self.handled_effects.len(),
            prev_provided_len: self.provided_services.len(),
            prev_phrase_log_len: self.phrase_log.len(),
            prev_lost_bindings: self.lost_bindings.clone(),
            prev_lost_modules: self.lost_modules.clone(),
            prev_lost_only_modules: self.lost_only_modules.clone(),
        });
    }
}
