use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use super::analysis::has_explicit_show;
use super::errors::declared_modules;
use super::let_bang::is_internal_binding;
use super::project_scope::{collect_ir_evidence, collect_ir_global_deps, find_compiled_module};
use super::render::{Layout, Name, Space, imported, name_of};
use super::value::TypePrintContext;
use super::{Phrase, Session, UndoState};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::iface::{Export, Namespace};
use crate::ir::ItemKind;
use crate::project::{Compilation, Host, ModuleCache, TargetOverride, normalize};
use crate::resolve::{Import, declarations, module_syntax};
use crate::source::{FileId, Span};
use crate::syntax::cst::Node;
use crate::types::{Type, builtins, written};

/// Names defined or imported by a phrase, used to avoid re-importing shadowed names.
pub(super) struct PhraseOwn {
    pub(super) imports: Vec<Import>,
    pub(super) own: BTreeSet<Name>,
    pub(super) brought: Vec<(Name, String, Option<Export>)>,
}

impl Session {
    /// Creates a session configured to typecheck phrases against an explicit
    /// [`TargetOverride`] (carrying backend descriptor tags and resolved options).
    #[must_use]
    pub fn with_target_override(target: TargetOverride) -> Self {
        let mut session = Self::new();
        session.target = Some(target);
        session
    }

    /// Registers an auxiliary module source file at `rel_path` (e.g. `"Wow/Api.fl"`)
    /// inside the in-memory session workspace so phrases can import it.
    pub fn add_file(&mut self, rel_path: &str, text: impl Into<String>) {
        let path = normalize(&self.project.source_root().join(rel_path));
        self.files.insert(path, text.into());
    }

    /// Checks and lowers the phrase module at `path` and what it imports.
    pub(super) fn check_with(
        &mut self,
        path: &Path,
        text: &str,
        target_override: Option<&TargetOverride>,
        external_cache: Option<&mut ModuleCache>,
    ) -> (Vec<Diagnostic>, Compilation) {
        let normalized = normalize(path);
        self.files.insert(normalized.clone(), text.to_owned());
        let mut roots = vec![normalized];
        for extra in self.tracked_roots() {
            if !roots.contains(&extra) {
                roots.push(extra);
            }
        }
        let (mut diagnostics, compilation) = if let Some(cache) = external_cache {
            self.compile_roots_with(&roots, target_override, cache, true, None)
        } else {
            self.compile_roots(&roots, true, true)
        };
        self.suppress_signature_cascades(path, &mut diagnostics);
        (diagnostics, compilation)
    }

    /// The file the last check read for the phrase module at `path`.
    pub(super) fn file_of(&self, path: &Path) -> Option<FileId> {
        let shown = self.session_host().display(path);
        let index = (self.sources.files().enumerate())
            .filter(|(_, f)| f.path == shown)
            .last()?
            .0;
        Some(FileId::new(u32::try_from(index).ok()?))
    }

    /// `layout` with the signature each function without one was inferred,
    /// when every such function has one.
    pub(super) fn signed(
        &self,
        layout: &Layout,
        path: &Path,
        diagnostics: &[Diagnostic],
    ) -> Option<Layout> {
        let module = self.file_of(path)?;
        let unsigned: Vec<&Diagnostic> = (diagnostics.iter())
            .filter(|d| d.code == codes::T004 && d.span.is_some_and(|s| s.file == module))
            .collect();
        if unsigned.is_empty() {
            return None;
        }
        let mut inserts = Vec::new();
        for diagnostic in unsigned {
            // the fix is not safe in a file, where a signature can pin a type
            // other code relies on being inferred; a phrase is checked once,
            // with the very type the checker inferred for it
            let fix = diagnostic.fixes.iter().find(|f| !f.edits.is_empty())?;
            for edit in &fix.edits {
                if edit.span.start != edit.span.end || edit.span.file != module {
                    return None;
                }
                inserts.push((edit.span.start, edit.replacement.clone()));
            }
        }
        Some(layout.inserted(&inserts))
    }

    /// `diagnostics` of the phrase module placed in `input`: one in a
    /// generated part is dropped, or, if an error, put on the whole input.
    /// Those of earlier phrases, which a check reports again, are dropped.
    pub(super) fn place(
        &self,
        diagnostics: Vec<Diagnostic>,
        path: &Path,
        layout: &Layout,
        input: FileId,
    ) -> Vec<Diagnostic> {
        let Some(module) = self.file_of(path) else {
            return diagnostics;
        };
        let whole = Span::new(
            input,
            0,
            u32::try_from(self.sources.get(input).text.len()).unwrap_or(0),
        );
        let phrase = self.sources.get(module).path.trim_end_matches(".fl");
        let phrase = phrase.replace('/', ".");
        let mut placed: Vec<Diagnostic> = Vec::new();
        for mut d in diagnostics {
            match d.span {
                Some(span) if span.file == module => match layout.place(span, input) {
                    Some(span) => d.span = Some(span),
                    None if d.severity == Severity::Error => d.span = Some(whole),
                    None => continue,
                },
                // the loader writes the phrase's modules out as sources of their
                // own; an error there fails the phrase, once per message
                Some(span)
                    if d.severity == Severity::Error
                        && member_source(&self.sources.get(span.file).path, &phrase) =>
                {
                    if placed
                        .iter()
                        .any(|p| p.code == d.code && p.message == d.message)
                    {
                        continue;
                    }
                    d.span = Some(whole);
                }
                Some(_) => continue,
                None => {}
            }
            d.related.retain_mut(|r| {
                self.place_span_any(r.span, module, layout, input)
                    .map(|s| r.span = s)
                    .is_some()
            });
            d.fixes.retain_mut(|f| {
                f.edits.iter_mut().all(|e| {
                    if e.span.file == module {
                        layout.place(e.span, input).map(|s| e.span = s).is_some()
                    } else {
                        e.span.file == input
                    }
                })
            });
            placed.push(d);
        }
        placed
    }

    pub(super) fn binding_scheme(
        compilation: &Compilation,
        module: &str,
        name: &str,
    ) -> Option<Type> {
        compilation
            .modules
            .iter()
            .find(|m| m.name == module)?
            .interface
            .exports
            .iter()
            .find(|e| e.entity.name == name && e.entity.namespace == Namespace::Value)
            .and_then(|e| e.scheme.clone())
    }

    pub(super) fn input_error(&self, file: FileId, message: String) -> Diagnostic {
        let whole = Span::new(
            file,
            0,
            u32::try_from(self.sources.get(file).text.len()).unwrap_or(0),
        );
        Diagnostic::error(codes::T002, message, whole)
    }

    pub(super) fn has_pure_init_error(&self, path: &Path, diagnostics: &[Diagnostic]) -> bool {
        let Some(module) = self.file_of(path) else {
            return false;
        };
        diagnostics
            .iter()
            .any(|d| d.code == codes::E001 && d.span.is_some_and(|s| s.file == module))
    }

    pub(super) fn check_and_sign(
        &mut self,
        path: &Path,
        layout: Layout,
    ) -> (Layout, Vec<Diagnostic>, Compilation) {
        self.check_and_sign_with(path, layout, None, None)
    }

    pub(super) fn check_and_sign_with(
        &mut self,
        path: &Path,
        mut layout: Layout,
        target_override: Option<&TargetOverride>,
        mut external_cache: Option<&mut ModuleCache>,
    ) -> (Layout, Vec<Diagnostic>, Compilation) {
        let (mut diagnostics, mut compilation) = self.check_with(
            path,
            &layout.text,
            target_override,
            external_cache.as_deref_mut(),
        );
        // a function needs a signature: the one the checker inferred is written
        if let Some(signed) = self.signed(&layout, path, &diagnostics) {
            layout = signed;
            (diagnostics, compilation) =
                self.check_with(path, &layout.text, target_override, external_cache);
        }
        (layout, diagnostics, compilation)
    }

    pub(super) fn try_compile_explicit_show(
        &mut self,
        path: &Path,
        module: &str,
        layout: &Layout,
        display_ty: Option<&Type>,
        is_task: bool,
        compilation: &mut Compilation,
    ) -> Option<String> {
        const SHOW_HELPER: &str = "__repl_show_helper";
        const SHOW_FN: &str = "__repl_show_fn";
        let ty = display_ty?;
        let type_ctx = TypePrintContext::from_compilation(compilation, module);
        if !has_explicit_show(compilation, &type_ctx, ty) {
            return None;
        }
        let show_layout = layout.with_show_fn(SHOW_HELPER, SHOW_FN, is_task);
        let (_, show_diags, show_comp) = self.check_and_sign(path, show_layout);
        let show_fn_unusable = show_diags.iter().any(|d| d.severity == Severity::Error)
            || find_compiled_module(&show_comp, module).is_none_or(|compiled| {
                compiled.ir.items.iter().any(|item| {
                    matches!(
                        &item.kind,
                        ItemKind::Value { name, dicts, .. }
                            if name == SHOW_FN && !dicts.is_empty()
                    )
                })
            });
        if show_fn_unusable {
            self.files.insert(path.to_owned(), layout.text.clone());
            None
        } else {
            *compilation = show_comp;
            Some(SHOW_FN.to_owned())
        }
    }

    #[expect(clippy::too_many_arguments, reason = "phrase commit metadata fields")]
    pub(super) fn commit_phrase(
        &mut self,
        path: &Path,
        module: String,
        input: FileId,
        layout: &Layout,
        compilation: &Compilation,
        imports: &[Import],
        brought: Vec<(Name, String, Option<Export>)>,
        def_spans: BTreeMap<Name, Span>,
    ) {
        let compiled = find_compiled_module(compilation, &module);
        let interface = compiled.map_or_default(|m| m.interface.clone());
        let deps: BTreeSet<(String, String)> =
            compiled.map_or_default(|m| collect_ir_global_deps(&m.ir));
        let evidence = compiled.map_or_default(|m| collect_ir_evidence(&m.ir));
        let mut names: Vec<Export> = interface
            .exports
            .iter()
            .filter(|e| !is_internal_binding(&e.entity.name))
            .cloned()
            .collect();
        self.save_undo(path);
        self.clear_failed();
        if let Some(mod_file) = self.file_of(path) {
            self.module_layouts
                .insert(mod_file, (input, layout.clone()));
        }
        let index = self.phrases.len();
        for export in &names {
            (self.scope.names).insert(name_of(export), (index, module.clone()));
            if export.entity.namespace == Namespace::Value {
                self.lost_bindings.remove(&export.entity.name);
            }
        }
        for import in imports {
            self.scope
                .modules
                .insert(import.module.clone(), import.alias.clone());
        }
        // a module the phrase declares is imported under its own name, and
        // replaces whatever an earlier phrase bound to that name; an inline
        // module compiles into the phrase itself and stays private to it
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
            if name.0 == super::render::Space::Value {
                self.lost_bindings.remove(&name.1);
            }
            self.scope.names.insert(name, (index, from));
        }
        if let Some(focus) = self.active_module.clone() {
            self.focused_phrases.insert(module.clone(), focus);
        }
        self.phrases.push(Phrase {
            module,
            input,
            names,
            interface,
            def_spans,
            deps,
            evidence,
        });
    }

    #[expect(clippy::too_many_arguments, reason = "phrase check context")]
    pub(super) fn check_phrase(
        &mut self,
        module: &str,
        path: &Path,
        file: FileId,
        input: &str,
        expression: bool,
        imports: &[Import],
        own: &BTreeSet<Name>,
    ) -> Result<(Layout, Vec<Diagnostic>, Compilation), Vec<Diagnostic>> {
        match self.check_phrase_inner(
            module, path, file, input, expression, imports, own, None, None,
        ) {
            Ok(res) => Ok(res),
            Err(placed) => {
                self.record_failed(input, file, &placed);
                Err(placed)
            }
        }
    }

    #[expect(clippy::too_many_arguments, reason = "phrase check context")]
    pub(super) fn check_phrase_inner(
        &mut self,
        module: &str,
        path: &Path,
        file: FileId,
        input: &str,
        expression: bool,
        imports: &[Import],
        own: &BTreeSet<Name>,
        target_override: Option<&TargetOverride>,
        mut external_cache: Option<&mut ModuleCache>,
    ) -> Result<(Layout, Vec<Diagnostic>, Compilation), Vec<Diagnostic>> {
        let again: Vec<String> = imports.iter().map(|i| i.module.clone()).collect();
        let head = format!(
            "module {module} exposing (..)\n{}",
            self.scope_imports(own, &again)
        );
        let previous_it = self
            .scope
            .names
            .get(&(Space::Value, "it".to_owned()))
            .map(|(_, m)| m.clone());
        let initial_layout = if expression {
            Layout::expression(&head, input, previous_it.as_deref())
        } else {
            Layout::declarations(&head, input)
        };
        let (mut layout, mut diagnostics, mut compilation) = self.check_and_sign_with(
            path,
            initial_layout,
            target_override,
            external_cache.as_deref_mut(),
        );
        // Effectful expressions (such as `Platform.stdout_line "hi"` or `Ask.ask ()`)
        // fail pure module initialization with E001; retry them wrapped in `task { ... }`.
        if expression && self.has_pure_init_error(path, &diagnostics) {
            let task_layout = Layout::task_expression(&head, input, previous_it.as_deref());
            (layout, diagnostics, compilation) =
                self.check_and_sign_with(path, task_layout, target_override, external_cache);
        }
        let mut placed = self.place(diagnostics, path, &layout, file);
        self.attach_definition_labels(&mut placed, input, file, expression);
        if placed.iter().any(|d| d.severity == Severity::Error) {
            self.files.remove(path);
            return Err(placed);
        }
        Ok((layout, placed, compilation))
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
            let defined = declarations(tree, input, file).into_iter();
            own.extend(defined.map(|d| (Space::of(d.namespace), d.name)));
            let modules = declared_modules(tree, input, file).into_iter();
            own.extend(modules.map(|(m, _)| (Space::Module, m)));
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
        self.undo_stack.push(UndoState {
            path: path.to_owned(),
            mod_file: self.file_of(path),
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

/// Whether `path` names a source the loader wrote for a module that the
/// phrase module `phrase` declares, such as `<module Repl.P4.Make>`.
fn member_source(path: &str, phrase: &str) -> bool {
    ["<module ", "<parameterized module "].iter().any(|head| {
        (path.strip_prefix(head))
            .and_then(|rest| rest.strip_prefix(phrase))
            .is_some_and(|rest| rest.starts_with('.'))
    })
}
