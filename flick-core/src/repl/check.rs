use std::collections::BTreeSet;
use std::path::Path;

use super::Session;
use super::analysis::has_explicit_show;
use super::inline_modules::ExtractedInline;
use super::project_scope::find_compiled_module;
use super::render::{Layout, Name, Space};
use super::value::TypePrintContext;
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::iface::{Export, Namespace};
use crate::ir::ItemKind;
use crate::project::{Compilation, Host, ModuleCache, TargetOverride, normalize};
use crate::resolve::Import;
use crate::source::{FileId, Span};
use crate::types::Type;

/// Result of checking a REPL phrase: final layout, extracted inline modules,
/// placed diagnostics, and lowered compilation.
pub(super) type CheckedPhrase = (Layout, Vec<ExtractedInline>, Vec<Diagnostic>, Compilation);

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
        self.place_with_extras(diagnostics, path, layout, &[], input)
    }

    fn layout_for_file<'a>(
        &self,
        file: FileId,
        module: FileId,
        layout: &'a Layout,
        extras: &'a [ExtractedInline],
    ) -> Option<&'a Layout> {
        if file == module {
            return Some(layout);
        }
        for extra in extras {
            if self.file_of(&extra.path) == Some(file) {
                return Some(&extra.layout);
            }
        }
        None
    }

    pub(super) fn place_with_extras(
        &self,
        diagnostics: Vec<Diagnostic>,
        path: &Path,
        layout: &Layout,
        extras: &[ExtractedInline],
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
            if let Some(span) = d.span {
                if let Some(target_layout) = self.layout_for_file(span.file, module, layout, extras)
                {
                    match target_layout.place(span, input) {
                        Some(span) => d.span = Some(span),
                        None if d.severity == Severity::Error => d.span = Some(whole),
                        None => continue,
                    }
                } else if d.severity == Severity::Error
                    && member_source(&self.sources.get(span.file).path, &phrase)
                {
                    // the loader writes the phrase's modules out as sources of their
                    // own; an error there fails the phrase, once per message
                    if placed
                        .iter()
                        .any(|p| p.code == d.code && p.message == d.message)
                    {
                        continue;
                    }
                    d.span = Some(whole);
                } else {
                    continue;
                }
            }
            self.scrub_repl_module_names(&mut d, extras);
            let mut related = Vec::with_capacity(d.related.len());
            for mut r in d.related {
                let mapped = self
                    .layout_for_file(r.span.file, module, layout, extras)
                    .map_or_else(
                        || self.place_span_any(r.span, module, layout, input),
                        |l| l.place(r.span, input),
                    );
                if let Some(s) = mapped {
                    r.span = s;
                    related.push(r);
                }
            }
            d.related = related;
            let mut fixes = Vec::with_capacity(d.fixes.len());
            for mut f in d.fixes {
                let mut ok = true;
                for e in &mut f.edits {
                    if let Some(l) = self.layout_for_file(e.span.file, module, layout, extras) {
                        if let Some(s) = l.place(e.span, input) {
                            e.span = s;
                        } else {
                            ok = false;
                            break;
                        }
                    } else if e.span.file != input {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    fixes.push(f);
                }
            }
            d.fixes = fixes;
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
        layout: Layout,
        target_override: Option<&TargetOverride>,
        external_cache: Option<&mut ModuleCache>,
    ) -> (Layout, Vec<Diagnostic>, Compilation) {
        let mut empty = Vec::new();
        self.check_and_sign_with_extras(path, layout, &mut empty, target_override, external_cache)
    }

    pub(super) fn check_and_sign_with_extras(
        &mut self,
        path: &Path,
        mut layout: Layout,
        extras: &mut [ExtractedInline],
        target_override: Option<&TargetOverride>,
        mut external_cache: Option<&mut ModuleCache>,
    ) -> (Layout, Vec<Diagnostic>, Compilation) {
        for extra in extras.iter() {
            self.files
                .insert(normalize(&extra.path), extra.layout.text.clone());
        }
        let (mut diagnostics, mut compilation) = self.check_with(
            path,
            &layout.text,
            target_override,
            external_cache.as_deref_mut(),
        );
        for extra in extras.iter() {
            self.suppress_signature_cascades(&extra.path, &mut diagnostics);
        }
        // a function needs a signature: the one the checker inferred is written
        let mut recheck = false;
        if let Some(signed) = self.signed(&layout, path, &diagnostics) {
            layout = signed;
            recheck = true;
        }
        for extra in extras.iter_mut() {
            if let Some(signed) = self.signed(&extra.layout, &extra.path, &diagnostics) {
                extra.layout = signed;
                self.files
                    .insert(normalize(&extra.path), extra.layout.text.clone());
                recheck = true;
            }
        }
        if recheck {
            (diagnostics, compilation) =
                self.check_with(path, &layout.text, target_override, external_cache);
            for extra in extras.iter() {
                self.suppress_signature_cascades(&extra.path, &mut diagnostics);
            }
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
    ) -> Result<CheckedPhrase, Vec<Diagnostic>> {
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
    ) -> Result<CheckedPhrase, Vec<Diagnostic>> {
        let head = format!(
            "module {module} exposing (..)\n{}",
            self.scope_imports(own, imports)
        );
        let previous_it = self
            .scope
            .names
            .get(&(Space::Value, "it".to_owned()))
            .map(|(_, m)| m.clone());
        let (initial_layout, mut extras) = if expression {
            (
                Layout::expression(&head, input, previous_it.as_deref()),
                Vec::new(),
            )
        } else if let Some(pair) = self.extract_inline_modules(module, &head, input, file) {
            pair
        } else {
            (Layout::declarations(&head, input), Vec::new())
        };
        let (mut layout, mut diagnostics, mut compilation) = self.check_and_sign_with_extras(
            path,
            initial_layout,
            &mut extras,
            target_override,
            external_cache.as_deref_mut(),
        );
        // Effectful expressions (such as `Platform.stdout_line "hi"` or `Ask.ask ()`)
        // fail pure module initialization with E001; retry them wrapped in `task { ... }`.
        if expression && self.has_pure_init_error(path, &diagnostics) {
            let task_layout = Layout::task_expression(&head, input, previous_it.as_deref());
            (layout, diagnostics, compilation) = self.check_and_sign_with(
                path,
                task_layout,
                target_override,
                external_cache.as_deref_mut(),
            );
        }
        let mut placed = self.place_with_extras(diagnostics, path, &layout, &extras, file);
        self.attach_definition_labels(&mut placed, input, file, expression);
        if placed.iter().any(|d| d.severity == Severity::Error) {
            self.files.remove(path);
            for extra in &extras {
                self.files.remove(&normalize(&extra.path));
            }
            let again = self.defined_again(&placed, own);
            if !again.is_empty() {
                let own = own.iter().cloned().chain(again).collect();
                return self.check_phrase_inner(
                    module,
                    path,
                    file,
                    input,
                    expression,
                    imports,
                    &own,
                    target_override,
                    external_cache,
                );
            }
            return Err(placed);
        }
        Ok((layout, extras, placed, compilation))
    }

    /// The names of earlier phrases that the code of a plugin's block defines
    /// again. Only its expansion knows them, so a check finds them.
    fn defined_again(&self, placed: &[Diagnostic], own: &BTreeSet<Name>) -> Vec<Name> {
        (placed.iter())
            .filter(|d| d.code == codes::R009)
            .filter_map(|d| d.message.split('`').nth(1))
            .flat_map(|name| [Space::Value, Space::Con].map(|space| (space, name.to_owned())))
            .filter(|name| self.scope.names.contains_key(name) && !own.contains(name))
            .collect()
    }

    fn scrub_repl_module_names(&self, diag: &mut Diagnostic, extras: &[ExtractedInline]) {
        if !diag.message.contains("Repl.P") {
            return;
        }
        for (module, alias) in &self.scope.modules {
            if module.starts_with("Repl.P")
                && let Some(alias) = alias
            {
                diag.message = diag.message.replace(module, alias);
            }
        }
        for extra in extras {
            diag.message = diag.message.replace(&extra.module, &extra.local);
        }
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
