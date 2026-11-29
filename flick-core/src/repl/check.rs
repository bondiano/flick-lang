use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use super::analysis::has_explicit_show;
use super::let_bang::is_internal_binding;
use super::render::{Layout, Name, name_of};
use super::value::TypePrintContext;
use super::{Files, Phrase, ROOT, Session};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::iface::{Export, Namespace};
use crate::project::{Compilation, Host, TargetOverride, compile_for, compile_with};
use crate::resolve::Import;
use crate::source::{FileId, Span};
use crate::types::Type;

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
        let path = PathBuf::from(format!("{ROOT}/{rel_path}"));
        self.files.insert(path, text.into());
    }

    /// Checks and lowers the phrase module at `path` and what it imports.
    pub(super) fn check(&mut self, path: &Path, text: &str) -> (Vec<Diagnostic>, Compilation) {
        self.files.insert(path.to_owned(), text.to_owned());
        let roots = [path.to_owned()];
        let host = Files(&self.files);
        let (diagnostics, compilation, _) = if let Some(target) = self.target.as_ref() {
            compile_for(
                &host,
                &mut self.sources,
                Some(&self.project),
                &roots,
                None,
                Some(target),
                Some(&mut self.cache),
            )
        } else {
            compile_with(
                &host,
                &mut self.sources,
                Some(&self.project),
                &roots,
                None,
                None,
                Some(&mut self.cache),
            )
        };
        (diagnostics, compilation)
    }

    /// The file the last check read for the phrase module at `path`.
    pub(super) fn file_of(&self, path: &Path) -> Option<FileId> {
        let shown = Files(&self.files).display(path);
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
        let mut placed = Vec::new();
        for mut d in diagnostics {
            match d.span {
                Some(span) if span.file == module => match layout.place(span, input) {
                    Some(span) => d.span = Some(span),
                    None if d.severity == Severity::Error => d.span = Some(whole),
                    None => continue,
                },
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
        mut layout: Layout,
    ) -> (Layout, Vec<Diagnostic>, Compilation) {
        let (mut diagnostics, mut compilation) = self.check(path, &layout.text);
        // a function needs a signature: the one the checker inferred is written
        if let Some(signed) = self.signed(&layout, path, &diagnostics) {
            layout = signed;
            (diagnostics, compilation) = self.check(path, &layout.text);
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
        if show_diags.iter().any(|d| d.severity == Severity::Error) {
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
        let interface = compilation
            .modules
            .iter()
            .find(|m| m.name == module)
            .map_or_default(|m| m.interface.clone());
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
        }
        for import in imports {
            self.scope
                .modules
                .insert(import.module.clone(), import.alias.clone());
        }
        for (name, from, export) in brought {
            names.extend(export);
            self.scope.names.insert(name, (index, from));
        }
        self.phrases.push(Phrase {
            module,
            input,
            names,
            interface,
            def_spans,
        });
    }
}
