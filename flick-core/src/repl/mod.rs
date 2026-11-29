//! A REPL session without a terminal or a backend. Each input, a phrase,
//! is checked and lowered by the ordinary project pipeline as a module of
//! its own, `Repl.P<n>`, that imports every earlier phrase: a phrase is an
//! ordinary module, so it adds no semantics of its own. A phrase exposes
//! from each earlier one only the names no later one defined again, so the
//! newest definition of a name wins, while what an earlier phrase checked
//! keeps the binding it saw. An expression is the value `it`. A phrase that
//! fails leaves the session as it was.

mod analysis;
mod check;
mod commands;
mod doc_render;
mod errors;
mod fix;
mod holes;
mod holes_scan;
mod holes_unify;
mod inspect;
mod let_bang;
mod pretty;
mod render;
#[cfg(test)]
mod tests;
mod value;

use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

pub use analysis::HandlerStyle;
use analysis::{has_explicit_show, inspect_task};
pub use commands::{AcceptedBg, AcceptedHandle, AcceptedProvide};
pub use doc_render::render_doc_markdown;
use errors::collect_def_spans;
pub use errors::{collapse_repeated_notes, render_diagnostics};
pub use fix::{FailedPhrase, FixPlan, UnsafeFixNote, format_fix_diff, format_fix_report};
pub use let_bang::LetBang;
use let_bang::{has_top_let_bang, is_internal_binding};
pub use pretty::{escape_flick_string, format_printable, format_value};
use render::{Layout, Name, Scope, Space, imported, name_of, starts_declaration};
pub use value::{PrintLimits, PrintOptions, PrintableValue, TypePrintContext};

use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::iface::{Export, Interface, Namespace};
use crate::project::config::Config;
use crate::project::{Compilation, Host, ModuleCache, Project, TargetOverride};
use crate::resolve::{Import, declarations, module_syntax};
use crate::source::{FileId, SourceMap, Span};
use crate::syntax::cst::Node;
use crate::syntax::parse_repl_phrase;
use crate::types::{Type, builtins};

/// One accepted input.
#[derive(Debug, Clone)]
pub struct Phrase {
    /// Its module, `Repl.P<n>`.
    pub module: String,
    /// The input as it was entered, a file of [`Session::sources`].
    pub input: FileId,
    /// The names it brought in, with their types: what it defines, or what
    /// its imports expose.
    pub names: Vec<Export>,
    /// The checked interface of this phrase module (exports, instances, docs).
    pub interface: Interface,
    /// Definition spans placed in `input` (`<repl:N>`), for multi-phrase errors.
    def_spans: BTreeMap<Name, Span>,
}

/// What entering a phrase gave.
pub struct Accepted<'s> {
    pub phrase: &'s Phrase,
    /// The phrase module and every module it imports, lowered.
    pub compilation: Compilation,
    /// Its warnings, placed in the input.
    pub diagnostics: Vec<Diagnostic>,
    /// Whether the phrase was an expression (bound to `it`), rather than declarations.
    pub expression: bool,
    /// Checked/inferred type of `it` when `expression` is true.
    pub value_type: Option<Type>,
    /// Unresolved user effects on `it`, if any.
    pub effects: Vec<String>,
    /// Whether `it` has an `Eff r e a` task type that should be auto-awaited.
    pub is_task: bool,
    /// Result type `a` of `Eff r e a` when `is_task` is true.
    pub ok_type: Option<Type>,
    /// Error row `e` of `Eff r e a` when `is_task` is true and `e` is non-empty.
    pub err_type: Option<Type>,
    /// Optional local binding name of a compiled `T -> String` explicit `Show`
    /// override closure (`__repl_show_fn`) when the result type has a
    /// non-derived `Show` instance.
    pub show_fn: Option<String>,
    /// Present when the phrase was a REPL `let! <pattern> = <expr>` binding.
    pub let_bang: Option<LetBang>,
}

impl Accepted<'_> {
    /// Builds a [`TypePrintContext`] from this phrase's compilation for typed
    /// value extraction (opaque type hiding, alias expansion, constructor args).
    #[must_use]
    pub fn type_print_context(&self) -> TypePrintContext {
        TypePrintContext::from_compilation(&self.compilation, &self.phrase.module)
    }
}

/// Names defined or imported by a phrase, used to avoid re-importing shadowed names.
struct PhraseOwn {
    imports: Vec<Import>,
    own: BTreeSet<Name>,
    brought: Vec<(Name, String, Option<Export>)>,
}

/// Snapshot enabling [`Session::rollback_last`] after a runtime abort/interrupt.
struct UndoState {
    path: PathBuf,
    prev_scope: Scope,
    prev_handled_len: usize,
    prev_provided_len: usize,
}

/// The phrases entered so far and what checking them keeps.
pub struct Session {
    project: Project,
    sources: SourceMap,
    cache: ModuleCache,
    target: Option<TargetOverride>,
    /// The text of each phrase module, by path.
    files: BTreeMap<PathBuf, String>,
    phrases: Vec<Phrase>,
    scope: Scope,
    handled_effects: Vec<String>,
    provided_services: Vec<String>,
    /// Maps each committed phrase module `FileId` to `(input_file, layout)`.
    module_layouts: BTreeMap<FileId, (FileId, Layout)>,
    last_failed: Option<FailedPhrase>,
    last_undo: Option<UndoState>,
    query_counter: usize,
}

impl Default for Session {
    fn default() -> Self {
        Self::new()
    }
}

/// The phrase modules, the only files of a session.
struct Files<'a>(&'a BTreeMap<PathBuf, String>);

impl Host for Files<'_> {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        (self.0.get(path))
            .map(|text| text.clone().into_bytes())
            .ok_or_else(|| ErrorKind::NotFound.into())
    }

    fn display(&self, path: &Path) -> String {
        path.strip_prefix(ROOT)
            .unwrap_or(path)
            .display()
            .to_string()
    }
}

const ROOT: &str = "/repl";

impl Session {
    pub fn new() -> Self {
        let mut sources = SourceMap::default();
        let config_file = sources.add(format!("{ROOT}/flick.toml"), "");
        let project = Project {
            root: PathBuf::from(ROOT),
            config: Config {
                source_dir: ".".to_owned(),
                ..Config::default()
            },
            config_file,
            workspace: None,
        };
        Session {
            project,
            sources,
            cache: ModuleCache::default(),
            target: None,
            files: BTreeMap::new(),
            phrases: Vec::new(),
            scope: Scope::default(),
            handled_effects: Vec::new(),
            provided_services: Vec::new(),
            module_layouts: BTreeMap::new(),
            last_failed: None,
            last_undo: None,
            query_counter: 0,
        }
    }

    pub(super) fn next_query_id(&mut self) -> usize {
        self.query_counter += 1;
        self.query_counter
    }

    /// Creates a session configured to typecheck phrases against `target`
    /// (for example `"vm"` for `vm/native`).
    pub fn with_target(target: impl Into<String>) -> Self {
        let target_name = target.into();
        let mut session = Self::new();
        let rt = (target_name != "vm").then_some(true).or(Some(false));
        session.target = Some(TargetOverride {
            target: Some(target_name),
            target_overridden: true,
            rt,
            skip_backend_check_target: true,
            ..TargetOverride::default()
        });
        session
    }

    /// The inputs and phrase modules, for rendering diagnostics.
    pub fn sources(&self) -> &SourceMap {
        &self.sources
    }

    pub fn phrases(&self) -> &[Phrase] {
        &self.phrases
    }

    pub fn handled_effects(&self) -> &[String] {
        &self.handled_effects
    }

    pub fn provided_services(&self) -> &[String] {
        &self.provided_services
    }

    /// The type of the newest value `name`.
    pub fn value(&self, name: &str) -> Option<&Type> {
        let (phrase, _) = self.scope.names.get(&(Space::Value, name.to_owned()))?;
        (self.phrases[*phrase].names.iter())
            .find(|e| e.entity.name == name && Space::of(e.entity.namespace) == Space::Value)?
            .scheme
            .as_ref()
    }

    /// Reverts the most recently accepted phrase or session command, restoring
    /// `phrases`, `scope`, `files`, and installed effect/service records.
    pub fn rollback_last(&mut self) -> bool {
        let Some(undo) = self.last_undo.take() else {
            return false;
        };
        self.files.remove(&undo.path);
        self.phrases.pop();
        self.scope = undo.prev_scope;
        self.handled_effects.truncate(undo.prev_handled_len);
        self.provided_services.truncate(undo.prev_provided_len);
        true
    }

    /// Checks and lowers `input` against the earlier phrases. On success it
    /// is the newest phrase; its errors are placed in `input`.
    pub fn enter(&mut self, input: &str) -> Result<Accepted<'_>, Vec<Diagnostic>> {
        let n = self.phrases.len() + 1;
        let module = format!("Repl.P{n}");
        let path = PathBuf::from(format!("{ROOT}/Repl/P{n}.fl"));
        let file = self.sources.add(format!("<repl:{n}>"), input);
        let parsed = parse_repl_phrase(input, file);
        if has_top_let_bang(&parsed.tree) {
            if parsed
                .diagnostics
                .iter()
                .any(|d| d.severity == Severity::Error)
            {
                self.record_failed(input, file, &parsed.diagnostics);
                return Err(parsed.diagnostics);
            }
            if let Some(holes) = self.check_expression_holes(input, file, false, &module, &path) {
                self.record_failed(input, file, &holes);
                return Err(holes);
            }
            return self.enter_let_bang(module, &path, file, input, &parsed.tree);
        }
        let expression = !parsed.diagnostics.is_empty() && !starts_declaration(input, file);
        if let Some(holes) = self.check_expression_holes(input, file, expression, &module, &path) {
            self.record_failed(input, file, &holes);
            return Err(holes);
        }
        let PhraseOwn {
            imports,
            own,
            brought,
        } = Self::phrase_own(&parsed.tree, input, file, expression);
        let (layout, placed, mut compilation) =
            self.check_phrase(&module, &path, file, input, expression, &imports, &own)?;
        let value_type = if expression {
            Self::binding_scheme(&compilation, &module, "it")
        } else {
            None
        };
        let task_info = value_type
            .as_ref()
            .and_then(|ty| inspect_task(ty, &self.handled_effects, &self.provided_services));
        let (is_task, ok_type, err_type, effects) = match task_info {
            Some(info) => (true, Some(info.ok_type), info.err_type, info.effects),
            None => (false, None, None, Vec::new()),
        };
        let show_fn = if expression {
            let display_ty = if is_task {
                ok_type.as_ref().or(value_type.as_ref())
            } else {
                value_type.as_ref()
            };
            self.try_compile_explicit_show(
                &path,
                &module,
                &layout,
                display_ty,
                is_task,
                &mut compilation,
            )
        } else {
            None
        };
        let def_spans = collect_def_spans(&parsed.tree, input, file, expression);
        self.commit_phrase(
            &path,
            module,
            file,
            &layout,
            &compilation,
            &imports,
            brought,
            def_spans,
        );
        Ok(Accepted {
            phrase: self.phrases.last().expect("the phrase just entered"),
            compilation,
            diagnostics: placed,
            expression,
            value_type,
            effects,
            is_task,
            ok_type,
            err_type,
            show_fn,
            let_bang: None,
        })
    }

    #[expect(clippy::too_many_arguments, reason = "phrase check context")]
    fn check_phrase(
        &mut self,
        module: &str,
        path: &Path,
        file: FileId,
        input: &str,
        expression: bool,
        imports: &[Import],
        own: &BTreeSet<Name>,
    ) -> Result<(Layout, Vec<Diagnostic>, Compilation), Vec<Diagnostic>> {
        let earlier: Vec<String> = self.phrases.iter().map(|p| p.module.clone()).collect();
        let again: Vec<String> = imports.iter().map(|i| i.module.clone()).collect();
        let head = format!(
            "module {module} exposing (..)\n{}",
            self.scope.imports(&earlier, own, &again)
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
        let (mut layout, mut diagnostics, mut compilation) =
            self.check_and_sign(path, initial_layout);
        // Effectful expressions (such as `Platform.stdout_line "hi"` or `Ask.ask ()`)
        // fail pure module initialization with E001; retry them wrapped in `task { ... }`.
        if expression && self.has_pure_init_error(path, &diagnostics) {
            let task_layout = Layout::task_expression(&head, input, previous_it.as_deref());
            (layout, diagnostics, compilation) = self.check_and_sign(path, task_layout);
        }
        let mut placed = self.place(diagnostics, path, &layout, file);
        self.attach_definition_labels(&mut placed, input, file, expression);
        if placed.iter().any(|d| d.severity == Severity::Error) {
            self.files.remove(path);
            self.record_failed(input, file, &placed);
            return Err(placed);
        }
        Ok((layout, placed, compilation))
    }

    fn phrase_own(tree: &Node, input: &str, file: FileId, expression: bool) -> PhraseOwn {
        let imports = if expression {
            Vec::new()
        } else {
            module_syntax(tree, input, file).imports
        };
        let mut own: BTreeSet<Name> = BTreeSet::new();
        let mut brought: Vec<(Name, String, Option<Export>)> = Vec::new();
        if expression {
            own.insert((Space::Value, "it".to_owned()));
        } else {
            let defined = declarations(tree, input, file).into_iter();
            own.extend(defined.map(|d| (Space::of(d.namespace), d.name)));
            for import in &imports {
                let exports = (builtins().iter())
                    .find(|i| i.module == import.module)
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

    fn try_compile_explicit_show(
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
    fn commit_phrase(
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

    fn save_undo(&mut self, path: &Path) {
        self.last_undo = Some(UndoState {
            path: path.to_owned(),
            prev_scope: self.scope.clone(),
            prev_handled_len: self.handled_effects.len(),
            prev_provided_len: self.provided_services.len(),
        });
    }

    fn binding_scheme(compilation: &Compilation, module: &str, name: &str) -> Option<Type> {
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

    fn input_error(&self, file: FileId, message: String) -> Diagnostic {
        let whole = Span::new(
            file,
            0,
            u32::try_from(self.sources.get(file).text.len()).unwrap_or(0),
        );
        Diagnostic::error(codes::T002, message, whole)
    }

    fn has_pure_init_error(&self, path: &Path, diagnostics: &[Diagnostic]) -> bool {
        let Some(module) = self.file_of(path) else {
            return false;
        };
        diagnostics
            .iter()
            .any(|d| d.code == codes::E001 && d.span.is_some_and(|s| s.file == module))
    }

    fn check_and_sign(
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
}
