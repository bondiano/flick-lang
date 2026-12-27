//! A REPL session without a terminal or a backend. Each input, a phrase,
//! is checked and lowered by the ordinary project pipeline as a module of
//! its own, `Repl.P<n>`, that imports every earlier phrase: a phrase is an
//! ordinary module, so it adds no semantics of its own. A phrase exposes
//! from each earlier one only the names no later one defined again, so the
//! newest definition of a name wins, while what an earlier phrase checked
//! keeps the binding it saw. An expression is the value `it`. A phrase that
//! fails leaves the session as it was.

mod accepted_tests;
#[cfg(not(target_arch = "wasm32"))]
mod affected_tests;
mod analysis;
mod buffer_check;
mod check;
mod commands;
pub mod debug_command;
mod debug_lookup;
mod deps;
mod deps_report;
mod doc_render;
mod errors;
mod fix;
pub mod framing;
mod holes;
mod holes_scan;
mod holes_unify;
#[cfg(feature = "ide")]
pub mod ide;
mod inspect;
mod let_bang;
pub mod links;
pub mod memory_lower;
mod module_ids;
mod phrase_log;
mod pretty;
mod project_attach;
mod project_load;
mod project_scope;
#[cfg(not(target_arch = "wasm32"))]
mod promote;
#[cfg(not(target_arch = "wasm32"))]
mod promote_edit;
mod redef;
mod redef_migrate;
#[cfg(test)]
mod redef_migrate_tests;
mod reload;
mod render;
mod save;
mod save_helpers;
pub mod search;
mod session_host;
#[cfg(test)]
mod tests;
pub mod validate;
mod value;
mod view;
mod watch_cover;
mod watch_views;

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::Arc;

#[cfg(not(target_arch = "wasm32"))]
pub use affected_tests::AffectedTests;
pub use analysis::HandlerStyle;
use analysis::inspect_task;
pub use buffer_check::{BufferDiagnostic, CheckedBuffer, SaveRefusal, SavedBuffer};
use check::PhraseOwn;
pub use commands::{AcceptedBg, AcceptedHandle, AcceptedProvide};
pub use debug_lookup::DebugSource;
pub use deps::{Via, each_reference, item_names};
pub use deps_report::DependencyQuery;
pub use doc_render::render_doc_markdown;
use errors::collect_def_spans;
pub use errors::{collapse_repeated_notes, render_diagnostics};
pub use fix::{FailedPhrase, FixPlan, UnsafeFixNote, format_fix_diff, format_fix_report};
#[cfg(feature = "ide")]
pub use ide::{REPL_TOKEN_TYPES, ReplCompletion};
pub use inspect::{DocSection, format_doc_sections};
pub use let_bang::LetBang;
use let_bang::has_top_let_bang;
pub use links::{DocLink, DocLinkKind};
pub use memory_lower::{
    LoweredProgram, lower_compilation, lower_compilation_against_externals,
    lower_compilation_for_vm_run, prepare_builtin,
};
use phrase_log::classify_declaration_kind;
pub use phrase_log::{LetBangSnapshot, LoggedPhrase, LostBinding, SessionPhraseKind};
pub use pretty::{escape_flick_string, format_printable, format_value, format_value_with_type};
pub use project_attach::AttachedModuleSpec;
use project_load::LoadedModuleState;
pub use project_load::{LoadedFile, LoadedProject, PreparedFile, PreparedProject};
#[cfg(not(target_arch = "wasm32"))]
pub use promote::{PromoteCommand, Promoted};
pub use redef::{
    MigrateCellPlan, MigratedCellTarget, RedefPlan, ValueRedefTarget,
    format_redef_incompatible_report,
};
pub use redef_migrate::split_redef_migration;
pub use reload::{
    DependentPhrase, HotSwapTarget, IncompatibleDef, ProjectRevision, ReloadPlan,
    format_incompatible_report,
};
use render::{Layout, Name, Scope, Space, starts_declaration};
pub use save_helpers::split_fl_declarations;
pub use search::{
    DEFAULT_SEARCH_LIMIT, InterfaceSource, MatchDistance, MatchKind, ModuleOrigin, SearchCache,
    SearchHit, SearchHitKind, SearchIndex, SearchLimit, SearchOutcome, format_search_outcome,
};
pub use validate::{PhraseCompleteness, classify_phrase, continuation_indent};
pub use value::{PrintLimits, PrintOptions, PrintableValue, TypePrintContext};
pub use view::{CheckedView, VIEW_MODULE};
pub use watch_cover::{RevisionPrints, WatchCover, WatchRefresh};
pub use watch_views::{WatchView, WatchViews};

use crate::diagnostics::{Diagnostic, Severity};
use crate::iface::{Export, Interface};
use crate::implicit_packages::STD;
use crate::project::config::Config;
use crate::project::{Compilation, Host, ModuleCache, PackageSelection, Project, TargetOverride};
use crate::source::{FileId, SourceMap, Span};
use crate::syntax::parse_repl_phrase;
use crate::types::{Type, with_uses};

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
    /// External `(module, name)` global dependencies referenced by this phrase's IR.
    deps: BTreeSet<(String, String)>,
    /// The instances of other modules the checker chose for its constraints.
    evidence: BTreeSet<(String, String)>,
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
    /// All effects in the task row (including host/ambient effects), for replay notices.
    pub all_effects: Vec<String>,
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

/// Snapshot enabling [`Session::rollback_last`] after a runtime abort/interrupt
/// or an explicit `drop_last` request.
struct UndoState {
    path: PathBuf,
    mod_file: Option<FileId>,
    prev_scope: Scope,
    prev_handled_len: usize,
    prev_provided_len: usize,
    prev_phrase_log_len: usize,
    prev_lost_bindings: BTreeMap<String, LostBinding>,
    prev_lost_modules: BTreeMap<(String, String), LostBinding>,
    prev_lost_only_modules: BTreeSet<String>,
}

/// The phrases entered so far and what checking them keeps.
pub struct Session {
    project: Project,
    sources: SourceMap,
    cache: ModuleCache,
    target: Option<TargetOverride>,
    /// Optional external host for project files, dependencies, and `:load`.
    external_host: Option<Arc<dyn Host + Send + Sync>>,
    /// True when opened inside a real external Flick project (`flick.toml`).
    has_external_project: bool,
    /// The official packages the phrases see outside a project.
    packages: Vec<&'static str>,
    /// How this session presents package selection outside a project.
    package_selection: PackageSelection,
    /// Project source roots discovered at startup or refreshed on reload.
    project_roots: Vec<PathBuf>,
    /// Standalone `.fl` files added via `:load`.
    loaded_files: Vec<PathBuf>,
    /// Loaded project and `:load`ed modules indexed by module name.
    loaded_modules: BTreeMap<String, LoadedModuleState>,
    /// Monotonic revision of the currently accepted project / `:load`ed modules.
    project_revision: ProjectRevision,
    /// Last committed good source text of each loaded module file, served during
    /// normal phrase checks so unsaved/unreloaded/broken disk edits never leak
    /// into the live session before `:reload` commits.
    pinned_modules: BTreeMap<PathBuf, String>,
    /// Where the host found the project's test files, which `:test` runs.
    test_roots: Vec<PathBuf>,
    /// The test files of the accepted revision, their text in `pinned_modules`.
    accepted_tests: Vec<PathBuf>,
    /// What the accepted revision changed from the one before it.
    #[cfg(not(target_arch = "wasm32"))]
    last_change: Option<affected_tests::RevisionChange>,
    /// The preview `:promote apply` writes.
    #[cfg(not(target_arch = "wasm32"))]
    pending_promotion: Option<promote::Pending>,
    /// Active focused module set by `:module <M>` (exposes its privates read-only).
    active_module: Option<String>,
    /// Per-committed-phrase private-view grants (`Repl.P<n> -> focused_module`)
    /// so earlier phrases entered under `:module <M>` remain valid after `:module -`.
    focused_phrases: BTreeMap<String, String>,
    /// Content/error fingerprint of the last failed `:reload` for once-per-change reporting.
    last_failed_reload_fingerprint: Option<String>,
    /// The text of each phrase module, by path.
    files: BTreeMap<PathBuf, String>,
    phrases: Vec<Phrase>,
    scope: Scope,
    handled_effects: Vec<String>,
    provided_services: Vec<String>,
    /// Maps each committed phrase module `FileId` to `(input_file, layout)`.
    module_layouts: BTreeMap<FileId, (FileId, Layout)>,
    last_failed: Option<FailedPhrase>,
    undo_stack: Vec<UndoState>,
    phrase_offset: usize,
    query_counter: usize,
    extra_interfaces: Vec<(Interface, ModuleOrigin)>,
    search_cache: SearchCache,
    phrase_log: Vec<LoggedPhrase>,
    lost_bindings: BTreeMap<String, LostBinding>,
    lost_modules: BTreeMap<(String, String), LostBinding>,
    lost_only_modules: BTreeSet<String>,
}

impl Default for Session {
    fn default() -> Self {
        Self::new()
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
            external_host: None,
            has_external_project: false,
            packages: with_uses([STD]),
            package_selection: PackageSelection::CliRepl,
            project_roots: Vec::new(),
            loaded_files: Vec::new(),
            loaded_modules: BTreeMap::new(),
            project_revision: ProjectRevision::NONE,
            pinned_modules: BTreeMap::new(),
            test_roots: Vec::new(),
            accepted_tests: Vec::new(),
            #[cfg(not(target_arch = "wasm32"))]
            last_change: None,
            #[cfg(not(target_arch = "wasm32"))]
            pending_promotion: None,
            active_module: None,
            focused_phrases: BTreeMap::new(),
            last_failed_reload_fingerprint: None,
            files: BTreeMap::new(),
            phrases: Vec::new(),
            scope: Scope::default(),
            handled_effects: Vec::new(),
            provided_services: Vec::new(),
            module_layouts: BTreeMap::new(),
            last_failed: None,
            undo_stack: Vec::new(),
            phrase_offset: 0,
            query_counter: 0,
            extra_interfaces: Vec::new(),
            search_cache: SearchCache::default(),
            phrase_log: Vec::new(),
            lost_bindings: BTreeMap::new(),
            lost_modules: BTreeMap::new(),
            lost_only_modules: BTreeSet::new(),
        }
    }

    /// The official packages its modules see whatever a manifest declares:
    /// outside a project, whose manifest the session makes up, its selection.
    pub(super) fn selected_packages(&self) -> Option<&[&'static str]> {
        (!self.has_external_project).then_some(&self.packages[..])
    }

    /// Selects the official packages the phrases see outside a project, with
    /// those they use; a name that is no official package is left out. The
    /// session starts with `std`.
    pub fn select_packages<'a>(&mut self, names: impl IntoIterator<Item = &'a str>) {
        self.packages = with_uses(names);
    }

    /// The official packages the phrases see outside a project.
    #[must_use]
    pub fn selection(&self) -> &[&'static str] {
        &self.packages
    }

    /// Directs package selection and R021 hints to a browser package picker.
    pub fn use_package_picker(&mut self) {
        self.package_selection = PackageSelection::Picker;
    }

    pub(super) fn next_query_id(&mut self) -> usize {
        self.query_counter += 1;
        self.query_counter
    }

    pub(super) fn next_phrase_number(&self) -> usize {
        self.phrase_offset + self.phrases.len() + 1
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

    /// Mutable access to the session's source map for backend emission views.
    pub fn sources_mut(&mut self) -> &mut SourceMap {
        &mut self.sources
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
        let Some(undo) = self.undo_stack.pop() else {
            return false;
        };
        self.files.remove(&undo.path);
        if let Some(mod_file) = undo.mod_file {
            self.module_layouts.remove(&mod_file);
        }
        if let Some(popped) = self.phrases.pop() {
            self.focused_phrases.remove(&popped.module);
        }
        self.scope = undo.prev_scope;
        self.handled_effects.truncate(undo.prev_handled_len);
        self.provided_services.truncate(undo.prev_provided_len);
        self.phrase_log.truncate(undo.prev_phrase_log_len);
        self.lost_bindings = undo.prev_lost_bindings;
        self.lost_modules = undo.prev_lost_modules;
        self.lost_only_modules = undo.prev_lost_only_modules;
        self.clear_failed();
        true
    }

    /// Checks and lowers `input` against the earlier phrases. On success it
    /// is the newest phrase; its errors are placed in `input`.
    pub fn enter(&mut self, input: &str) -> Result<Accepted<'_>, Vec<Diagnostic>> {
        let n = self.next_phrase_number();
        let module = format!("Repl.P{n}");
        let path = self.repl_module_path(&module);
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
        } = self.phrase_own(&parsed.tree, input, file, expression);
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
        let (is_task, ok_type, err_type, effects, all_effects) = match task_info {
            Some(info) => (
                true,
                Some(info.ok_type),
                info.err_type,
                info.effects,
                info.all_effects,
            ),
            None => (false, None, None, Vec::new(), Vec::new()),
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
        let log_kind = if expression {
            SessionPhraseKind::Expression
        } else {
            classify_declaration_kind(&parsed.tree, input, file, &imports)
        };
        let log_module = module.clone();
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
        self.push_phrase_log(log_module, log_kind, input.to_owned(), Vec::new());
        Ok(Accepted {
            phrase: self.phrases.last().expect("the phrase just entered"),
            compilation,
            diagnostics: placed,
            expression,
            value_type,
            effects,
            all_effects,
            is_task,
            ok_type,
            err_type,
            show_fn,
            let_bang: None,
        })
    }
}
