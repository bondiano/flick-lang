use std::collections::BTreeMap;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use super::{accept, redefine, reject, shown, type_of};
use crate::project::{Config, Host, Project, normalize};
use crate::repl::{ProjectRevision, ReloadPlan, Session, format_incompatible_report};
use crate::source::SourceMap;
use crate::types::show_signature;

#[derive(Clone, Default)]
pub(super) struct MemHost {
    files: Arc<Mutex<BTreeMap<PathBuf, String>>>,
}

impl MemHost {
    pub(super) fn set(&self, path: impl AsRef<Path>, text: impl Into<String>) {
        self.files
            .lock()
            .expect("lock mem host")
            .insert(normalize(path.as_ref()), text.into());
    }

    pub(super) fn get(&self, path: impl AsRef<Path>) -> String {
        let files = self.files.lock().expect("lock mem host");
        files[&normalize(path.as_ref())].clone()
    }
}

impl Host for MemHost {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        let key = normalize(path);
        self.files
            .lock()
            .expect("lock mem host")
            .get(&key)
            .map(|s| s.as_bytes().to_vec())
            .ok_or_else(|| ErrorKind::NotFound.into())
    }

    fn display(&self, path: &Path) -> String {
        path.strip_prefix("/proj")
            .unwrap_or(path)
            .display()
            .to_string()
    }
}

pub(super) fn make_project_session(host: &MemHost) -> (Session, PathBuf, PathBuf) {
    let mut sources = SourceMap::default();
    let cfg_file = sources.add("flick.toml", "");
    let project = Project {
        root: PathBuf::from("/proj"),
        config: Config {
            source_dir: "src".to_owned(),
            ..Config::default()
        },
        config_file: cfg_file,
        workspace: None,
    };
    let math_path = PathBuf::from("/proj/src/App/Math.fl");
    let util_path = PathBuf::from("/proj/src/App/Util.fl");
    host.set(
        &math_path,
        "\
module App.Math exposing (scale)

/// A helper used by this module's exported scaling function.
secret_offset : Int
let secret_offset = 7

/// Doubles a number and adds the current offset.
scale : Int -> Int
let scale x = x * 2 + secret_offset
",
    );
    host.set(
        &util_path,
        "\
module App.Util exposing (label)

label : String -> String
let label s = s
",
    );
    let mut session = Session::with_project(project, sources, Arc::new(host.clone()), "vm");
    assert_eq!(session.project_revision(), ProjectRevision::NONE);
    assert!(!session.project_revision().is_loaded());
    let loaded = session
        .load_project_files(&[math_path.clone(), util_path.clone()])
        .unwrap_or_else(|d| panic!("project load failed: {}", shown(&d)));
    assert_eq!(loaded.module_names, vec!["App.Math", "App.Util"]);
    assert_eq!(loaded.revision, ProjectRevision::INITIAL);
    assert_eq!(session.project_revision(), ProjectRevision::INITIAL);
    (session, math_path, util_path)
}

#[test]
fn redef_generalizes_explicit_and_qualified_project_imports() {
    let (mut session, _, _) = make_project_session(&MemHost::default());
    accept(&mut session, "import App.Math exposing (scale)");
    redefine(&mut session, "let scale x = x");
    assert_eq!(type_of(&session, "scale"), "a -> a");
    accept(&mut session, "let text = scale \"abc\"");
    accept(&mut session, "App.Math.scale text");
}

#[test]
fn inspection_lists_and_documents_open_project_symbols_and_focused_privates() {
    let host = MemHost::default();
    let (mut session, _, _) = make_project_session(&host);

    let scale = session
        .doc_sections("scale")
        .expect("auto-open project symbol");
    assert_eq!(scale[0].header, "scale : Int -> Int");
    assert_eq!(
        scale[0].markdown.as_deref(),
        Some("Doubles a number and adds the current offset.")
    );
    assert!(session.doc_sections("secret_offset").is_err());

    let scope = session.list_scope("");
    assert!(scope.contains("  App."), "{scope}");
    assert!(scope.contains("  List."), "{scope}");
    assert!(scope.contains("  scale : Int -> Int"), "{scope}");
    assert!(!scope.contains("secret_offset"), "{scope}");
    let app = session.list_scope("App");
    assert!(app.contains("  App.Math."), "{app}");
    assert!(app.contains("  App.Util."), "{app}");

    session
        .set_active_module(Some("App.Math"))
        .expect("focus project module");
    let doc = session
        .doc_sections("secret_offset")
        .expect("focused private symbol");
    assert_eq!(doc[0].header, "secret_offset : Int");
    assert_eq!(
        doc[0].markdown.as_deref(),
        Some("A helper used by this module's exported scaling function.")
    );
    let math = session.list_scope("App.Math");
    assert!(math.contains("  secret_offset : Int"), "{math}");
}

#[test]
fn loads_project_reuses_cache_on_reload_and_scopes_module_privates_read_only() {
    let host = MemHost::default();
    let (mut session, math_path, _util_path) = make_project_session(&host);

    // Exported names work immediately both qualified and open.
    let ty = session
        .type_of_expr("App.Math.scale")
        .unwrap_or_else(|d| panic!("type_of failed: {}", shown(&d)));
    assert_eq!(show_signature(&ty), "Int -> Int");
    accept(&mut session, "scale 10");

    // Non-exported private helper is hidden until `:module App.Math`.
    let err = reject(&mut session, "secret_offset");
    assert!(!err.is_empty());

    // Focus App.Math: private helper becomes visible in REPL phrases.
    assert_eq!(
        session.set_active_module(Some("App.Math")),
        Ok(Some("App.Math".to_owned()))
    );
    assert_eq!(session.active_module(), Some("App.Math"));
    accept(&mut session, "secret_offset + 1");
    accept(&mut session, "App.Math.secret_offset + 2");

    // Unfocus returns to normal visibility where private helper is hidden again.
    assert_eq!(session.set_active_module(Some("-")), Ok(None));
    assert_eq!(session.active_module(), None);
    let hidden_again = reject(&mut session, "App.Math.secret_offset");
    assert!(!hidden_again.is_empty());

    // Compatible edit to App.Math only: App.Util is reused from ModuleCache!
    host.set(
        &math_path,
        "\
module App.Math exposing (scale)

secret_offset : Int
let secret_offset = 10

scale : Int -> Int
let scale x = x * 3 + secret_offset
",
    );
    match session.plan_reload() {
        ReloadPlan::HotSwap {
            compilation,
            changed_modules,
            reused_modules,
            targets,
            ..
        } => {
            assert_eq!(changed_modules, vec!["App.Math"]);
            assert!(
                reused_modules.iter().any(|m| m == "App.Util"),
                "unchanged App.Util should be reused from ModuleCache, got reused={reused_modules:?}"
            );
            assert!(
                targets
                    .iter()
                    .any(|t| t.module == "App.Math" && t.name == "scale" && !t.is_new),
                "expected App.Math.scale swap target"
            );
            let rev = session.commit_loaded_compilation(&compilation);
            assert_eq!(rev, ProjectRevision::new(2));
            assert_eq!(session.project_revision(), ProjectRevision::new(2));
            assert_eq!(rev.to_string(), "rev 2");
        }
        ReloadPlan::Unchanged { .. } | ReloadPlan::TestsAccepted { .. } => {
            panic!("expected HotSwap")
        }
        ReloadPlan::CompileError { diagnostics, .. } => {
            panic!("unexpected compile error: {}", shown(&diagnostics));
        }
        ReloadPlan::Incompatible { incompatible, .. } => {
            panic!("unexpected incompatibility: {incompatible:?}");
        }
    }

    // Immediate second reload without further edits reports Unchanged and keeps revision.
    assert!(matches!(
        session.plan_reload(),
        ReloadPlan::Unchanged { .. }
    ));
    assert_eq!(session.project_revision(), ProjectRevision::new(2));
}

#[test]
fn incompatible_reload_reports_definition_and_dependents_and_deduplicates_errors() {
    let host = MemHost::default();
    let (mut session, math_path, _util_path) = make_project_session(&host);

    accept(&mut session, "let f x = App.Math.scale x");
    accept(&mut session, "let g x = f x + 1");
    accept(&mut session, "let unrelated s = App.Util.label s");

    // Change App.Math.scale from Int -> Int to Bool -> Int (incompatible!).
    host.set(
        &math_path,
        "\
module App.Math exposing (scale)

scale : Bool -> Int
let scale b = if b then 1 else 0
",
    );
    match session.plan_reload() {
        ReloadPlan::Incompatible {
            incompatible,
            dependent_phrases,
            ..
        } => {
            assert!(
                incompatible
                    .iter()
                    .any(|d| d.module == "App.Math" && d.name == "scale"),
                "expected App.Math.scale in incompatible list: {incompatible:?}"
            );
            let nums: Vec<usize> = dependent_phrases.iter().map(|p| p.phrase_number).collect();
            assert_eq!(
                nums,
                vec![1, 2],
                "expected direct (<repl:1>) and transitive (<repl:2>) dependents only, got {dependent_phrases:?}"
            );
            let report = format_incompatible_report(&incompatible, &dependent_phrases);
            assert!(report.contains("App.Math.scale"), "{report}");
            assert!(report.contains("<repl:1>"), "{report}");
            assert!(report.contains("<repl:2>"), "{report}");
        }
        _ => panic!("expected ReloadPlan::Incompatible"),
    }

    // Old signature and revision remain active in session until a full reload is confirmed.
    assert_eq!(session.project_revision(), ProjectRevision::INITIAL);
    let old_ty = session
        .type_of_expr("f 5")
        .unwrap_or_else(|d| panic!("old definition should stay usable: {}", shown(&d)));
    assert_eq!(show_signature(&old_ty), "Int");

    // Syntax error keeps previous loaded version and reports once per change.
    host.set(
        &math_path,
        "module App.Math exposing (scale)\nlet scale = (",
    );
    match session.plan_reload() {
        ReloadPlan::CompileError {
            diagnostics,
            already_reported,
        } => {
            assert!(!diagnostics.is_empty());
            assert!(!already_reported, "first check must report diagnostics");
        }
        _ => panic!("expected CompileError on syntax error"),
    }
    match session.plan_reload() {
        ReloadPlan::CompileError {
            already_reported, ..
        } => {
            assert!(
                already_reported,
                "repeated check of unchanged broken file must mark already_reported"
            );
        }
        _ => panic!("expected CompileError on repeated check"),
    }
    assert_eq!(session.project_revision(), ProjectRevision::INITIAL);

    // Reverting back to the exact originally accepted source must classify as Unchanged
    // even though SourceMap assigns a fresh FileId on re-read.
    host.set(
        &math_path,
        "\
module App.Math exposing (scale)

/// A helper used by this module's exported scaling function.
secret_offset : Int
let secret_offset = 7

/// Doubles a number and adds the current offset.
scale : Int -> Int
let scale x = x * 2 + secret_offset
",
    );
    assert!(matches!(
        session.plan_reload(),
        ReloadPlan::Unchanged { .. }
    ));
    assert_eq!(session.project_revision(), ProjectRevision::INITIAL);
}
