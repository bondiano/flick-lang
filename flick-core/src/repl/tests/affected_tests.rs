//! `:test --affected`: the suites the change of the last accepted revision
//! reaches through the definitions they use, and the cases that run them
//! all instead.

use std::path::{Path, PathBuf};

use super::project_reload::{MemHost, make_project_session};
use crate::diagnostics::Severity;
use crate::project::TargetOverride;
use crate::repl::{AffectedTests, ProjectRevision, ReloadPlan, Session};

const MATH: &str = "/proj/src/App/Math.fl";
const UTIL: &str = "/proj/src/App/Util.fl";
const SCALE_TEST: &str = "/proj/test/App/ScaleTest.fl";
const LABEL_TEST: &str = "/proj/test/App/LabelTest.fl";
const FIXTURES: &str = "/proj/test/App/Fixtures.fl";

fn suite(name: &str, import: &str, body: &str) -> String {
    format!(
        "module App.{name} exposing (tests)\n\nimport {import}\nimport App.Fixtures\n\ntests : List String\nlet tests = [{body}]\n"
    )
}

/// The session of `make_project_session` with two suites and a fixture
/// module accepted as rev 2.
fn session_with_suites(host: &MemHost) -> Session {
    let (mut session, _, _) = make_project_session(host);
    host.set(
        Path::new(SCALE_TEST),
        suite("ScaleTest", "App.Math", "show (App.Math.scale 1)"),
    );
    host.set(
        Path::new(LABEL_TEST),
        suite("LabelTest", "App.Util", "App.Util.label App.Fixtures.name"),
    );
    host.set(
        Path::new(FIXTURES),
        "module App.Fixtures exposing (name)\n\nname : String\nlet name = \"Ada\"\n",
    );
    session.set_test_roots(&[SCALE_TEST, LABEL_TEST, FIXTURES].map(PathBuf::from));
    assert_eq!(reload(&mut session, None), ProjectRevision::new(2));
    session
}

/// Accepts the files as they are now, as `:reload` does.
fn reload(session: &mut Session, roots: Option<&[PathBuf]>) -> ProjectRevision {
    match session.plan_reload_with_roots(roots) {
        ReloadPlan::HotSwap { compilation, .. } | ReloadPlan::Incompatible { compilation, .. } => {
            if let Some(roots) = roots {
                session.set_project_roots(roots);
            }
            session.commit_loaded_compilation(&compilation)
        }
        ReloadPlan::TestsAccepted { revision, .. } => revision,
        ReloadPlan::CompileError { diagnostics, .. } => panic!("{diagnostics:?}"),
        ReloadPlan::Unchanged { .. } => panic!("expected a new revision"),
    }
}

fn affected(session: &mut Session) -> AffectedTests {
    let target = TargetOverride {
        target: Some("vm".to_owned()),
        for_tests: true,
        ..TargetOverride::default()
    };
    let (diagnostics, compilation) = session.compile_accepted_tests(&target);
    let errors: Vec<_> = (diagnostics.iter())
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errors.is_empty(), "{errors:?}");
    session.affected_tests(&compilation)
}

fn suites(paths: &[&str]) -> Vec<PathBuf> {
    paths.iter().map(PathBuf::from).collect()
}

#[test]
fn the_first_revision_runs_every_suite() {
    let host = MemHost::default();
    let (mut session, _, _) = make_project_session(&host);
    let first = affected(&mut session);
    assert_eq!(first.suites, None);
    assert_eq!(
        first.explanation,
        "every suite: rev 1 is the first accepted revision\n"
    );

    // a full reload starts a new session, which recorded no change
    session.set_project_revision(ProjectRevision::new(5));
    assert_eq!(
        affected(&mut session).explanation,
        "every suite: nothing recorded what changed from rev 4 to rev 5\n"
    );
}

#[test]
fn an_edit_selects_the_suites_that_reach_it() {
    let host = MemHost::default();
    let mut session = session_with_suites(&host);
    let added = affected(&mut session);
    assert_eq!(added.suites, Some(suites(&[LABEL_TEST, SCALE_TEST])));
    assert_eq!(
        added.explanation,
        "affected by the change from rev 1:\n  App.LabelTest: its file changed\n  App.ScaleTest: its file changed\n"
    );

    // a private helper's body: what uses it, through its users
    let math = host.get(Path::new(MATH));
    host.set(
        Path::new(MATH),
        math.replace("let secret_offset = 7", "let secret_offset = 8"),
    );
    assert_eq!(reload(&mut session, None), ProjectRevision::new(3));
    let edited = affected(&mut session);
    assert_eq!(edited.suites, Some(suites(&[SCALE_TEST])));
    assert_eq!(
        edited.explanation,
        "affected by the change from rev 2:\n  App.ScaleTest: App.Math.secret_offset changed (App.ScaleTest.tests ← App.Math.scale ← App.Math.secret_offset)\nnot affected: App.LabelTest\n"
    );

    // a fixture module of the test root reaches the suites importing it
    host.set(
        Path::new(FIXTURES),
        "module App.Fixtures exposing (name)\n\nname : String\nlet name = \"Grace\"\n",
    );
    assert_eq!(reload(&mut session, None), ProjectRevision::new(4));
    let fixture = affected(&mut session);
    assert_eq!(fixture.suites, Some(suites(&[LABEL_TEST])));
    assert_eq!(
        fixture.explanation,
        "affected by the change from rev 3:\n  App.LabelTest: App.Fixtures.name changed (App.LabelTest.tests ← App.Fixtures.name)\nnot affected: App.ScaleTest\n"
    );
}

#[test]
fn moved_lines_change_no_definition() {
    let host = MemHost::default();
    let mut session = session_with_suites(&host);
    let math = host.get(Path::new(MATH));
    host.set(
        Path::new(MATH),
        math.replace("/// A helper", "\n\n/// A helper"),
    );
    assert_eq!(reload(&mut session, None), ProjectRevision::new(3));
    let moved = affected(&mut session);
    assert_eq!(moved.suites, Some(Vec::new()));
    assert_eq!(
        moved.explanation,
        "affected by the change from rev 2: none\nnot affected: App.LabelTest, App.ScaleTest\n"
    );
}

#[test]
fn an_instance_selects_the_suites_its_evidence_reaches() {
    let host = MemHost::default();
    let mut session = session_with_suites(&host);
    let shape = Path::new("/proj/src/App/Shape.fl");
    // `empty` adds a constructor and its case
    let show = |text: &str, empty: bool| {
        let (constructor, case) = if empty {
            (" | Empty", "\n    | Empty -> \"empty\"")
        } else {
            ("", "")
        };
        format!(
            "module App.Shape exposing (Box(..))\n\ntype Box = Box Int{constructor}\n\ninstance Show Box =\n  let show b =\n    match b with\n    | Box n -> \"{text}\" ++ show n{case}\n"
        )
    };
    host.set(shape, show("box ", false));
    let show_test = "/proj/test/App/ShowTest.fl";
    host.set(
        Path::new(show_test),
        suite("ShowTest", "App.Shape", "show (App.Shape.Box 1)"),
    );
    let roots = [MATH, UTIL, "/proj/src/App/Shape.fl"].map(PathBuf::from);
    session.set_test_roots(&[SCALE_TEST, LABEL_TEST, FIXTURES, show_test].map(PathBuf::from));
    assert_eq!(reload(&mut session, Some(&roots)), ProjectRevision::new(3));

    host.set(shape, show("a box of ", false));
    assert_eq!(reload(&mut session, Some(&roots)), ProjectRevision::new(4));
    let edited = affected(&mut session);
    assert_eq!(edited.suites, Some(suites(&[show_test])));
    assert_eq!(
        edited.explanation,
        "affected by the change from rev 3:\n  App.ShowTest: instance Show Box (App.Shape) changed (App.ShowTest.tests ← instance Show Box (App.Shape))\nnot affected: App.LabelTest, App.ScaleTest\n"
    );

    // a type the definitions do not show: every suite
    host.set(shape, show("a box of ", true));
    assert_eq!(reload(&mut session, Some(&roots)), ProjectRevision::new(5));
    let typed = affected(&mut session);
    assert_eq!(typed.suites, None);
    assert_eq!(
        typed.explanation,
        "every suite: the types, constructors or foreign code of App.Shape changed, which the definitions do not show\n"
    );
}

#[test]
fn a_deleted_module_reaches_no_suite_left() {
    let host = MemHost::default();
    let mut session = session_with_suites(&host);
    let extra = "/proj/src/App/Extra.fl";
    host.set(
        Path::new(extra),
        "module App.Extra exposing (one)\n\none : Int\nlet one = 1\n",
    );
    let extra_test = "/proj/test/App/ExtraTest.fl";
    host.set(
        Path::new(extra_test),
        suite("ExtraTest", "App.Extra", "show App.Extra.one"),
    );
    session.set_test_roots(&[SCALE_TEST, LABEL_TEST, FIXTURES, extra_test].map(PathBuf::from));
    let with_extra = [MATH, UTIL, extra].map(PathBuf::from);
    assert_eq!(
        reload(&mut session, Some(&with_extra)),
        ProjectRevision::new(3)
    );

    session.set_test_roots(&[SCALE_TEST, LABEL_TEST, FIXTURES].map(PathBuf::from));
    let without = [MATH, UTIL].map(PathBuf::from);
    assert_eq!(
        reload(&mut session, Some(&without)),
        ProjectRevision::new(4)
    );
    let deleted = affected(&mut session);
    assert_eq!(deleted.suites, Some(Vec::new()));
    assert_eq!(
        deleted.explanation,
        "affected by the change from rev 3: none\nnot affected: App.LabelTest, App.ScaleTest\n"
    );
}

#[test]
fn foreign_code_a_suite_reaches_runs_every_suite() {
    let host = MemHost::default();
    let mut session = session_with_suites(&host);
    let native = Path::new("/proj/src/App/Native.fl");
    host.set(
        native,
        "module App.Native exposing (magnitude)\n\nmagnitude : Int -> Int\nforeign pure magnitude from \"c\" \"labs\"\n",
    );
    let native_test = "/proj/test/App/NativeTest.fl";
    host.set(
        Path::new(native_test),
        suite("NativeTest", "App.Native", "show (App.Native.magnitude 1)"),
    );
    session.set_test_roots(&[SCALE_TEST, LABEL_TEST, FIXTURES, native_test].map(PathBuf::from));
    let roots = [MATH, UTIL, "/proj/src/App/Native.fl"].map(PathBuf::from);
    assert_eq!(reload(&mut session, Some(&roots)), ProjectRevision::new(3));
    let reached = affected(&mut session);
    assert_eq!(reached.suites, None);
    assert_eq!(
        reached.explanation,
        "every suite: App.NativeTest reaches App.Native.magnitude, which is foreign: outside Flick\n"
    );
}
