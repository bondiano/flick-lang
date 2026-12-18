//! Test files pinned by each accepted revision: `:reload` accepts a change
//! of them alone, and `:test` compiles what the revision accepted.

use std::path::Path;

use super::project_reload::{MemHost, make_project_session};
use crate::project::TargetOverride;
use crate::repl::{ProjectRevision, ReloadPlan, Session};

fn suite(name: &str) -> String {
    format!(
        "module App.MathTest exposing (tests, {name})\n\n{name} : Int\nlet {name} = 1\n\ntests : List Int\nlet tests = [{name}]\n"
    )
}

/// Whether the accepted suite, compiled for tests, exports `name`.
fn accepted_exports(session: &mut Session, name: &str) -> bool {
    let target = TargetOverride {
        target: Some("vm".to_owned()),
        for_tests: true,
        ..TargetOverride::default()
    };
    let (diagnostics, compilation) = session.compile_accepted_tests(&target);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let suite = compilation
        .modules
        .iter()
        .find(|m| m.name == "App.MathTest");
    let suite = suite.expect("the accepted suite");
    assert!(suite.test);
    suite.interface.exports_value(name)
}

fn accepts_tests(session: &mut Session, revision: u64) {
    match session.plan_reload() {
        ReloadPlan::TestsAccepted {
            revision: accepted,
            files,
            ..
        } => {
            assert_eq!(accepted, ProjectRevision::new(revision));
            assert_eq!(files, ["test/App/MathTest.fl"]);
        }
        _ => panic!("expected only the test file to be accepted"),
    }
    assert_eq!(session.project_revision(), ProjectRevision::new(revision));
    assert!(session.changed_tests().is_empty());
}

#[test]
fn reload_pins_test_files_that_alone_changed() {
    let host = MemHost::default();
    let (mut session, _, _) = make_project_session(&host);
    let path = Path::new("/proj/test/App/MathTest.fl");
    host.set(path, suite("first"));
    session.set_test_roots(&[path.to_path_buf()]);
    assert_eq!(session.changed_tests(), ["test/App/MathTest.fl"]);
    accepts_tests(&mut session, 2);
    assert_eq!(session.accepted_tests(), [path]);
    assert!(matches!(
        session.plan_reload(),
        ReloadPlan::Unchanged { .. }
    ));

    host.set(path, suite("second"));
    assert!(session.accepted_sources_changed());
    assert!(accepted_exports(&mut session, "first"));
    accepts_tests(&mut session, 3);
    assert!(!session.accepted_sources_changed());
    assert!(accepted_exports(&mut session, "second"));

    session.set_test_roots(&[]);
    accepts_tests(&mut session, 4);
    assert!(session.accepted_tests().is_empty());
}
