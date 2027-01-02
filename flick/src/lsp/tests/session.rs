//! What only a test inside the process can do to a session: hold back an
//! analysis, or make the analysis thread die.

use std::sync::atomic::AtomicBool;

use flick_core::diagnostics::Severity;

use super::*;
use crate::lsp::session::{Session, Stop, revision};

static GOING: AtomicBool = AtomicBool::new(false);

/// A project of `App.Low`, which `App.High` imports.
fn project_of(name: &str, low: &str) -> (Session, PathBuf, PathBuf) {
    let dir = env::temp_dir().join(format!("flick-session-{name}-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src/App")).expect("created");
    let dir = canonical(&dir);
    let manifest = "schema-version = 1\n\n[project]\nkind = \"lib\"\n";
    fs::write(dir.join(project::CONFIG_FILE), manifest).expect("written");
    let (low_path, high_path) = (dir.join("src/App/Low.fl"), dir.join("src/App/High.fl"));
    fs::write(&low_path, low).expect("written");
    let high = "module App.High exposing (high)\n\nimport App.Low exposing (low)\n\nhigh : Int\nlet high = low\n";
    fs::write(&high_path, high).expect("written");
    (Session::new(dir), low_path, high_path)
}

const LOW: &str = "module App.Low exposing (low)\n\nlow : Int\nlet low = 1\n";

fn definition(session: &mut Session, path: &Path, line: u32, character: u32) -> Value {
    session.sync();
    let snapshot = session.snapshot(path, &GOING).expect("an analysis");
    let params = json!({ "position": { "line": line, "character": character } });
    let reply = session.request(&snapshot, path, "textDocument/definition", params);
    reply.expect("no panic").expect("a reply")
}

#[test]
fn an_analysis_of_an_older_text_is_never_an_answer() {
    let (mut session, low, high) = project_of("stale", LOW);
    session.sync();
    let broken = LOW.replace("low : Int", "low : String");
    session.buffer(&low, Some(&broken));
    // its analysis is finished, and waits to be received
    session.server.worker.flush();
    session.server.worker.synchronize();
    // two UTF-16 units and four bytes, before the name on its line
    let last = "let size = \"𝄞\" |> \\text -> text";
    let edited = format!("{LOW}\n/// Added.\n{last}\n");
    session.buffer(&low, Some(&edited));

    let used = u32::try_from(last.rfind("text").expect("used") - 2).expect("small");
    let found = definition(&mut session, &low, 6, used);
    assert_eq!(
        found["range"]["start"],
        json!({ "line": 6, "character": 20 })
    );
    let snapshot = session.snapshot(&high, &GOING).expect("an analysis");
    let errors: Vec<_> = (session.reported(&snapshot).into_iter())
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errors.is_empty(), "{errors:?}");
    let file = snapshot.file(&low).expect("read");
    assert_eq!(snapshot.sources.get(file).text, edited);
    let with_buffer = revision(&[snapshot]);

    session.buffer(&low, None);
    let snapshot = session.snapshot(&high, &GOING).expect("an analysis");
    assert_ne!(revision(&[snapshot]), with_buffer);
}

/// The importer keeps its check while the text above what it uses grows by
/// characters of two UTF-16 units; its error and its uses stay in place.
#[test]
fn a_kept_check_points_to_the_current_text_of_others() {
    let (mut session, low, high) = project_of("kept", LOW);
    let text = "module App.High exposing (high)\n\nimport App.Low exposing (low)\n\nhigh : Int\nlet high = [\"𝄞\", missing, low]\n";
    session.buffer(&high, Some(text));
    let line = text.lines().nth(5).expect("a definition");
    let at = |word: &str| {
        let before = &line[..line.find(word).expect("in the line")];
        u32::try_from(before.encode_utf16().count()).expect("small")
    };
    let errors = |session: &mut Session| -> Vec<_> {
        let snapshot = session.snapshot(&high, &GOING).expect("an analysis");
        (session.reported(&snapshot).into_iter())
            .filter_map(|d| {
                let span = d.span?;
                let file = snapshot.sources.get(span.file);
                Some((d.code.to_string(), file.utf16_position(span.start)))
            })
            .collect()
    };
    let found = definition(&mut session, &high, 5, at("low"));
    assert_eq!(found["range"]["start"]["line"], 2);
    let before = errors(&mut session);
    assert!(
        before.contains(&("FLICK-T001".to_owned(), (5, at("missing")))),
        "{before:?}"
    );

    session.buffer(&low, Some(&LOW.replace("low : Int", "/// 𝄞\nlow : Int")));
    let found = definition(&mut session, &high, 5, at("low"));
    assert_eq!(found["range"]["start"]["line"], 3);
    assert_eq!(errors(&mut session), before);
}

#[test]
fn a_dead_analysis_thread_is_replaced() {
    let (mut session, low, high) = project_of("crash", LOW);
    let before = definition(&mut session, &high, 5, 11);
    session.server.worker.crash();
    session.buffer(&low, Some(&format!("{LOW}\nlet more = 2\n")));
    assert_eq!(definition(&mut session, &high, 5, 11), before);
    // the thread that replaced it answers too
    session.buffer(&low, None);
    assert_eq!(definition(&mut session, &high, 5, 11), before);

    // and a panic of the server costs one answer
    session.reset();
    assert_eq!(definition(&mut session, &high, 5, 11), before);
}

#[test]
fn a_cancelled_wait_ends_and_leaves_the_session_usable() {
    let (mut session, _, high) = project_of("cancel", LOW);
    session.sync();
    let stopped = session.snapshot(&high, &AtomicBool::new(true));
    assert_eq!(stopped.err(), Some(Stop::Cancelled));
    let found = definition(&mut session, &high, 5, 11);
    assert_eq!(
        found["range"]["start"],
        json!({ "line": 2, "character": 0 })
    );
}

#[test]
fn only_changed_files_are_told_to_the_server() {
    let (mut session, low, high) = project_of("sync", LOW);
    definition(&mut session, &high, 5, 11);
    let kept = session.snapshot(&high, &GOING).expect("an analysis");
    let same = |session: &mut Session| {
        session.sync();
        let now = session.snapshot(&high, &GOING).expect("an analysis");
        Arc::ptr_eq(&kept, &now)
    };
    assert!(same(&mut session));
    // written again with the same text
    fs::write(&low, LOW).expect("written");
    assert!(same(&mut session));
    fs::write(&low, format!("{LOW}\n")).expect("written");
    assert!(!same(&mut session));
}
