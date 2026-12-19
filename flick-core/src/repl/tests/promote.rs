//! `:promote`: the preview of moving a session definition with the session
//! definitions it used into a project module, what disables apply, and
//! apply writing only the reviewed text.

use std::path::{Path, PathBuf};

use super::project_reload::{MemHost, make_project_session};
use crate::repl::promote_edit::promoted_text;
use crate::repl::{PromoteCommand, Promoted, Session};

const UTIL: &str = "/proj/src/App/Util.fl";
const UTIL_TEXT: &str = "module App.Util exposing (label)\n\n// labels stay as they are\nlabel : String -> String\nlet label s = s\n";

fn session(host: &MemHost, phrases: &[&str]) -> Session {
    let (mut session, _, _) = make_project_session(host);
    host.set(Path::new(UTIL), UTIL_TEXT);
    for phrase in phrases {
        if let Err(errors) = session.enter(phrase) {
            panic!("{phrase}: {errors:?}");
        }
    }
    session
}

fn preview(session: &mut Session, name: &str, module: &str) -> String {
    let command = PromoteCommand::Preview {
        name: name.to_owned(),
        module: module.to_owned(),
    };
    match session.promote(command) {
        Ok(Promoted::Preview(report)) => report,
        other => panic!("{other:?}"),
    }
}

fn apply(session: &mut Session) -> Result<(PathBuf, String), String> {
    match session.promote(PromoteCommand::Apply)? {
        Promoted::Write { path, text, .. } => Ok((path, text)),
        preview @ Promoted::Preview(_) => panic!("{preview:?}"),
    }
}

#[test]
fn a_promotion_moves_the_definitions_the_selected_one_used() {
    let host = MemHost::default();
    let phrases = [
        "let x = 1",
        "let unrelated = 5",
        "let chosen = x",
        "let x = 2",
    ];
    let mut session = session(&host, &phrases);
    let report = preview(&mut session, "chosen", "App.Util");
    assert_eq!(
        report,
        "\
promote `chosen` to App.Util (src/App/Util.fl) with `x`
--- src/App/Util.fl
+++ src/App/Util.fl (promoted)
@@ -1,5 +1,11 @@
-module App.Util exposing (label)
+module App.Util exposing (label, chosen)
 
 // labels stay as they are
 label : String -> String
 let label s = s
+
+x : Int
+let x = 1
+
+chosen : Int
+let chosen = x
`:promote apply` writes it while the file stays as it is
"
    );
    let (path, text) = apply(&mut session).expect("apply");
    assert_eq!(path, PathBuf::from(UTIL));
    assert_eq!(
        text,
        "module App.Util exposing (label, chosen)\n\n// labels stay as they are\nlabel : String -> String\nlet label s = s\n\nx : Int\nlet x = 1\n\nchosen : Int\nlet chosen = x\n"
    );
    assert_eq!(host.get(UTIL), UTIL_TEXT, "the caller writes it");
    let again = apply(&mut session).expect_err("one apply per preview");
    assert!(again.starts_with("no promotion to apply"), "{again}");
}

#[test]
fn a_project_name_the_session_opened_is_imported() {
    let host = MemHost::default();
    let mut session = session(&host, &["let doubled = scale 2"]);
    let report = preview(&mut session, "doubled", "App.Util");
    assert!(
        report.contains("+import App.Math exposing (scale)\n"),
        "{report}"
    );
    assert!(
        report.ends_with("`:promote apply` writes it while the file stays as it is\n"),
        "{report}"
    );
}

#[test]
fn what_cannot_move_disables_apply() {
    let host = MemHost::default();
    let twice = ["let x = 1", "let y = x", "let x = 2", "let chosen = x + y"];
    let mut session = session(&host, &twice);
    let report = preview(&mut session, "chosen", "App.Util");
    assert!(
        report.contains("apply is disabled:\n  `x` is needed twice, as <repl:1> and <repl:3> define it: a module defines it once\n"),
        "{report}"
    );
    let refused = apply(&mut session).expect_err("disabled");
    assert!(
        refused.starts_with("apply is disabled: `x` is needed twice"),
        "{refused}"
    );
    assert!(refused.ends_with("; nothing written"), "{refused}");

    let mut session = self::session(&host, &["let label n = n + 1"]);
    let report = preview(&mut session, "label", "App.Util");
    assert!(
        report.contains("  App.Util already defines `label`\n"),
        "{report}"
    );

    let live = ["let! n = task { 3 }", "let uses = n + 1"];
    let mut session = self::session(&host, &live);
    let report = preview(&mut session, "uses", "App.Util");
    assert!(
        report.contains("  `n` of <repl:1> is a live let! binding: its value came from running effects, which promotion never repeats\n"),
        "{report}"
    );

    let mut session = self::session(&host, &[]);
    session.set_active_module(Some("App.Math")).expect("focus");
    session.enter("let leak = secret_offset + 1").expect("leak");
    let report = preview(&mut session, "leak", "App.Util");
    assert!(
        report.contains("  `App.Math.secret_offset` is private to App.Math\n"),
        "{report}"
    );
    let report = preview(&mut session, "leak", "App.Math");
    assert!(!report.contains("apply is disabled"), "{report}");
}

#[test]
fn a_stale_preview_writes_nothing() {
    let host = MemHost::default();
    let mut session = session(&host, &["let x = 1", "let chosen = x"]);
    let refused = apply(&mut session).expect_err("no preview");
    assert_eq!(
        refused,
        "no promotion to apply: `:promote <name> <module>` previews one"
    );

    preview(&mut session, "chosen", "App.Util");
    let edited = format!("{UTIL_TEXT}\n// edited after the preview\n");
    host.set(Path::new(UTIL), edited.as_str());
    let stale = apply(&mut session).expect_err("stale");
    assert_eq!(
        stale,
        "src/App/Util.fl changed since the preview: nothing written; `:promote chosen App.Util` previews it again"
    );
    assert_eq!(host.get(UTIL), edited);

    preview(&mut session, "chosen", "App.Util");
    session.enter("let chosen = x + 1").expect("redefine");
    let changed = apply(&mut session).expect_err("changed");
    assert!(
        changed.starts_with("the promotion changed since the preview"),
        "{changed}"
    );
}

#[test]
fn far_apart_edits_are_hunks_of_their_own() {
    let original = "module App.Long exposing (a)\n\nimport App.Math\n\nlet a = 1\nlet b = 2\nlet c = 3\nlet d = 4\nlet e = 5\nlet f = 6\n";
    let imports = ["import App.Util".to_owned()];
    let (proposed, diff) =
        promoted_text(original, "Long.fl", "chosen", &imports, &["let chosen = a"]);
    assert_eq!(
        proposed,
        "module App.Long exposing (a, chosen)\n\nimport App.Math\nimport App.Util\n\nlet a = 1\nlet b = 2\nlet c = 3\nlet d = 4\nlet e = 5\nlet f = 6\n\nlet chosen = a\n"
    );
    assert_eq!(
        diff,
        "\
--- Long.fl
+++ Long.fl (promoted)
@@ -1,5 +1,6 @@
-module App.Long exposing (a)
+module App.Long exposing (a, chosen)
 
 import App.Math
+import App.Util
 
 let a = 1
@@ -9,2 +10,4 @@
 let e = 5
 let f = 6
+
+let chosen = a
"
    );
    let everything = "module App.All exposing (..)\n";
    let (proposed, _) = promoted_text(everything, "All.fl", "chosen", &[], &["let chosen = 1"]);
    assert_eq!(proposed, "module App.All exposing (..)\n\nlet chosen = 1\n");
}

#[test]
fn a_name_the_destination_would_capture_disables_apply() {
    let host = MemHost::default();
    let mut session = session(&host, &["let shout = label \"a\""]);
    let math = host.get("/proj/src/App/Math.fl");
    host.set(
        Path::new("/proj/src/App/Math.fl"),
        format!("{math}\nlabel : String -> String\nlet label s = s\n"),
    );
    let report = preview(&mut session, "shout", "App.Math");
    assert!(
        report.contains("FLICK-R009 `label` shadows the name imported from `App.Util`"),
        "{report}"
    );

    // a prelude name the destination defines itself checks, but names another value
    let mut session = self::session(&host, &["let shown = show 1"]);
    host.set(
        Path::new(UTIL),
        format!("{UTIL_TEXT}\nshow : Int -> String\nlet show n = \"n\"\n"),
    );
    let report = preview(&mut session, "shown", "App.Util");
    assert!(
        report.contains("  in App.Util, <repl:1> would use App.Util.show where the session uses instance Show Int (Instances)\n"),
        "{report}"
    );
}

#[test]
fn a_session_type_moves_with_the_values_that_use_it() {
    let host = MemHost::default();
    let phrases = [
        "type Color = Red | Blue",
        "let paint c = match c with\n  | Red -> scale 1\n  | Blue -> scale 2",
        "let both = paint Red + paint Blue + scale 3",
    ];
    let mut session = session(&host, &phrases);
    let report = preview(&mut session, "both", "App.Util");
    assert_eq!(
        report,
        "\
promote `both` to App.Util (src/App/Util.fl) with `Color`, `Red`, `Blue`, `paint`
--- src/App/Util.fl
+++ src/App/Util.fl (promoted)
@@ -1,5 +1,17 @@
-module App.Util exposing (label)
+module App.Util exposing (label, both)
+
+import App.Math exposing (scale)
 
 // labels stay as they are
 label : String -> String
 let label s = s
+
+type Color = Red | Blue
+
+paint : Color -> Int
+let paint c = match c with
+  | Red -> scale 1
+  | Blue -> scale 2
+
+both : Int
+let both = paint Red + paint Blue + scale 3
`:promote apply` writes it while the file stays as it is
"
    );
}
