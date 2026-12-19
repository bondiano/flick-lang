//! `[lint] provider-lists` (FLICK-T141): a `provide` block that holds only
//! another `provide` block, reported at the outermost one and fixed to one
//! provider list that checks again with no report left.

use std::path::PathBuf;

use super::{check, host, library};
use crate::diagnostics::{Diagnostic, Severity, apply_fixes, codes};
use crate::source::SourceMap;
use crate::types::{ProviderLists, Thresholds};

const HEAD: &str = "module App.Main exposing (..)

service Log =
  write : String ->{} Unit

service Clock =
  now : Unit ->{} Int

service Ids =
  next : Unit ->{} Int

effect Fail =
  abort fail : forall a. String ->{} a

run : Log.Impl -> Clock.Impl -> Ids.Impl -> Unit ->{} Int
";

/// The reports on `body` after [`HEAD`] at `level`.
fn reports(body: &str, level: ProviderLists) -> Vec<Diagnostic> {
    let source = format!("{HEAD}{body}");
    let mut sources = SourceMap::default();
    let mut project = library(&mut sources);
    project.config.thresholds = Thresholds {
        provider_lists: level,
        ..Thresholds::default()
    };
    check(
        &host(&source),
        &mut sources,
        Some(&project),
        &[PathBuf::from("/p/src/App/Main.fl")],
    )
}

/// The T141 reports on `body` under `require`.
fn t141(body: &str) -> Vec<Diagnostic> {
    let all = reports(body, ProviderLists::Require);
    let errors: Vec<_> = (all.iter())
        .filter(|d| d.severity == Severity::Error && d.code != codes::T141)
        .collect();
    assert!(errors.is_empty(), "{errors:?}");
    all.into_iter().filter(|d| d.code == codes::T141).collect()
}

/// The one T141 report on `body`: its span and labels as the offsets of the
/// `provide` keywords in `body`, and `body` with its safe fix made, which
/// checks again with no report.
fn merged(body: &str, labels: usize) -> String {
    let [report] = &t141(body)[..] else {
        panic!("one T141 in {body}");
    };
    assert_eq!(report.severity, Severity::Error);
    let span = report.span.expect("a span");
    let first = body.find("provide").expect("a provide") + HEAD.len();
    assert_eq!((span.start as usize, span.end as usize), (first, first + 7));
    let inner: Vec<_> = (body.match_indices("provide").skip(1).take(labels))
        .map(|(i, _)| (i + HEAD.len(), i + HEAD.len() + 7))
        .collect();
    let related: Vec<_> = (report.related.iter())
        .map(|r| (r.span.start as usize, r.span.end as usize))
        .collect();
    assert_eq!(related, inner, "{body}");
    let [fix] = &report.fixes[..] else {
        panic!("one fix");
    };
    assert!(fix.safe);
    let source = format!("{HEAD}{body}");
    let out = apply_fixes(&source, vec![fix.edits.as_slice()]);
    let out = out[HEAD.len()..].to_owned();
    assert!(t141(&out).is_empty(), "{out}");
    out
}

#[test]
fn two_blocks_are_one_list() {
    let body = "let run log clock ids () =
  provide Log log {
    provide Clock clock { Clock.now () }
  }
";
    assert_eq!(
        merged(body, 1),
        "let run log clock ids () =
  provide Log log, Clock clock { Clock.now () }
"
    );
}

#[test]
fn lists_on_either_side_join_outer_providers_first() {
    let outer = "let run log clock ids () =
  provide Log log, Clock clock {
    provide Ids ids { Ids.next () }
  }
";
    let inner = "let run log clock ids () =
  provide Log log {
    provide Clock clock, Ids ids { Ids.next () }
  }
";
    let want = "let run log clock ids () =
  provide Log log, Clock clock, Ids ids { Ids.next () }
";
    assert_eq!(merged(outer, 1), want);
    assert_eq!(merged(inner, 1), want);
    // a trailing comma stays a trailing comma
    let trailing = "let run log clock ids () =
  provide Log log, {
    provide Clock clock, Ids ids, { Ids.next () }
  }
";
    assert_eq!(
        merged(trailing, 1),
        "let run log clock ids () =
  provide Log log, Clock clock, Ids ids, { Ids.next () }
"
    );
}

#[test]
fn a_chain_of_three_is_one_report_and_one_fix() {
    let body = "let run log clock ids () =
  provide Log log {
    provide Clock clock {
      provide Ids ids {
        Ids.next () + Clock.now ()
      }
    }
  }
";
    assert_eq!(
        merged(body, 2),
        "let run log clock ids () =
  provide Log log, Clock clock, Ids ids {
        Ids.next () + Clock.now ()
      }
"
    );
}

#[test]
fn a_block_with_more_than_the_inner_one_is_left() {
    for body in [
        // a second statement
        "let run log clock ids () =\n  provide Log log {\n    Log.write \"a\"\n    provide Clock clock { Clock.now () }\n  }\n",
        "let run log clock ids () =\n  provide Log log {\n    provide Clock clock { Log.write \"a\" }\n    0\n  }\n",
        // a `let` before the inner block
        "let run log clock ids () =\n  provide Log log {\n    let n = 1\n    provide Clock clock { Clock.now () + n }\n  }\n",
        // another form between them
        "let run log clock ids () =\n  provide Log log { (provide Clock clock { Clock.now () }) }\n",
        "let run log clock ids () =\n  provide Log log, Clock clock {\n    try provide Ids ids { Ids.next () } with\n    | Fail.fail _ -> 0\n  }\n",
    ] {
        assert!(t141(body).is_empty(), "{body}");
    }
}

#[test]
fn comments_stay_or_keep_the_blocks_apart() {
    // a comment inside the inner block keeps its place
    let inside = "let run log clock ids () =
  provide Log log {
    provide Clock clock {
      // the time now
      Clock.now ()
    }
  }
";
    assert_eq!(
        merged(inside, 1),
        "let run log clock ids () =
  provide Log log, Clock clock {
      // the time now
      Clock.now ()
    }
"
    );
    // the list has no place for one between the blocks
    for body in [
        "let run log clock ids () =\n  provide Log log {\n    // the clock\n    provide Clock clock { Clock.now () }\n  }\n",
        "let run log clock ids () =\n  provide Log log { /* the clock */ provide Clock clock { Clock.now () } }\n",
        "let run log clock ids () =\n  provide Log log {\n    provide Clock clock { Clock.now () }\n    // done\n  }\n",
        "let run log clock ids () =\n  provide Log log // the log\n  {\n    provide Clock clock { Clock.now () }\n  }\n",
    ] {
        assert!(t141(body).is_empty(), "{body}");
    }
    // a comment that keeps an inner pair apart leaves the outer pair
    let middle = "let run log clock ids () =
  provide Log log {
    provide Clock clock {
      // the ids
      provide Ids ids { Ids.next () }
    }
  }
";
    assert_eq!(
        merged(middle, 1),
        "let run log clock ids () =
  provide Log log, Clock clock {
      // the ids
      provide Ids ids { Ids.next () }
    }
"
    );
}

#[test]
fn warn_reports_a_warning_and_off_reports_nothing() {
    let body = "let run log clock ids () =\n  provide Log log {\n    provide Clock clock { Clock.now () }\n  }\n";
    let warned: Vec<_> = (reports(body, ProviderLists::Warn).into_iter())
        .filter(|d| d.code == codes::T141)
        .collect();
    let [warning] = &warned[..] else {
        panic!("{warned:?}");
    };
    assert_eq!(warning.severity, Severity::Warning);
    assert!(warning.fixes.iter().all(|f| f.safe));
    let off = reports(body, ProviderLists::Off);
    assert!(off.iter().all(|d| d.code != codes::T141), "{off:?}");
}
