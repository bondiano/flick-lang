//! A callback's assumed-pure note, reused by a later call of the same
//! local and not by an unrelated one.

use super::SAY;
use crate::diagnostics::codes;
use crate::types::lint_tests::{HEAD, check};

/// A diagnostic inferred through an external callee leaves the assumption
/// available for a later direct call of the local.
#[test]
fn a_callback_note_can_be_reused_after_matching_its_arrow() {
    let text = format!(
        "{HEAD}{}  let run = fun h -> if h () then ()\n  List.each_effect run [say]\n  run say\n",
        SAY.replace("->{Log} Unit\nlet say", "->{Log} Bool\nlet say")
            .replace("info : String ->{} Unit", "info : String ->{} Bool")
    );
    // the parameter `h` is the subject of the fix: T097 would drop it
    let diagnostics: Vec<_> = (check(&text).into_iter())
        .filter(|d| d.code != codes::T097)
        .collect();
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    for diagnostic in &diagnostics {
        assert_eq!(diagnostic.code, codes::T003, "{diagnostic:?}");
        let fixing = diagnostic
            .fixes
            .iter()
            .find(|fix| fix.message.starts_with("annotate `h`"))
            .unwrap_or_else(|| panic!("{diagnostic:?}"));
        let [edit] = &fixing.edits[..] else {
            panic!("{fixing:?}");
        };
        let mut fixed = text.clone();
        fixed.replace_range(
            edit.span.start as usize..edit.span.end as usize,
            &edit.replacement,
        );
        assert_eq!(
            fixed,
            text.replace("fun h ->", "fun (h : Unit ->{Log} Bool) ->")
        );
        assert!(check(&fixed).is_empty(), "{fixed}");
    }
}

/// A later argument to a signed function has no inferred binder to annotate.
#[test]
fn a_callback_fix_does_not_reuse_an_unrelated_inferred_parameter() {
    let text = "service Log =
  info : String ->{} Bool

say : Unit ->{Log} Bool
let say () = Log.info \"hi\"

explicit : (Unit -> Bool) -> Unit
let explicit h = if h () then ()

apply : Unit ->{Log} Unit
let apply () =
  let inferred = (fun f -> if f () then ())
  inferred say
  explicit say
";
    // the parameter `f` is the subject of the fix: T097 would drop it
    let diagnostics: Vec<_> = (check(&format!("{HEAD}{text}")).into_iter())
        .filter(|d| d.code != codes::T097)
        .collect();
    let [inferred, explicit] = &diagnostics[..] else {
        panic!("{diagnostics:?}");
    };
    assert_eq!(inferred.code, codes::T003, "{inferred:?}");
    assert_eq!(explicit.code, codes::T003, "{explicit:?}");
    assert!(
        inferred
            .fixes
            .iter()
            .any(|fix| fix.message.starts_with("annotate `f`")),
        "{inferred:?}"
    );
    assert!(
        explicit
            .fixes
            .iter()
            .all(|fix| !fix.message.starts_with("annotate")),
        "{explicit:?}"
    );
}
