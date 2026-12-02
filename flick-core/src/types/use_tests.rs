//! The rest of a block after `use` is a function: the errors about what
//! a function cannot reach point at the `use` too, which reads as none.

use super::lint_tests::{HEAD, check};
use crate::diagnostics::{Code, codes};

/// The note on the only diagnostic coded `code` of `body`, as the text it
/// points at.
fn use_note(body: &str, code: Code) -> String {
    let text = format!("{HEAD}{body}");
    let diagnostics = check(&text);
    let found: Vec<_> = diagnostics.iter().filter(|d| d.code == code).collect();
    let [diagnostic] = &found[..] else {
        panic!("{diagnostics:?}")
    };
    let note = (diagnostic.related.iter())
        .find(|r| r.message.contains("after this `use` is a function"))
        .unwrap_or_else(|| panic!("{diagnostic:?}"));
    text[note.span.start as usize..note.span.end as usize].to_owned()
}

#[test]
fn a_let_mut_used_after_use_points_at_the_use() {
    let body = "times : Int -> (Int -> Int) -> Int\nlet times n f = f n\n\ncounted : Int -> Int\nlet counted start =\n  let mut total = start\n  total = total + 1\n  use x <- times start\n  total + x\n";
    assert_eq!(use_note(body, codes::G005), "use");
}

#[test]
fn a_break_after_use_points_at_the_use() {
    let body = "run : (Unit ->{} a) ->{} a\nlet run f = f ()\n\nexits : Unit ->{} Unit\nlet exits () = loop {\n  use <- run\n  break\n}\n";
    assert_eq!(use_note(body, codes::T071), "use");
}

#[test]
fn a_defer_after_use_points_at_the_use() {
    let body = "run : (Unit ->{} a) ->{} a\nlet run f = f ()\n\ndeferred : Unit ->{} Int\nlet deferred () = scope {\n  use <- run\n  defer { () }\n  1\n}\n";
    assert_eq!(use_note(body, codes::G004), "use");
}

/// The explicit `fun` gets no note: there the function is written.
#[test]
fn a_written_function_gets_no_note() {
    let text = format!(
        "{HEAD}run : (Unit ->{{}} a) ->{{}} a\nlet run f = f ()\n\nexits : Unit ->{{}} Unit\nlet exits () = loop {{\n  run (fun () -> break)\n}}\n"
    );
    let diagnostics = check(&text);
    let error = (diagnostics.iter())
        .find(|d| d.code == codes::T071)
        .unwrap_or_else(|| panic!("{diagnostics:?}"));
    assert!(error.related.is_empty(), "{error:?}");
}
