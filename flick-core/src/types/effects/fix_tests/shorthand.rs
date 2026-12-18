//! Named sets on effect arrows, and the fixes that shorten or expand them.

use super::{edits_of_e002, fixed, fixed_t002};

#[test]
fn a_set_gets_what_it_lacks_beside_it() {
    let program = "type alias Env = {Users; NotFound}\nlet f x = Log.line x";
    assert_eq!(
        fixed("f : String ->{...Env} Unit", program),
        "f : String ->{Log, ...Env} Unit"
    );
    assert_eq!(
        fixed("f : String ->Env Unit", program),
        "f : String ->{Log, ...Env} Unit"
    );
}

#[test]
fn a_single_named_effect_set_has_a_safe_short_form() {
    use crate::types::lint_tests::{HEAD, assert_fix, check};

    let setup = "type error Boom = Boom\nservice Log =\n  line : String ->{} Unit\n\ntype alias Env = {Log; Boom}\n";
    let long = format!(
        "{setup}f : (String ->{{...Env}} Unit) -> String ->{{ ...Env }}Unit\nlet f log x = log x\n"
    );
    let short =
        format!("{setup}f : (String ->Env Unit) -> String ->Env Unit\nlet f log x = log x\n");
    let diagnostics = check(&format!("{HEAD}{long}"));
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    for d in diagnostics {
        assert_eq!(d.code.to_string(), "FLICK-T114");
        assert!(matches!(d.fixes.as_slice(), [fix] if fix.safe));
    }
    assert_fix(&long, "FLICK-T114", &short);
    assert!(check(&format!("{HEAD}{short}")).is_empty());
}

#[test]
fn effect_set_fixes_leave_other_rows_and_comments_alone() {
    use crate::types::lint_tests::{HEAD, check};

    let text = format!(
        "{HEAD}service Log =
  line : String ->{{}} Unit
type error Boom = Boom
type alias Env = {{Log}}
type alias Db s = {{Scope s, Log}}
type alias More = {{...Env}}
type Handle : Type ->{{...Env}} Type
type Handle
type Wrap (f : Type ->{{...Env}} Type) = Wrap (f Int)
type alias Rows s r = (
  Int ->{{Log}} Unit,
  Int ->{{...Env, Async}} Unit,
  Int ->{{...Env, -Log}} Unit,
  Int ->{{...Env | r}} Unit,
  Int ->{{...Env; Boom}} Unit,
  Int ->{{...Db s}} Unit,
  Int ->{{...Env /* keep */}} Unit
)\n"
    );
    let diagnostics = check(&text);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn an_attached_constructor_needs_a_space_and_a_service_needs_braces() {
    assert_eq!(
        fixed_t002("f : String ->List String", "let f x = [x]"),
        "f : String -> List String"
    );
    assert_eq!(
        fixed_t002("f : String ->Log Unit", "let f x = Log.line x"),
        "f : String ->{Log} Unit"
    );
    assert_eq!(
        fixed_t002(
            "f : String ->Boom String",
            "type error Boom = Boom\nlet f _ = Fail.fail Boom"
        ),
        "f : String ->{; Boom} String"
    );
    // A follow-up E002 must not suggest merging the invalid set `...Users`.
    assert_eq!(
        edits_of_e002("f : Float ->Users String", "let f x = Users.get x"),
        0
    );
}
