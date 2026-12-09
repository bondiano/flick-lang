use super::{accept, reject, shown, type_of};
use crate::diagnostics::codes;
use crate::repl::Session;

const IDENTITY: &str = "type module Identity =\n  identity : forall a. a -> a\n";
const WRAPPER: &str =
    "type module Wrapper =\n  label : String -> String\n  double_apply : forall a. a -> a\n";
const MAKE: &str = "module Make(K : Identity) : Wrapper =\n  label : String -> String\n  let label name = \"wrapped(\" ++ K.identity name ++ \")\"\n\n  double_apply : a -> a\n  let double_apply x = K.identity (K.identity x)\n";

fn with_functor() -> Session {
    let mut session = Session::new();
    accept(&mut session, "import Std.Base exposing (identity)");
    accept(&mut session, IDENTITY);
    accept(&mut session, WRAPPER);
    accept(&mut session, MAKE);
    session
}

#[test]
fn a_functor_from_an_earlier_phrase_applies_in_a_later_one() {
    let mut session = with_functor();
    accept(&mut session, "module Wrapped = Make(Std.Base)");
    accept(&mut session, "Wrapped.label \"a\"");
    assert_eq!(type_of(&session, "it"), "String");
    accept(&mut session, "Wrapped.double_apply 2");
    assert_eq!(type_of(&session, "it"), "Int");
}

#[test]
fn a_module_alias_stays_visible_to_later_phrases() {
    let mut session = Session::new();
    accept(&mut session, "import Std.Base");
    accept(&mut session, "module Alias = Std.Base");
    accept(&mut session, "Alias.identity 3");
    assert_eq!(type_of(&session, "it"), "Int");
    accept(&mut session, "import List");
    accept(&mut session, "module Alias = List");
    accept(&mut session, "Alias.reverse [1]");
    assert_eq!(type_of(&session, "it"), "List Int");
}

#[test]
fn an_inline_module_stays_private_to_its_phrase() {
    let mut session = Session::new();
    accept(
        &mut session,
        "module Inner exposing (x) =\n  let x = 1\n\nlet y = Inner.x\n",
    );
    accept(&mut session, "y + 1");
    assert_eq!(type_of(&session, "it"), "Int");
    let diagnostics = reject(&mut session, "Inner.x");
    let all = shown(&diagnostics);
    assert!(all.contains("unknown module `Inner`"), "{all}");
    assert!(!all.contains("Repl.P"), "{all}");
}

#[test]
fn an_application_inside_the_functor_phrase_still_wins() {
    let mut session = with_functor();
    accept(
        &mut session,
        "module Make(K : Identity) : Wrapper =\n  label : String -> String\n  let label name = \"same(\" ++ K.identity name ++ \")\"\n\n  double_apply : a -> a\n  let double_apply x = K.identity (K.identity x)\n\nmodule Same = Make(Std.Base)\n",
    );
    accept(&mut session, "Same.label \"a\"");
    assert_eq!(type_of(&session, "it"), "String");
}

#[test]
fn an_error_inside_a_module_the_phrase_declares_rejects_the_phrase() {
    let mut session = with_functor();
    let diagnostics = reject(
        &mut session,
        "module Make(K : Identity) : Wrapper =\n  label : String -> String\n  let label name = name\n\n  double_apply : a -> a\n  let double_apply x = K.identity (K.identity x)\n\nmodule Same = Make(Std.Base)\n",
    );
    let shortened: Vec<_> = (diagnostics.iter())
        .filter(|d| d.code == codes::T097)
        .collect();
    assert_eq!(shortened.len(), 1, "{}", shown(&diagnostics));
    assert!(shortened[0].message.contains("let label name = name"));
    assert!(
        !shown(&diagnostics).contains("Repl.P"),
        "{}",
        shown(&diagnostics)
    );
    accept(&mut session, "module Wrapped = Make(Std.Base)");
    accept(&mut session, "Wrapped.label \"a\"");
    assert_eq!(type_of(&session, "it"), "String");
}

#[test]
fn an_unknown_functor_is_reported_once_on_its_name() {
    let mut session = Session::new();
    let input = "module Wrapped = Nope(Prelude)";
    let diagnostics = reject(&mut session, input);
    let errors: Vec<_> = diagnostics
        .iter()
        .filter(|d| d.code == codes::R003)
        .collect();
    assert_eq!(errors.len(), 1, "{}", shown(&diagnostics));
    assert!(
        errors[0].message.contains("Nope"),
        "{}",
        shown(&diagnostics)
    );
    assert!(
        !shown(&diagnostics).contains("Repl.P"),
        "{}",
        shown(&diagnostics)
    );
    let span = errors[0].span.expect("R003 has a span");
    let start = input.find("Nope").expect("functor name");
    assert_eq!((span.start as usize, span.end as usize), (start, start + 4));
}

#[test]
fn a_failed_phrase_leaves_the_functor_usable() {
    let mut session = with_functor();
    reject(&mut session, "module Broken = Make(Missing)");
    accept(&mut session, "module Wrapped = Make(Std.Base)");
    accept(&mut session, "Wrapped.label \"b\"");
    assert_eq!(type_of(&session, "it"), "String");
}
