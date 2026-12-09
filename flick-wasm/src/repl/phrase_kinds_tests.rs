use serde_json::Value;

use super::ReplSession;

fn submit(session: &mut ReplSession, input: &str) -> Value {
    let reply: Value = serde_json::from_str(&session.submit(input)).expect("valid JSON");
    assert_eq!(reply["ok"], true, "`{input}` failed: {reply}");
    reply
}

/// The JS engine runs only the chunks a submit returns, so the module a
/// functor application creates has to arrive with the phrase that applies it.
#[test]
fn a_functor_application_ships_its_module_to_the_js_engine_once() {
    let mut session = ReplSession::new();
    // `identity` is std's, in its module `Std.Base`
    submit(&mut session, "import Std.Base");
    submit(
        &mut session,
        "type module Identity =\n  identity : forall a. a -> a\n",
    );
    submit(
        &mut session,
        "type module Wrapper =\n  label : String -> String\n",
    );
    submit(
        &mut session,
        "module Make(K : Identity) : Wrapper =\n  label : String -> String\n  let label name = \"wrapped(\" ++ K.identity name ++ \")\"\n",
    );
    submit(&mut session, "module Wrapped = Make(Std.Base)");
    let used = submit(&mut session, "Wrapped.label \"a\"");
    let imports = used["js"]["imports"].as_array().expect("imports");
    assert!(
        imports.iter().any(|i| i == "Repl.P5.Wrapped"),
        "{}",
        used["js"]
    );
    let module = &used["js"]["builtins"]["Repl/P5/Wrapped.js"];
    assert!(
        module.as_str().is_some_and(|code| code.contains("label")),
        "{}",
        used["js"]
    );
    let again = submit(&mut session, "Wrapped.label \"b\"");
    assert!(again["js"]["builtins"].get("Repl/P5/Wrapped.js").is_none());
}

/// A class method signature has no code of its own, so a phrase declaring a
/// class hands the VM no global for it; its instance carries the code.
#[test]
fn a_class_and_its_instance_reach_the_vm_and_a_later_call_uses_them() {
    let mut session = ReplSession::new();
    submit(&mut session, "type Shape = Circle Float | Square Float");
    submit(
        &mut session,
        "class Area a =\n  area : a -> Float\n\ninstance Area Shape =\n  let area s =\n    match s with\n    | Circle r -> 3.0 * r * r\n    | Square w -> w * w\n",
    );
    let call = submit(&mut session, "area (Square 2.0)");
    assert_eq!(call["phrase"]["value_type"], "Float", "{call}");
}

/// `std`'s `Traversable List` names the language's `Functor List` as its
/// superclass: a phrase that reaches `Std.Base` ships `Instances` too.
#[test]
fn a_phrase_ships_the_module_of_a_superclass_instance() {
    let mut session = ReplSession::new();
    submit(&mut session, "import Std.Base");
    let used = submit(&mut session, "Std.Base.identity 3");
    let builtins = used["js"]["builtins"].as_object().expect("builtins");
    assert!(builtins.contains_key("Std/Base.js"), "{}", used["js"]);
    assert!(builtins.contains_key("Instances.js"), "{}", used["js"]);
}
