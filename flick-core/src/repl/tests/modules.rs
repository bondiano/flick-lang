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
fn an_inline_module_stays_visible_to_later_phrases_and_hides_privates() {
    let mut session = Session::with_target("vm");
    accept(&mut session, "import Platform");
    accept(
        &mut session,
        "module Greeting exposing (greet) =\n  let mark = \"!\"\n\n  greet : String -> String\n  let greet name = \"Hello, \\{name}\\{mark}\"\n",
    );
    accept(&mut session, "Greeting.greet \"modules\"");
    assert_eq!(type_of(&session, "it"), "String");
    accept(
        &mut session,
        "let! () = Platform.stdout_line (Greeting.greet \"modules\")",
    );

    // Non-exposed members stay private.
    let priv_diags = reject(&mut session, "Greeting.mark");
    let priv_all = shown(&priv_diags);
    assert!(
        priv_diags.iter().any(|d| d.code == codes::R004),
        "expected private-member error R004, got: {priv_all}"
    );
    assert!(!priv_all.contains("Repl.P"), "{priv_all}");

    // Inspection commands see the inline module by its local name.
    let browse = session.browse_module("Greeting").expect("browse Greeting");
    assert!(browse.contains("greet : String -> String"), "{browse}");
    assert!(!browse.contains("mark"), "{browse}");
    let info = session
        .info_of("Greeting.greet")
        .expect("info Greeting.greet");
    assert!(info.contains("String -> String"), "{info}");

    // Redefining the inline module replaces it in later phrases.
    accept(
        &mut session,
        "module Greeting exposing (greet) =\n  greet : Int -> Int\n  let greet n = n + 1\n",
    );
    accept(&mut session, "Greeting.greet 41");
    assert_eq!(type_of(&session, "it"), "Int");

    // Rolling back restores the earlier module cleanly.
    assert!(session.rollback_last());
    assert!(session.rollback_last());
    accept(&mut session, "Greeting.greet \"again\"");
    assert_eq!(type_of(&session, "it"), "String");
}

#[test]
fn an_inline_module_with_following_decls_works_in_same_and_later_phrases() {
    let mut session = Session::new();
    accept(
        &mut session,
        "module Inner exposing (x) =\n  let x = 1\n\nlet y = Inner.x\n",
    );
    accept(&mut session, "y + Inner.x");
    assert_eq!(type_of(&session, "it"), "Int");
}

#[test]
fn an_error_inside_an_inline_module_maps_to_user_span_without_leaking_repl_path() {
    let mut session = Session::with_target("vm");
    let input = "module Broken exposing (bad) =\n  bad : Int\n  let bad = \"oops\"\n";
    let diags = reject(&mut session, input);
    let err = diags
        .iter()
        .find(|d| d.code == codes::T003)
        .unwrap_or_else(|| panic!("expected T003: {}", shown(&diags)));
    let span = err.span.expect("T003 span");
    assert_eq!(&input[span.range()], "\"oops\"");
    assert!(!shown(&diags).contains("Repl.P"), "{}", shown(&diags));
}

#[test]
fn plugin_declarations_refined_types_deriving_schema_and_proofs_work_across_phrases() {
    // 1. `refined type` inside an inline module and at top level (`tour/guarantees/invariants.fl`).
    let mut session = Session::with_target("vm");
    session.use_package_picker();
    accept(
        &mut session,
        "module Ports exposing (Port, default_port) =\n  refined type Port = Int where fun n -> n > 0 && n < 65536\n  default_port : Port\n  let default_port = Port.prove 8080\n",
    );
    accept(
        &mut session,
        "refined type Positive = Int where fun n -> n > 0",
    );
    accept(
        &mut session,
        "positive_port : Ports.Port -> Positive\nlet positive_port port = Positive.prove (Ports.Port.value port)",
    );
    accept(
        &mut session,
        "Positive.value (positive_port Ports.default_port)",
    );
    assert_eq!(type_of(&session, "it"), "Int");

    // 2. Multiple top-level `suite`/`test` phrases shadow `tests` cleanly without FLICK-R009
    //    and `$`-prefixed exports do not break subsequent phrases.
    accept(&mut session, "import Test exposing (expect, to)");
    accept(
        &mut session,
        "suite \"math\" {\n  test \"adds\" {\n    expect (1 + 1) |> to.equal 2\n  }\n}",
    );
    accept(
        &mut session,
        "test \"multiplies\" {\n  expect (2 * 3) |> to.equal 6\n}",
    );
    accept(&mut session, "1 + 2");
    assert_eq!(type_of(&session, "it"), "Int");

    // 3. `deriving Schema` companion (`Named$schema`) must not emit `$` into `exposing (...)`,
    //    and keeps `Codec`/`Schema` reachable across later phrases just like a single file.
    accept(&mut session, "import Json");
    accept(
        &mut session,
        "type alias Named = { name : String }\n  deriving Schema",
    );
    accept(
        &mut session,
        "let decode_named text = Result.bind (Codec.decode_result (Codec.json Named.schema)) (Json.parse text)",
    );

    // 4. `proof` lemmas declared in earlier phrases are visible in later proof bundles (`tour/guarantees/laws.fl`).
    accept(&mut session, "type Maybe a = Empty | Full a");
    accept(
        &mut session,
        "instance Functor Maybe =\n  let map = fun\n    | _, Empty -> Empty\n    | f, Full x -> Full (f x)",
    );
    accept(
        &mut session,
        "proof maybe_identity (v : Maybe a)\nwhere equal (map (fun x -> x) v) v =\n  match v with\n  | Empty -> refl\n  | Full x -> refl",
    );
    accept(
        &mut session,
        "proof maybe_composition (g : b -> c) (h : a -> b) (v : Maybe a)\nwhere equal (map (fun x -> g (h x)) v) (map g (map h v)) =\n  match v with\n  | Empty -> refl\n  | Full x -> refl",
    );
    accept(
        &mut session,
        "proof maybe\nwhere lawful Functor Maybe = {\n  identity = maybe_identity\n  composition = maybe_composition\n}",
    );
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
