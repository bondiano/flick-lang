use super::tests::fixture_of;
use super::{Symbol, Target};
use crate::diagnostics::Diagnostic;
use crate::iface::Namespace;

#[test]
fn constructor_payload_binders_keep_their_hover_definition_and_rename_ranges() {
    let f = fixture_of(&[
        (
            "src/App/Domain.fl",
            "module App.Domain exposing (CliError(..), Box(..), fail)

type error CliError = CliError String

type Box = Box String

fail : Unit ->{; CliError} String
let fail () = Fail.fail (CliError \"broken\")
",
        ),
        (
            "src/App/Main.fl",
            "module App.Main exposing (..)

import App.Domain as Cli exposing (Box(..))

handled : Unit ->{} String
let handled () =
  try Cli.fail () with
  | Cli.CliError message -> message

qualified : Cli.Box -> String
let qualified box =
  match box with
  | Cli.Box qualified_message -> qualified_message

unqualified : Cli.Box -> String
let unqualified box =
  match box with
  | Box plain_message -> plain_message
",
        ),
    ]);
    let ide = f.ide();
    assert!(
        ide.analysis.diagnostics.iter().all(Diagnostic::unnecessary),
        "{:?}",
        ide.analysis.diagnostics
    );
    let file = f.file("App.Main");
    for (pattern, constructor, name) in [
        ("Cli.CliError message", "CliError", "message"),
        ("Cli.Box qualified_message", "Box", "qualified_message"),
        ("Box plain_message", "Box", "plain_message"),
    ] {
        let start = f.at("App.Main", &format!("{name} ->"), 0);
        let binder = (start, start + u32::try_from(name.len()).expect("small"));
        let body = f.at("App.Main", name, 1);
        let body_range = (body, body + u32::try_from(name.len()).expect("small"));
        let local = Symbol::Local {
            file,
            binder,
            name: name.into(),
        };
        for range in [binder, body_range] {
            let (markdown, hovered) = ide.hover(file, range.0 + 1).expect("binder hover");
            assert!(markdown.contains(&format!("{name} : String")), "{markdown}");
            assert_eq!(hovered, range);
            assert_eq!(
                ide.symbol_at(file, range.0 + 1),
                Some((local.clone(), range))
            );
            let definition = ide.definition(&local).expect("binder definition");
            assert_eq!(definition.target, Target::File(file));
            assert_eq!((definition.start, definition.end), binder);
            let mut expected = vec![(file, binder), (file, body_range)];
            expected.sort();
            assert_eq!(
                ide.rename(file, range.0 + 1, "renamed")
                    .expect("local rename"),
                expected
            );
        }
        let start = f.at("App.Main", pattern, 0)
            + u32::try_from(pattern.find(constructor).expect("constructor")).expect("small");
        let constructor_range = (
            start,
            start + u32::try_from(constructor.len()).expect("small"),
        );
        let (symbol, range) = ide.symbol_at(file, start + 1).expect("constructor symbol");
        assert_eq!(range, constructor_range);
        assert!(matches!(&symbol, Symbol::Entity(e)
            if e.namespace == Namespace::Constructor && e.name == constructor));
        let (markdown, range) = ide.hover(file, start + 1).expect("constructor hover");
        assert!(markdown.contains(&format!("{constructor} :")), "{markdown}");
        assert_eq!(range, constructor_range);
        let definition = ide.definition(&symbol).expect("constructor definition");
        assert_eq!(definition.target, Target::File(f.file("App.Domain")));
        assert_eq!(
            &ide.sources.get(f.file("App.Domain")).text
                [definition.start as usize..definition.end as usize],
            constructor
        );
        let edits = ide
            .rename(file, start + 1, "Renamed")
            .expect("constructor rename");
        assert!(edits.contains(&(file, constructor_range)), "{edits:?}");
        assert!(!edits.contains(&(file, binder)), "{edits:?}");
    }
}

#[test]
fn private_route_constructor_patterns_show_types_and_documentation() {
    let source = "module App.Pages exposing (profile)

import Atom
import Codec
import Schema

type error NotFound = NotFound
  deriving Schema

type Page =
  /// The landing page.
  | Home
  /// A user profile by numeric identifier.
  | User Float
  deriving Schema, Url

page : Atom.Writable Page
let page = Atom.route Page.url Home

name : Float ->{; NotFound} String
let name id =
  if id == 404 then Fail.fail NotFound else show id

profile : Atom.Atom (Atom.Async String {NotFound})
let profile =
  Atom.serializable_result
    (Codec.json Schema.string)
    (Codec.json NotFound.schema)
    (Atom.loader page (fun p -> task {
      match p with
      | Home -> \"home\"
      | User 404 ->
        let _ = name 404
        Fail.fail NotFound
      | User id -> name id
    }))
";
    let f = fixture_of(&[("src/App/Pages.fl", source)]);
    let ide = f.ide();
    assert!(
        ide.analysis.diagnostics.iter().all(Diagnostic::unnecessary),
        "{:?}",
        ide.analysis.diagnostics
    );
    let file = f.file("App.Pages");
    for (pattern, name, ty, docs) in [
        ("Home ->", "Home", "Page", "The landing page."),
        (
            "User 404",
            "User",
            "Float -> Page",
            "A user profile by numeric identifier.",
        ),
        (
            "User id ->",
            "User",
            "Float -> Page",
            "A user profile by numeric identifier.",
        ),
    ] {
        let start = f.at("App.Pages", pattern, 0);
        let (markdown, range) = ide.hover(file, start + 1).expect("constructor hover");
        assert!(markdown.contains(&format!("{name} : {ty}")), "{markdown}");
        assert!(markdown.contains(docs), "{markdown}");
        assert_eq!(
            range,
            (start, start + u32::try_from(name.len()).expect("small"))
        );
    }
    let start = f.at("App.Pages", "id -> name", 0);
    let (markdown, range) = ide.hover(file, start + 1).expect("payload binder hover");
    assert!(markdown.contains("id : Float"), "{markdown}");
    assert_eq!(range, (start, start + 2));
}

#[test]
fn postfix_catch_hover_semantic_tokens_and_folding() {
    let source = "\
module App.CatchIde exposing (..)

type error NotFound = NotFound String

load : String ->{; NotFound} String
let load key = Fail.fail (NotFound key)

recover : String ->{} String
let recover key =
  load key catch
  | NotFound missing -> missing

labels : { catch : Int } -> Int
let labels r =
  let box = { catch = r.catch }
  let { catch = count } = box
  count
";
    let f = fixture_of(&[("src/App/CatchIde.fl", source)]);
    let ide = f.ide();
    assert!(
        ide.analysis.diagnostics.iter().all(Diagnostic::unnecessary),
        "{:?}",
        ide.analysis.diagnostics
    );
    let file = f.file("App.CatchIde");

    // Hover on `catch` keyword, error constructor, and payload binder.
    let catch_kw = f.at("App.CatchIde", "catch\n", 0);
    let (kw_hover, _) = ide.hover(file, catch_kw + 1).expect("catch keyword hover");
    assert!(
        kw_hover.contains("catch") && kw_hover.contains("String"),
        "{kw_hover}"
    );

    let ctor = f.at("App.CatchIde", "NotFound missing", 0);
    let (ctor_hover, _) = ide.hover(file, ctor + 1).expect("ctor hover");
    assert!(
        ctor_hover.contains("NotFound : String -> NotFound"),
        "{ctor_hover}"
    );

    let binder = f.at("App.CatchIde", "missing ->", 0);
    let (binder_hover, _) = ide.hover(file, binder + 1).expect("binder hover");
    assert!(binder_hover.contains("missing : String"), "{binder_hover}");

    // Semantic tokens: `catch` keyword is `keyword`, `NotFound` is `enumMember`,
    // while record field label `catch` is NOT `keyword`.
    let tokens = ide.semantic_tokens(file);
    let token_at = |at: u32| {
        tokens
            .iter()
            .find(|(s, e, _)| *s <= at && at < *e)
            .map(|(_, _, k)| super::tokens::TOKEN_TYPES[*k as usize])
    };
    assert_eq!(token_at(catch_kw), Some("keyword"));
    assert_eq!(token_at(ctor), Some("enumMember"));
    let field_label = f.at("App.CatchIde", "catch = r.catch", 0);
    assert_ne!(token_at(field_label), Some("keyword"));

    // Folding range includes the multiline `CatchExpr`.
    let folds = ide.folding_ranges(file);
    let catch_start = f.at("App.CatchIde", "load key catch", 0);
    let catch_end =
        f.at("App.CatchIde", "-> missing", 0) + u32::try_from("-> missing".len()).expect("small");
    assert!(
        folds
            .iter()
            .any(|&(s, e)| s == catch_start && e == catch_end),
        "expected fold ({catch_start}, {catch_end}) in {folds:?}"
    );
}

#[test]
fn multi_error_or_pattern_hover_completion_and_catch_try_refactors() {
    let f = fixture_of(&[
        (
            "src/App/MultiOr.fl",
            "module App.MultiOr exposing (..)

type error NotFound = NotFound String

type error Forbidden = Forbidden String

type error Timeout = Timeout

load : Int ->{; NotFound, Forbidden, Timeout} String
let load n =
  if n == 0 then Fail.fail (NotFound \"a\")
  else if n == 1 then Fail.fail (Forbidden \"b\")
  else Fail.fail Timeout

from_catch : Int ->{} String
let from_catch n =
  load n catch
  | NotFound msg | Forbidden msg -> msg
  | Timeout -> \"timeout\"

from_try : Int ->{} String
let from_try n =
  try load n with
  | NotFound msg | Forbidden msg -> msg
  | Timeout -> \"timeout\"
",
        ),
        (
            "src/App/MultiOrComplete.fl",
            concat!(
                "module App.MultiOrComplete exposing (..)\n\n",
                "import App.MultiOr exposing (NotFound(..), Forbidden(..), Timeout(..), load)\n\n",
                "completing : Int ->{; NotFound, Forbidden, Timeout} String\n",
                "let completing n =\n",
                "  load n catch\n",
                "  | NotFound _ | \n",
            ),
        ),
    ]);
    let ide = f.ide();
    let file = f.file("App.MultiOr");

    // Hover on both error constructors and both shared binders.
    let nf_ctor = f.at("App.MultiOr", "NotFound msg |", 0);
    let (h, _) = ide.hover(file, nf_ctor + 1).expect("NotFound hover");
    assert!(h.contains("NotFound : String -> NotFound"), "{h}");

    let fb_ctor = f.at("App.MultiOr", "Forbidden msg ->", 0);
    let (h, _) = ide.hover(file, fb_ctor + 1).expect("Forbidden hover");
    assert!(h.contains("Forbidden : String -> Forbidden"), "{h}");

    let msg_first = f.at("App.MultiOr", "msg | Forbidden", 0);
    let (h, _) = ide.hover(file, msg_first + 1).expect("first binder hover");
    assert!(h.contains("msg : String"), "{h}");

    let msg_second = f.at("App.MultiOr", "msg -> msg", 0);
    let (h, _) = ide
        .hover(file, msg_second + 1)
        .expect("second binder hover");
    assert!(h.contains("msg : String"), "{h}");

    // Completion after `| NotFound _ | ` offers the error constructors in scope.
    let comp_file = f.file("App.MultiOrComplete");
    let after_pipe = f.at("App.MultiOrComplete", "| NotFound _ | ", 0)
        + u32::try_from("| NotFound _ | ".len()).expect("small");
    let items = ide.complete(comp_file, after_pipe, false);
    assert!(
        items.iter().any(|c| c.label == "Forbidden") && items.iter().any(|c| c.label == "Timeout"),
        "expected error constructors in completion: {:?}",
        items.iter().map(|c| &c.label).collect::<Vec<_>>()
    );

    // Refactor actions: `catch` <-> `try ... with` work on multi-error or-patterns.
    let catch_kw = f.at("App.MultiOr", "catch\n  | NotFound msg", 0);
    let actions = ide.actions(file, catch_kw + 1, catch_kw + 1);
    assert!(
        actions
            .iter()
            .any(|a| a.title == "rewrite `catch` as `try … with`"),
        "expected catch->try action in {:?}",
        actions.iter().map(|a| &a.title).collect::<Vec<_>>()
    );

    let try_kw = f.at("App.MultiOr", "try load n with", 0);
    let actions = ide.actions(file, try_kw + 1, try_kw + 1);
    assert!(
        actions
            .iter()
            .any(|a| a.title == "rewrite `try … with` as `catch`"),
        "expected try->catch action in {:?}",
        actions.iter().map(|a| &a.title).collect::<Vec<_>>()
    );
}
