use super::super::tests::fixture_of;
use crate::ide::{Location, Target};
use crate::types::builtin_sources;

const MAIN: &str = "module App.Main exposing (..)

import Ui exposing (plugin ui)
import Check

/// A person.
type alias User =
  {
    /// The full name.
    name : String;
    /// Age in years.
    age : Float;
  }

type Shape =
  /// A round one, by its radius.
  | Circle Float
  | Square Float

older : User -> Float
let older user = user.age + 1

make : String -> User
let make n = { name = n; age = 0 }

rename : User -> User
let rename u = { ...u; age = 2 }

years : User -> Float
let years { age } = age

area : Shape -> Float
let area s =
  match s with
  | Circle r -> r
  | Square a -> a

page : Ui.View Unit
let page = Ui.view (fun () -> ui { div { class_name = \"page\" } })

small : Check Float
let small =
  Check.between { minimum = 0; maximum = 5; exclusiveMinimum = false; exclusiveMaximum = false }
";

fn hover(needle: &str, nth: usize) -> String {
    let f = fixture_of(&[("src/App/Main.fl", MAIN)]);
    let ide = f.ide();
    let at = f.at("App.Main", needle, nth) + 1;
    ide.hover(f.file("App.Main"), at)
        .unwrap_or_else(|| panic!("hover {needle} {nth}"))
        .0
}

#[test]
fn a_field_shows_its_type_comment_and_record() {
    let want = "```flick\nage : Float\n```\n\nAge in years.\n\nfield of `User` from `App.Main`";
    // the declaration, an access, a literal, an update and a pattern
    for nth in 0..5 {
        assert_eq!(hover("age", nth), want, "occurrence {nth}");
    }
}

#[test]
fn a_field_leads_to_its_declaration() {
    let f = fixture_of(&[("src/App/Main.fl", MAIN)]);
    let ide = f.ide();
    let file = f.file("App.Main");
    let declared = f.at("App.Main", "age", 0);
    // an access, a literal, an update and a pattern
    for nth in 1..5 {
        assert_eq!(
            ide.field_definitions(file, f.at("App.Main", "age", nth) + 1),
            [Location {
                target: Target::File(file),
                start: declared,
                end: declared + 3
            }],
            "age {nth}"
        );
    }
    let [ui_at] = &ide.field_definitions(file, f.at("App.Main", "class_name", 0) + 1)[..] else {
        panic!("class_name");
    };
    let Target::File(ui_file) = ui_at.target else {
        panic!(
            "expected file target for class_name, got {:?}",
            ui_at.target
        );
    };
    let ui_text = &f.sources.get(ui_file).text;
    assert_eq!(
        &ui_text[ui_at.start as usize..ui_at.end as usize],
        "class_name"
    );

    let [at] = &ide.field_definitions(file, f.at("App.Main", "maximum", 0) + 1)[..] else {
        panic!("maximum");
    };
    assert_eq!(at.target, Target::Builtin("Check".into()), "maximum");
    let text = builtin_sources()
        .iter()
        .find(|(n, _)| *n == "Check")
        .expect("builtin")
        .1;
    assert_eq!(&text[at.start as usize..at.end as usize], "maximum");
}

#[test]
fn a_field_before_a_non_overriding_spread_keeps_its_declared_record() {
    let source = "module App.Main exposing (..)\ntype alias User = { name : String; age : Int }\nmake : User\nlet make = { name = \"Ada\"; ...{ age = 1 } }\n";
    let f = fixture_of(&[("src/App/Main.fl", source)]);
    let ide = f.ide();
    let file = f.file("App.Main");
    let declared = f.at("App.Main", "name :", 0);
    let written = f.at("App.Main", "name =", 0) + 1;
    assert_eq!(
        ide.field_definitions(file, written),
        [Location {
            target: Target::File(file),
            start: declared,
            end: declared + 4
        }]
    );
    assert!(
        ide.hover(file, written)
            .expect("field hover")
            .0
            .contains("field of `User`")
    );
}

#[test]
fn punned_record_field_hover_definition_references_and_tokens_work() {
    let source = "module App.Main exposing (..)\n\ntype alias User = {\n  /// The display name.\n  name : String\n  age : Int\n}\n\nmake : String -> Int -> User\nlet make name age = { name; age }\n\nbump : User -> Int -> User\nlet bump user age = { ...user; age }\n";
    let f = fixture_of(&[("src/App/Main.fl", source)]);
    let ide = f.ide();
    let file = f.file("App.Main");
    let pun_name = f.at("App.Main", "{ name; age }", 0) + 2;
    let pun_age = f.at("App.Main", "{ ...user; age }", 0) + 11;
    let decl_name = f.at("App.Main", "name : String", 0);
    let param_name = f.at("App.Main", "let make name", 0) + 9;

    // Hover on punned field shows BOTH field type/docs and local binding.
    let (hover, range) = ide.hover(file, pun_name).expect("punned hover");
    assert_eq!(range, (pun_name, pun_name + 4));
    assert!(hover.contains("field of `User`"), "{hover}");
    assert!(hover.contains("The display name."), "{hover}");
    assert!(
        hover.contains("\n\n---\n\n```flick\nname : String\n```"),
        "{hover}"
    );

    // Field definition reaches `User.name`; symbol definition reaches parameter `name`.
    assert_eq!(
        ide.field_definitions(file, pun_name),
        [Location {
            target: Target::File(file),
            start: decl_name,
            end: decl_name + 4,
        }]
    );
    let (sym, _) = ide.symbol_at(file, pun_name).expect("local symbol");
    let def = ide.definition(&sym).expect("param def");
    assert_eq!((def.start, def.end), (param_name, param_name + 4));

    // References to the local parameter include the punned occurrence.
    let local_refs = ide.references(&sym);
    assert!(
        local_refs.contains(&(file, (pun_name, pun_name + 4))),
        "{local_refs:?}"
    );

    // References to the field `User.age` include the punned spread update occurrence.
    let decl_age = f.at("App.Main", "age : Int", 0);
    let (field_sym, _) = ide.symbol_at(file, decl_age).expect("field symbol");
    let field_refs = ide.references(&field_sym);
    assert!(
        field_refs.contains(&(file, (pun_age, pun_age + 3))),
        "{field_refs:?}"
    );

    // Semantic tokens emit the punned identifier cleanly without duplicating the span.
    let tokens = ide.semantic_tokens(file);
    assert_eq!(
        tokens.iter().filter(|&&(s, _, _)| s == pun_name).count(),
        1,
        "{tokens:?}"
    );
}

#[test]
fn a_constructor_shows_its_comment() {
    assert!(hover("Circle r", 0).contains("A round one, by its radius."));
}

#[test]
fn a_prop_of_an_element_shows_its_comment() {
    let shown = hover("class_name", 0);
    assert!(
        shown.starts_with("```flick\nclass_name : String\n```"),
        "{shown}"
    );
    assert!(shown.contains("The CSS classes of the element"), "{shown}");
    assert!(
        shown.ends_with("field of `ElementProps` from `Ui`"),
        "{shown}"
    );
}

#[test]
fn a_field_of_a_signature_shows_its_comment() {
    assert_eq!(
        hover("maximum", 0),
        "```flick\nmaximum : Float\n```\n\nThe upper bound.\n\nfield of `between` from `Check`"
    );
}

#[test]
fn a_codec_label_shows_its_field_type() {
    let source = "module App.Main exposing (..)

import Codec
import Checks

refined type Email = String where Checks.email
  deriving Schema

type alias Profile = {
  email : Email;
  nickname : Option String;
} deriving Schema

profile_json : PureCodec Json Profile
let profile_json = codec Profile.schema {
  email = field \"email_address\" Email.json;
  nickname = field \"nickname\" (option_as_null String.json);
}
";
    let f = fixture_of(&[("src/App/Main.fl", source)]);
    let ide = f.ide();
    let file = f.file("App.Main");
    for (label, ty) in [("email", "Email"), ("nickname", "Option String")] {
        let start = f.at("App.Main", &format!("{label} ="), 0);
        let end = start + u32::try_from(label.len()).expect("small");
        for offset in start..end {
            let (shown, range) = ide.hover(file, offset).expect("codec field hover");
            assert_eq!(
                shown,
                format!("```flick\n{label} : {ty}\n```\n\nfield of `Profile`")
            );
            assert_eq!(range, (start, end));
        }
    }
}

#[test]
fn nested_record_update_path_supports_hover_definition_completion_and_rename() {
    let source = r#"module App.Main exposing (..)

type alias Address = { city : String; zip : String }
type alias User = { name : String; address : Address }
type alias State = { user : User; active : Bool }

update : State -> State
let update state = { ...state; user.address.city = "London" }
"#;
    let f = fixture_of(&[("src/App/Main.fl", source)]);
    let ide = f.ide();
    let file = f.file("App.Main");

    // Hover and go-to-definition on every segment of `user.address.city`.
    let path_at = f.at("App.Main", "user.address.city", 0);
    for (offset, label, ty, owner, decl_needle) in [
        (path_at + 1, "user", "User", "State", "user : User"),
        (
            path_at + 6,
            "address",
            "Address",
            "User",
            "address : Address",
        ),
        (path_at + 14, "city", "String", "Address", "city : String"),
    ] {
        let (shown, _) = ide.hover(file, offset).expect("segment hover");
        assert!(
            shown.contains(&format!("{label} : {ty}"))
                && shown.contains(&format!("field of `{owner}`")),
            "{label}: {shown}"
        );
        let defs = ide.field_definitions(file, offset);
        assert_eq!(
            defs.len(),
            1,
            "expected 1 definition for {label}, got {defs:?}"
        );
        assert_eq!(defs[0].start, f.at("App.Main", decl_needle, 0));
    }

    // Renaming any segment (`city`, `address`, `user`) renames both the
    // declaration and the segment inside `user.address.city`.
    for (offset, old, new_name) in [
        (path_at + 14, "city", "city_name"),
        (path_at + 6, "address", "addr"),
        (path_at + 1, "user", "user_data"),
    ] {
        let edits = ide
            .rename(file, offset, new_name)
            .unwrap_or_else(|e| panic!("rename {old} -> {new_name} failed: {e}"));
        assert!(
            edits
                .iter()
                .any(|(_, range)| range.0 <= offset && offset <= range.1),
            "rename of `{old}` must include the dotted update segment: {edits:?}"
        );
    }

    // Completion after `user.` and `user.address.` inside `{ ...state; ... }`.
    let partial_user = r"module App.Main exposing (..)
type alias Address = { city : String; zip : String }
type alias User = { name : String; address : Address }
type alias State = { user : User; active : Bool }
let update (state : State) = { ...state; user. }
";
    let f1 = fixture_of(&[("src/App/Main.fl", partial_user)]);
    let at_user = f1.at("App.Main", "user.", 0) + 4;
    let labels1: Vec<String> = f1
        .ide()
        .complete(f1.file("App.Main"), at_user, true)
        .into_iter()
        .map(|c| c.label)
        .collect();
    assert_eq!(labels1, ["address", "name"]);

    let partial_addr = r"module App.Main exposing (..)
type alias Address = { city : String; zip : String }
type alias User = { name : String; address : Address }
type alias State = { user : User; active : Bool }
let update (state : State) = { ...state; user.address. }
";
    let f2 = fixture_of(&[("src/App/Main.fl", partial_addr)]);
    let at_addr = f2.at("App.Main", "user.address.", 0) + 12;
    let labels2: Vec<String> = f2
        .ide()
        .complete(f2.file("App.Main"), at_addr, true)
        .into_iter()
        .map(|c| c.label)
        .collect();
    assert_eq!(labels2, ["city", "zip"]);
}

#[test]
fn optional_record_fields_hover_and_completion_prioritize_required_fields() {
    let source = r#"module App.Main exposing (..)

type alias Filter = {
  /// Optional tag filter.
  tag? : String
  limit : Int
  slug? : String
  offset : Int
}

read : Filter -> Option String
let read f = f.tag

make_lit : Filter
let make_lit = { slug = Some "hi";  }

make_upd : Filter -> Filter
let make_upd f = { ...f;  }
"#;
    let f = fixture_of(&[("src/App/Main.fl", source)]);
    let ide = f.ide();
    let file = f.file("App.Main");

    // Hover on the optional field declaration shows `tag? : String` and notes optionality.
    let decl_at = f.at("App.Main", "tag? : String", 0);
    let (decl_hover, _) = ide.hover(file, decl_at + 1).expect("decl hover");
    assert!(
        decl_hover.contains("tag? : String")
            && decl_hover.contains("Optional tag filter.")
            && decl_hover.contains("optional field of `Filter`"),
        "{decl_hover}"
    );

    // Hover on `f.tag` shows `Option String` and notes optionality.
    let use_at = f.at("App.Main", "f.tag", 0) + 2;
    let (use_hover, _) = ide.hover(file, use_at).expect("field use hover");
    assert!(
        use_hover.contains("tag : Option String")
            && use_hover.contains("optional field of `Filter`"),
        "{use_hover}"
    );

    // Record literal completion lists missing required fields (`limit`, `offset`) before optional `tag`
    // and omits already-written `slug`.
    let lit_at = f.at("App.Main", "{ slug = Some \"hi\";  }", 0)
        + u32::try_from("{ slug = Some \"hi\"; ".len()).expect("small");
    let lit_items = ide.complete(file, lit_at, false);
    let labels: Vec<&str> = lit_items.iter().map(|c| c.label.as_str()).collect();
    assert_eq!(labels, vec!["limit", "offset", "tag"], "{lit_items:?}");
    assert_eq!(lit_items[0].sort, 0);
    assert_eq!(lit_items[1].sort, 0);
    assert_eq!(lit_items[2].sort, 1);
    assert!(
        lit_items[2]
            .detail
            .as_deref()
            .is_some_and(|d| d.contains("Option String") && d.contains("(optional)")),
        "{:?}",
        lit_items[2]
    );

    // Spread update completion also prioritizes required fields ahead of optional fields.
    let upd_at =
        f.at("App.Main", "{ ...f;  }", 0) + u32::try_from("{ ...f; ".len()).expect("small");
    let upd_items = ide.complete(file, upd_at, false);
    let upd_labels: Vec<&str> = upd_items.iter().map(|c| c.label.as_str()).collect();
    assert_eq!(
        upd_labels,
        vec!["limit", "offset", "slug", "tag"],
        "{upd_items:?}"
    );
    assert_eq!(upd_items[0].sort, 0);
    assert_eq!(upd_items[2].sort, 1);
}
