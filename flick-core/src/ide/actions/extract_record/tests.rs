use super::super::tests::{action, applied, main};
use super::super::to_u32;
use crate::diagnostics::Severity;

fn extract(src: &str, selection: &str) -> Option<String> {
    let (f, text) = main(src);
    let at = f.at("App.Main", selection, 0);
    let a = action(&f, at, at + to_u32(selection.len()), "extract record")?;
    assert_eq!(a.kind, "refactor.extract");
    assert_eq!(a.edits.len(), 2);
    let edited = applied(&text, &a);
    let checked = main(&edited).0;
    for diagnostic in &checked.ide().analysis.diagnostics {
        assert_ne!(
            diagnostic.severity,
            Severity::Error,
            "{edited}\n{diagnostic:?}"
        );
    }
    Some(edited)
}

#[test]
fn moves_only_whole_fields_and_keeps_the_outer_separator() {
    let src = "module App.Main exposing (Post)\n\ntype alias Post = { title : String; author_name : String; author_url? : String; views : Int }\n";
    let edited = extract(src, " author_name : String; author_url? : String; ").expect("author");
    assert_eq!(
        edited,
        "module App.Main exposing (Post)\n\ntype alias Post = { title : String; author : Author; views : Int }\n\ntype alias Author = { name : String; url? : String }\n"
    );
    for selection in [
        "author_name : String",
        "name : String; author_url? : String",
        "author_name : String; author_url? : Str",
    ] {
        assert!(extract(src, selection).is_none(), "{selection}");
    }
    let (f, _) = main(src);
    let at = f.at("App.Main", "author_name", 0);
    assert!(action(&f, at, at, "extract record").is_none());
}

#[test]
fn carries_only_used_parameters_with_their_kinds_and_preserves_line_endings() {
    let src = "module App.Main exposing (..)\r\n\r\ntype alias Box (f : Type -> Type) a b = {\r\n  owner : b\r\n  itemValue : f a\r\n  itemFallback : a\r\n}";
    let edited = extract(src, "  itemValue : f a\r\n  itemFallback : a\r\n").expect("item");
    assert_eq!(
        edited,
        "module App.Main exposing (..)\r\n\r\ntype alias Box (f : Type -> Type) a b = {\r\n  owner : b\r\n  item : Item f a\r\n}\r\n\r\ntype alias Item (f : Type -> Type) a = {\r\n  value : f a\r\n  fallback : a\r\n}"
    );
}

#[test]
fn avoids_collisions_in_both_namespaces_and_keeps_unrelated_labels() {
    let src = "module App.Main exposing (..)\n\ntype alias Details = Int\n\ntype Entry = Entry { details : Details; city : String; zip : Int }\n";
    let edited = extract(src, "city : String; zip : Int").expect("entry");
    assert_eq!(
        edited,
        "module App.Main exposing (..)\n\ntype alias Details = Int\n\ntype Entry = Entry { details : Details; details2 : Details2 }\n\ntype alias Details2 = { city : String; zip : Int }\n"
    );
}

#[test]
fn keeps_nested_types_and_field_modes() {
    let src = "module App.Main exposing (..)\n\ntype alias Row = { mut data_point : { x : Int; y : Int }; data_tag : String }\n";
    let edited = extract(
        src,
        "mut data_point : { x : Int; y : Int }; data_tag : String",
    )
    .expect("data");
    assert!(edited.ends_with("type alias Row = { data : Data }\n\ntype alias Data = { mut point : { x : Int; y : Int }; tag : String }\n"), "{edited}");
}

#[test]
fn does_not_drop_comments_or_break_local_uses() {
    let src = "module App.Main exposing (..)\n\ntype alias Pair = { x : Int; /* coordinate */ y : Int }\n";
    assert!(extract(src, "x : Int; /* coordinate */ y : Int").is_none());
    let src = "module App.Main exposing (..)\n\ntype alias Pair = { x : Int; y : Int }\n\norigin : Pair\nlet origin = { x = 0; y = 0 }\n";
    assert!(extract(src, "x : Int; y : Int").is_none());
    assert!(extract(src, "x = 0; y = 0").is_none());
}

#[test]
fn avoids_collapsing_distinct_labels_and_handles_non_ascii_prefixes_safely() {
    let (outer, labels) = super::split_names(&["author_ID", "author_id"]);
    assert_eq!(outer, "details");
    assert_eq!(labels, ["author_ID", "author_id"]);
    assert_eq!(super::type_name("writer_équipe"), "WriterÉquipe");
}
