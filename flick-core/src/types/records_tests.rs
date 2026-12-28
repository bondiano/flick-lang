//! Accessors on records of different fields and on polymorphic fields.

use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::source::SourceMap;

fn check(text: &str) -> Vec<Diagnostic> {
    let mut sources = SourceMap::default();
    let file = sources.add("Probe.fl", text.to_owned());
    crate::check(&sources, file)
}

#[test]
fn projection_generalizes_over_extra_fields_and_preserves_optional_values() {
    let text = r#"module Probe exposing (..)

type alias User = { id : Int; email? : String; active : Bool }

contact : User -> { id : Int; email : Option String }
let contact = .{ id; email }

both : Unit -> ({ id : Int }, { id : String })
let both () =
  let project = .{ id }
  (project { id = 1; extra = true }, project { id = "two"; name = "a" })

read : User -> Int
let read = .{ email; id } >> .id
"#;
    let diagnostics = check(text);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn spreads_add_fields_and_take_the_rightmost_type() {
    let text = r#"module Probe exposing (result)
result : { x : String; y : Bool; z : Int }
let result = { x = 0; ...{ x = "last"; y = true }; z = 3 }
"#;
    assert!(check(text).is_empty(), "{:?}", check(text));
}

#[test]
fn local_spread_helpers_generalize_through_aliases_and_multiple_inputs() {
    let text = r#"module Probe exposing (result)
result : Unit -> ({ x : String; y : Bool }, { z : Int })
let result () =
  let merge a b = { ...a; ...b }
  let alias = merge
  let merge3 a b c = alias (merge a b) c
  (merge3 { x = 1 } { y = true } { x = "last" }, alias {} { z = 2 })
"#;
    assert!(check(text).is_empty(), "{:?}", check(text));
}

#[test]
fn spreads_reject_non_records_and_duplicate_explicit_fields() {
    let scalar =
        "module Probe exposing (result)\nresult : { x : Int }\nlet result = { ...1; x = 2 }\n";
    assert!(check(scalar).iter().any(|d| d.severity == Severity::Error));
    let duplicate = "module Probe exposing (result)\nresult : { x : Int }\nlet result = { x = 1; ...{}; x = 2 }\n";
    assert!(check(duplicate).iter().any(|d| d.code == codes::T014));
}

#[test]
fn a_signed_generic_spread_uses_its_overlay_constraint() {
    let text = r"module Probe exposing (merge)
merge : Record.Overlay a b out => a -> b -> out
let merge a b = { ...a; ...b }
";
    let diagnostics = check(text);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn a_spread_keeps_polymorphic_fields() {
    let text = r#"module Probe exposing (use)
type alias Poly = { id : forall a. a -> a }
use : Poly -> (Int, String)
let use poly =
  let copied = { ...poly; flag = true }
  (copied.id 1, copied.id "s")
"#;
    let diagnostics = check(text);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn a_local_spread_can_capture_one_record_and_vary_the_other() {
    let text = r#"module Probe exposing (combine)
combine : { x : Int } -> ({ x : String }, { x : Int; y : Bool })
let combine base =
  let merge other = { ...base; ...other }
  (merge { x = "s" }, merge { y = true })
"#;
    let diagnostics = check(text);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn a_later_open_record_may_replace_a_known_left_field() {
    let text = r#"module Probe exposing (combine, result)
combine : Record.Overlay { x : Int | r } b out => { x : Int | r } -> b -> out
let combine base other = { ...base; ...other }
result : { x : String; y : Bool }
let result = combine { x = 1; y = true } { x = "s" }
"#;
    let diagnostics = check(text);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn a_generic_spread_still_requires_a_structural_record_at_its_call() {
    let text = r"module Probe exposing (result)
result : Int
let result =
  let copy value = { ...value }
  copy 1
";
    assert!(check(text).iter().any(|d| d.severity == Severity::Error));
}

#[test]
fn a_spread_releases_an_overwritten_scoped_field_but_keeps_retained_captures() {
    let definitions = r"module Probe exposing (result)
type Handle (s : Region) = Handle
read_handle : Handle s ->{IO} Int
let read_handle _ = 1
";
    let replaced = format!(
        "{definitions}\nresult : Handle s -> {{ run : Unit ->{{IO}} Int }}\nlet result handle =\n  let base = {{ run = fun () -> read_handle handle }}\n  let cleaned = {{ ...base; run = fun () -> 0 }}\n  cleaned\n"
    );
    let diagnostics = check(&replaced);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let retained = replaced.replace("{ ...base; run = fun () -> 0 }", "{ ...base }");
    let diagnostics = check(&retained);
    assert!(
        diagnostics
            .iter()
            .any(|d| matches!(d.code, codes::G001 | codes::G002)),
        "{diagnostics:?}"
    );
}

#[test]
fn a_known_empty_spread_preserves_contextual_polymorphic_fields() {
    for text in [
        r"module Probe exposing (make)
type alias Poly = { id : forall a. a -> a }
make : {} -> Poly
let make empty = { id = fun x -> x; ...empty }
",
        r"module Probe exposing (make)
type alias Poly = { id : forall a. a -> a }
make : Unit -> Poly
let make () =
  let empty = {}
  { id = fun x -> x; ...empty }
",
    ] {
        // the `fun` is what the field's `forall` checks; T097 would write it `identity`
        let diagnostics: Vec<_> = (check(text).into_iter())
            .filter(|d| d.code != codes::T097)
            .collect();
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }
}

#[test]
fn spread_replacement_preserves_the_remaining_open_row() {
    let text = r#"module Probe exposing (replace, values)
replace : { old : Int | r } -> { old : String | r }
let replace value = { ...value; old = "changed" }
values : Unit -> (Int, Bool, String)
let values () =
  let add value = { ...value; added = "new" }
  let first = add { kept = 42 }
  let second = add { other = true; added = 1 }
  let replaced = replace { old = 1; untouched = "kept" }
  (first.kept, second.other, replaced.untouched)
"#;
    let diagnostics = check(text);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn a_conditional_spread_refines_its_input_record() {
    let text = r"module Probe exposing (finish)
import List
type alias Book = { title : String; pages : Int; read : Bool }
finish : String -> List Book -> List Book
let finish title books =
  List.map (fun book -> if book.title == title then ({ ...book; read = true }) else book) books
";
    for branch in [
        "if book.title == title then ({ ...book; read = true }) else book",
        "if book.title == title then book else ({ ...book; read = true })",
    ] {
        let source = text.replace(
            "if book.title == title then ({ ...book; read = true }) else book",
            branch,
        );
        let diagnostics = check(&source);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }
    let changed_type = text.replace("read = true", "read = 1");
    assert!(
        check(&changed_type)
            .iter()
            .any(|d| d.severity == Severity::Error)
    );
}

#[test]
fn spread_extension_cannot_promise_to_preserve_an_overlapping_open_tail() {
    let text = r#"module Probe exposing (extend)
extend : { old : Int | r } -> { old : Int; added : String | r }
let extend value = { ...value; added = "new" }
"#;
    let diagnostics = check(text);
    assert!(
        diagnostics.iter().any(|d| d.severity == Severity::Error),
        "{diagnostics:?}"
    );
}

/// A local accessor is generic over the other fields of a record as well,
/// as an explicit `fun` is (`tests/check/pass/types/accessors.fl` runs it
/// through the model), and a record without the field is still rejected.
#[test]
fn a_local_accessor_takes_records_of_different_fields() {
    for get in [".value", "fun r -> r.value"] {
        let text = format!(
            "module Probe exposing (values)\n\nvalues : Unit ->{{}} (Int, Bool)\nlet values () =\n  let get = {get}\n  (get {{ value = 1 }}, get {{ value = true; other = 2 }})\n"
        );
        // the `fun` beside the accessor is the subject: T097 would shorten it
        let diagnostics: Vec<_> = (check(&text).into_iter())
            .filter(|d| d.code != codes::T097)
            .collect();
        assert!(diagnostics.is_empty(), "{get}: {diagnostics:?}");
        // a record without the field is still rejected
        let missing = text.replace("value = true; other = 2", "other = 2");
        let diagnostics = check(&missing);
        assert!(
            (diagnostics.iter()).any(|d| d.code == codes::T003 && d.severity == Severity::Error),
            "{get}: {diagnostics:?}"
        );
    }
}

const POLY: &str = "module Probe exposing (..)\n\ntype alias Poly = { id : forall a. a -> a }\n\n";

/// A function applied where it is written takes the type of its argument,
/// so a polymorphic field it reads is used at an instance, as `p.id` is.
/// (No list holds such a record: a type variable cannot stand for it.)
#[test]
fn a_polymorphic_field_is_read_by_a_function_applied_to_its_record() {
    for (signature, body) in [
        ("Poly -> (Int, String)", "(.id p 1, .id p \"a\")"),
        ("Poly -> (Int, String)", "((p |> .id) 1, (p |> .id) \"a\")"),
        (
            "Poly -> (Int, String)",
            "((fun r -> r.id) p 1, (fun r -> r.id) p \"a\")",
        ),
        ("Poly -> Int", "(p |> fun r -> r.id) 1"),
    ] {
        let text = format!("{POLY}read : {signature}\nlet read p = {body}\n");
        // the forms that read `p` are the subject: T097 would shorten them
        let diagnostics: Vec<_> = (check(&text).into_iter())
            .filter(|d| d.code != codes::T097)
            .collect();
        assert!(diagnostics.is_empty(), "{body}: {diagnostics:?}");
    }
}

/// A function whose type is fixed before its argument, as a named one,
/// still takes a monomorphic record.
#[test]
fn a_polymorphic_field_needs_its_record_before_a_named_function() {
    for (signature, body) in [
        ("Poly -> Int", "\n  let get = .id\n  get p 1"),
        ("Poly -> Int", "\n  let get = fun r -> r.id\n  get p 1"),
    ] {
        let text = format!("{POLY}read : {signature}\nlet read p = {body}\n");
        let diagnostics = check(&text);
        assert!(
            (diagnostics.iter()).any(|d| d.code == codes::T003
                && d.message.contains("cannot stand for the polymorphic type")),
            "{body}: {diagnostics:?}"
        );
    }
}

#[test]
fn field_mode_diagnostics_report_label_required_and_actual_modes() {
    let header = "module Probe exposing (..)\n\
        type alias Slots = { name : String; mut count : Int; atomic seq : Int }\n\
        type alias Nested = { inner : Slots }\n\
        read_f : Record.HasField l r a => Record.Label l -> r -> a\n\
        let read_f l r = Record.get l r\n\
        need_m : Record.HasMutableField l r a => Record.Label l -> r -> Unit\n\
        let need_m _ _ = ()\n\
        need_a : Record.HasAtomicField l r a => Record.Label l -> r -> Unit\n\
        let need_a _ _ = ()\n";

    let cases = [
        (
            "bad : Slots -> Int\nlet bad s = read_f (Record.label : Record.Label \"count\") s\n",
            "count",
            "immutable",
            "mutable",
        ),
        (
            "bad : Slots -> Int\nlet bad s = read_f (Record.label : Record.Label \"seq\") s\n",
            "seq",
            "immutable",
            "atomic",
        ),
        (
            "bad : Slots -> Unit\nlet bad s = need_m (Record.label : Record.Label \"name\") s\n",
            "name",
            "mutable",
            "immutable",
        ),
        (
            "bad : Slots -> Unit\nlet bad s = need_m (Record.label : Record.Label \"seq\") s\n",
            "seq",
            "mutable",
            "atomic",
        ),
        (
            "bad : Slots -> Unit\nlet bad s = need_a (Record.label : Record.Label \"name\") s\n",
            "name",
            "atomic",
            "immutable",
        ),
        (
            "bad : Slots -> Unit\nlet bad s = need_a (Record.label : Record.Label \"count\") s\n",
            "count",
            "atomic",
            "mutable",
        ),
        (
            "bad : Nested -> Int\nlet bad n = (.inner.count) n\n",
            "count",
            "immutable",
            "mutable",
        ),
        (
            "bad : Slots -> Int\nlet bad s = (.seq) s\n",
            "seq",
            "immutable",
            "atomic",
        ),
    ];

    for (snippet, label, required, actual) in cases {
        let diags = check(&format!("{header}{snippet}"));
        assert!(
            diags.iter().any(|d| d.severity == Severity::Error
                && d.message.contains(label)
                && d.message.contains(required)
                && d.message.contains(actual)
                && !d.message.contains("$storage")),
            "expected label={label}, required={required}, actual={actual} in {diags:?}"
        );
    }
}

#[test]
fn record_field_punning_checks_literals_spreads_ownership_and_storage() {
    let ok = r#"module Probe exposing (make, bump, shallow)

type alias User = { name : String; age : Int }
type alias Counter = { mut count : Int; label : String }

make : String -> Int -> User
let make name age = { name; age }

bump : User -> Int -> User
let bump user age = { ...user; age }

shallow : Int -> Int
let shallow count = mut s {
  let c : Local s Counter = { count; label = "a" }
  let next = { ...c; count }
  next.count
}
"#;
    let diags = check(ok);
    assert!(diags.is_empty(), "{diags:?}");

    // Duplicate punned field triggers FLICK-T014.
    let dup = r"module Probe exposing (f)
f : Int -> { a : Int }
let f a = { a; a }
";
    let dup_diags = check(dup);
    assert!(
        dup_diags.iter().any(|d| d.code == codes::T014),
        "{dup_diags:?}"
    );

    // Unknown punned variable triggers FLICK-T001.
    let missing = r"module Probe exposing (f)
f : Unit -> { nope : Int }
let f () = { nope }
";
    let missing_diags = check(missing);
    assert!(
        missing_diags.iter().any(|d| d.code == codes::T001),
        "{missing_diags:?}"
    );

    // Ownership move: punning a linear (`!Dup`) value moves it, reporting FLICK-T106 on reuse.
    let linear_move = r"module Probe exposing (bad)
linear type Ticket = Ticket Int
bad : Ticket -> ({ ticket : Ticket }, Ticket)
let bad ticket =
  let wrapped = { ticket }
  (wrapped, ticket)
";
    let move_diags = check(linear_move);
    assert!(
        move_diags.iter().any(|d| d.code == codes::T106),
        "expected FLICK-T106 on use after punned move, got {move_diags:?}"
    );
}

#[test]
fn nested_record_update_paths_typecheck_and_diagnose_invalid_forms() {
    let ok = r#"module Probe exposing (update_city, update_siblings, poly_update)

type alias Address = { city : String; zip : String }
type alias User = { name : String; age : Int; address : Address }
type alias State = { user : User; active : Bool }

update_city : State -> State
let update_city state = { ...state; user.address.city = "London" }

update_siblings : State -> State
let update_siblings state =
  { ...state; user.name = "Ada"; active = true; user.age = 30; user.address.city = "Paris" }

poly_update : Record.Overlay a { name : String } c => { user : a | b } -> { user : c | b }
let poly_update s = { ...s; user.name = "Ada" }
"#;
    let diags = check(ok);
    assert!(diags.is_empty(), "{diags:?}");

    // Dotted path without a base spread is rejected with FLICK-T003 at the path.
    let no_spread = r"module Probe exposing (bad)
let bad = { user.name = 1 }
";
    let no_spread_diags = check(no_spread);
    assert!(
        no_spread_diags
            .iter()
            .any(|d| d.code == codes::T003 && d.message.contains("requires a preceding")),
        "{no_spread_diags:?}"
    );

    // Dotted path before any spread is also rejected with FLICK-T003.
    let before_spread = r#"module Probe exposing (bad)
type alias S = { user : { name : String } }
bad : S -> S
let bad s = { user.name = "A"; ...s }
"#;
    let before_diags = check(before_spread);
    assert!(
        before_diags
            .iter()
            .any(|d| d.code == codes::T003 && d.message.contains("requires a preceding")),
        "{before_diags:?}"
    );

    // Non-record intermediate field reports FLICK-T003 at the offending segment.
    let non_rec = r"module Probe exposing (bad)
type alias S = { count : Int }
bad : S -> S
let bad s = { ...s; count.sub = 1 }
";
    let non_rec_diags = check(non_rec);
    assert!(
        non_rec_diags
            .iter()
            .any(|d| d.code == codes::T003 && d.message.contains("non-record")),
        "{non_rec_diags:?}"
    );

    // Duplicate exact path reports FLICK-T014.
    let dup = r#"module Probe exposing (bad)
type alias S = { user : { name : String } }
bad : S -> S
let bad s = { ...s; user.name = "A"; user.name = "B" }
"#;
    let dup_diags = check(dup);
    assert!(
        dup_diags.iter().any(|d| d.code == codes::T014),
        "{dup_diags:?}"
    );

    // Conflicting parent-and-child writes report FLICK-T014 in both orders.
    for order in [
        r#"let bad s = { ...s; user = { name = "A" }; user.name = "B" }"#,
        r#"let bad s = { ...s; user.name = "A"; user = { name = "B" } }"#,
    ] {
        let src = format!(
            "module Probe exposing (bad)\ntype alias S = {{ user : {{ name : String }} }}\nbad : S -> S\n{order}\n"
        );
        let conflict_diags = check(&src);
        assert!(
            conflict_diags
                .iter()
                .any(|d| d.code == codes::T014 && d.message.contains("overlaps")),
            "{order}: {conflict_diags:?}"
        );
    }

    // Mutable storage handles reject dotted update paths clearly in v1.
    let storage = r"module Probe exposing (bad)
type alias Inner = { count : Int }
type alias Box = { mut inner : Inner }
bad : Unit -> Int
let bad () = mut s {
  let b : Local s Box = { inner = { count = 0 } }
  let next = { ...b; inner.count = 1 }
  next.inner.count
}
";
    let storage_diags = check(storage);
    assert!(
        storage_diags
            .iter()
            .any(|d| d.code == codes::T003 && d.message.contains("mutable storage")),
        "{storage_diags:?}"
    );
}
