use super::fmt;

#[test]
fn canonicalizes_record_field_punning_and_preserves_comments_and_other_values() {
    let source = "\
let a = { x = x; y = y }
let b = { ...r; x = x; y = z; w = M.w; p = (p) }
let c = {
  x = x // keep trailing comment
  /* before */
  y = y
  z = /* inner */ z
  q /* mid */ = q
}
let d = { catch = handler; orelse = fallback }
let e = { /* lead */ x = x }
";
    let formatted = fmt(source);
    assert!(formatted.contains("let a = { x; y }\n"), "{formatted}");
    assert!(
        formatted.contains("let b = { ...r; x; y = z; w = M.w; p = (p) }\n"),
        "{formatted}"
    );
    assert!(
        formatted.contains("  x // keep trailing comment\n"),
        "{formatted}"
    );
    assert!(formatted.contains("  /* before */\n  y\n"), "{formatted}");
    assert!(
        formatted.contains("  z =\n    /* inner */\n    z\n"),
        "{formatted}"
    );
    assert!(formatted.contains("  q /* mid */ = q\n"), "{formatted}");
    assert!(
        formatted.contains("let d = { catch = handler; orelse = fallback }\n"),
        "{formatted}"
    );
    assert!(
        formatted.contains("let e = { /* lead */ x }\n"),
        "{formatted}"
    );
    assert_eq!(fmt(&formatted), formatted);
}

#[test]
fn formats_nested_record_update_paths_without_punning_and_idempotently() {
    let source = "\
let a = { ...state; user.address.city = \"London\"; user.name = name }
let b = {
  ...state
  user.name = \"Ada\"
  user.address.city = city
}
let c = if item.done then item else { ...item; done = true }
let d = if ok then { a = 1; b = 2 } else { a = 0; b = 0 }
";
    let formatted = fmt(source);
    assert!(
        formatted
            .contains("let a = { ...state; user.address.city = \"London\"; user.name = name }\n"),
        "{formatted}"
    );
    assert!(
        formatted.contains("  user.name = \"Ada\"\n  user.address.city = city\n"),
        "{formatted}"
    );
    assert!(
        formatted.contains("let c = if item.done then item else { ...item; done = true }\n"),
        "{formatted}"
    );
    assert!(
        formatted.contains(
            "if ok then {\n    a = 1\n    b = 2\n  } else {\n    a = 0\n    b = 0\n  }\n"
        ),
        "{formatted}"
    );
    assert_eq!(fmt(&formatted), formatted);
}

#[test]
fn formats_optional_record_fields_canonically_and_idempotently() {
    let source = "\
type alias Filter = { slug ? : String; tag?: Int; atomic? : Bool }
type alias Multi = {
  slug ? : String
  limit : Int
}
";
    let formatted = fmt(source);
    assert!(
        formatted.contains("type alias Filter = { slug? : String; tag? : Int; atomic? : Bool }\n"),
        "{formatted}"
    );
    assert!(
        formatted.contains("  slug? : String\n  limit : Int\n"),
        "{formatted}"
    );
    assert_eq!(fmt(&formatted), formatted);
}
