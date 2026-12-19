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
