use super::fmt;

/// `mut` in foreign metadata is a word, kept as written (`pointer mut 0`).
#[test]
fn keeps_mut_as_a_metadata_word() {
    let src = "grow : Rect -> Float -> Rect\nforeign pure grow from \"./geom\" \"grow\"\n    pointer   mut  0\n";
    insta::assert_snapshot!(fmt(src), @r#"
    grow : Rect -> Float -> Rect
    foreign pure grow from "./geom" "grow"
      pointer mut 0
    "#);
}
