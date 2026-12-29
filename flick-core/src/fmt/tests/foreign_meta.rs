use super::fmt;

#[test]
fn formats_binding_specializations_as_foreign_metadata() {
    let src = r#"foreign effect apply from "./m" "slow"
    arity  2
    @specialize   pure   "fast"

foreign pure from "./m" {
  f : (a ->{r; e} b) -> a ->{r; e} b "run"
      @specialize sync  "eager"
}
"#;
    insta::assert_snapshot!(fmt(src), @r#"
    foreign effect apply from "./m" "slow"
      arity 2
      @specialize pure "fast"

    foreign pure from "./m" {
      f : (a ->{r; e} b) -> a ->{r; e} b "run"
        @specialize sync "eager"
    }
    "#);
}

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
