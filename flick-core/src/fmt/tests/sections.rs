//! Operator and expression sections keep their parentheses, their owners and
//! their holes; spacing inside follows the ordinary operator layout.

use super::fmt;

#[test]
fn sections_take_the_canonical_spacing() {
    for (written, canonical) in [
        ("let a = ( + )\n", "let a = (+)\n"),
        ("let a = (10+)\n", "let a = (10 +)\n"),
        ("let a = (+  10)\n", "let a = (+ 10)\n"),
        ("let a = (- _ )\n", "let a = (-_)\n"),
        ("let a = (_2-_1)\n", "let a = (_2 - _1)\n"),
        ("let a = ( _ , 0 )\n", "let a = (_, 0)\n"),
        ("let a = ([ _1 , _1 ])\n", "let a = ([_1, _1])\n"),
        ("let a = (_1 .. _2)\n", "let a = (_1.._2)\n"),
        (
            "let a = ({ ..._1 ; n = _1.n + 1 })\n",
            "let a = ({ ..._1; n = _1.n + 1 })\n",
        ),
    ] {
        assert_eq!(fmt(written), canonical, "{written}");
    }
}

#[test]
fn owners_and_paths_are_kept() {
    for kept in [
        "let a = (_.price * 0.9)\n",
        "let a = map (_ .price) xs\n",
        "let a = (_.?address.city)\n",
        "let a = (f (g _1) _1)\n",
        "let a = f (_1 + _1) _\n",
        "let a = (f _)\n",
        "let a = (_1 + (2 * 3))\n",
        "let a = (* (10 + 2))\n",
        "let a = ((10 + 2) *)\n",
    ] {
        assert_eq!(fmt(kept), kept);
    }
}

#[test]
fn a_multiline_section_keeps_its_parentheses_and_comments() {
    let written = "let a = ({\n  ..._1\n  n = _1.n + 1\n})\nlet b = (_1 /* one */ + _2)\nlet c = (_1\n  |> step_one\n  |> step_two)\n";
    insta::assert_snapshot!(fmt(written), @r"
    let a =
      ({
        ..._1
        n = _1.n + 1
      })
    let b = (_1 /* one */ + _2)
    let c =
      (_1
        |> step_one
        |> step_two)
    ");
}

#[test]
fn crlf_and_unicode_keep_their_ranges() {
    assert_eq!(
        fmt("let a = (\"ё🙂\" ++)\r\nlet b = (_2-_1)\r\n"),
        "let a = (\"ё🙂\" ++)\nlet b = (_2 - _1)\n"
    );
}
