//! Output layout and source cursors of the JavaScript document renderer.

use super::{Labels, compile, compile_with};

#[test]
fn parentheses_stay_only_where_the_code_around_needs_them() {
    let js = compile(
        "module App.Parens exposing (..)\n\
         plain : Float -> Float -> Float\nlet plain = (+)\n\
         scaled : Float -> Float -> Float\nlet scaled a b = (a + b) * 2\n\
         apply : (Float -> Float) -> Float -> Float -> Float\nlet apply f a b = f (a + b)\n\
         choose : (Float -> Float) -> Float\nlet choose f = f 1\n\
         pick : Bool -> Float\nlet pick c = choose (if c then (+ 1) else identity)\n",
    );
    assert!(
        js.contains("export const plain = ($section) => ($section$1) => $section + $section$1;"),
        "{js}"
    );
    assert!(js.contains("(a + b) * 2"), "{js}");
    assert!(js.contains("f(a + b)"), "{js}");
    // an arrow before `:` keeps the parentheses of its body
    assert!(
        js.contains("choose(c ? ($section) => ($section + 1) : Std_Base.identity)"),
        "{js}"
    );
}

#[test]
fn a_wide_list_breaks_one_element_per_line_and_a_lone_callback_hugs() {
    let source = "module App.Layout exposing (..)\n\
         wide : Float -> Float -> List Float\n\
         let wide = ([_1 * 1234567, _2 * 2345678, _1 * 3456789, _2 * 4567891, _1])\n\
         run : ((Option Float -> Float) -> Float) -> Float\n\
         let run f = f (fun x -> match x with\n  | Some y -> y\n  | None -> 0)\n";
    let js = compile(source);
    assert!(
        js.contains("=> [\n  $section * 1234567,\n  $section$1 * 2345678,\n"),
        "{js}"
    );
    assert!(
        js.contains("return f((x) => {\n    if (x._tag === \"Some\") {"),
        "{js}"
    );
    assert!(js.lines().all(|line| line.len() <= 100), "{js}");
    let release = compile_with(source, true, Labels::default()).code;
    assert!(
        release.contains(
            "[$section * 1234567, $section$1 * 2345678, $section * 3456789, $section$1 * 4567891, $section]"
        ),
        "{release}"
    );
}

#[cfg(feature = "native-project")]
#[test]
fn a_mapping_on_a_line_the_printer_broke_points_at_its_source() {
    let text = "module App.Wide exposing (..)\n\
         scaled : Float -> Float -> Float -> Float -> List Float\n\
         let scaled first second third fourth = [first * 1234567, second * 2345678, third * 3456789, fourth * 4567891]\n";
    let output = compile_with(text, false, Labels::default());
    let lines: Vec<&str> = output.code.lines().collect();
    let line = lines
        .iter()
        .position(|l| l.trim_start().starts_with("third * 3456789"))
        .unwrap_or_else(|| panic!("the list breaks: {}", output.code));
    let column = lines[line].find("third").unwrap_or_default();
    let (.., span, _) = output
        .mappings
        .iter()
        .find(|(l, c, ..)| *l as usize == line && *c as usize == column)
        .unwrap_or_else(|| panic!("a mapping at {line}:{column}: {:?}", output.mappings));
    assert!(
        text[span.start as usize..].starts_with("third * 3456789"),
        "{span:?}"
    );
}

#[cfg(feature = "native-project")]
#[test]
fn source_cursors_after_astral_text_count_utf16_columns() {
    let source = "module App exposing (pair)\n\npair : Float -> (String, Float)\nlet pair n = (\"😀\", n + 1)\n";
    let output = compile_with(source, false, Labels::default());
    let (line, column, _, _) = output
        .mappings
        .iter()
        .find(|(_, _, span, _)| source[span.start as usize..].starts_with("n + 1"))
        .expect("the binary expression has a cursor");
    let generated = output
        .code
        .lines()
        .nth(*line as usize)
        .expect("mapped line");
    let before = generated.split_once("n + 1").expect("emitted addition").0;
    assert!(before.contains('😀'), "{generated}");
    assert_eq!(
        *column as usize,
        before.encode_utf16().count(),
        "{generated}"
    );
}

#[test]
fn a_nullary_constructor_returns_the_object_holding_its_dictionaries() {
    let source =
        "module App exposing (..)\n\ntype Witness a =\n  | Show a => Witness : Witness a\n";
    for release in [false, true] {
        let js = compile_with(source, release, Labels::default()).code;
        assert!(
            js.contains("export const Witness = ($d0) => $rt.gadt({ _tag: "),
            "{js}"
        );
        assert!(js.contains("$0: $d0"), "{js}");
    }
}
