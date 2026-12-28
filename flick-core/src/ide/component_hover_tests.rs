//! Hover on a markup block documents its pure view semantics.

use super::tests::fixture_of;

#[test]
fn hover_on_markup_describes_a_pure_view() {
    let source = "module App.Main exposing (counter)\n\nimport Ui exposing (Ui, plugin ui)\n\ncounter : Float -> Ui\nlet counter count = ui { text (show count) }\n";
    let f = fixture_of(&[("src/App/Main.fl", source)]);
    let ide = f.ide();
    let main = f.file("App.Main");
    let hover = ide
        .hover(main, f.at("App.Main", "ui {", 0) + 1)
        .expect("hover ui")
        .0;
    assert!(hover.contains("building it runs no handler"), "{hover}");
}
