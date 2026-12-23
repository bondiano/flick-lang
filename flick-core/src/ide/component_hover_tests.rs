//! Hover on a `component` shows the type of the function it declares.

use super::tests::fixture_of;

#[test]
fn hover_on_component_shows_its_instance() {
    let source = "module App.Main exposing (counter)\n\nimport Atom\nimport Ui exposing (plugin ui, plugin component)\n\n\
                  component counter (start : Float) =\n  let count = Atom.local start\n  \
                  ui { text (show (Atom.value count)) }\n";
    let f = fixture_of(&[("src/App/Main.fl", source)]);
    let ide = f.ide();
    let main = f.file("App.Main");
    let hover = ide
        .hover(main, f.at("App.Main", "component counter", 0) + 1)
        .expect("hover component")
        .0;
    assert!(
        hover.contains("component : Float ->{Setup s} (Float ->{Read} Ui^{s})^{s}"),
        "{hover}"
    );
}
