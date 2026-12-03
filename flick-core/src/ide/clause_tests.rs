use super::Target;
use super::tests::fixture_of;

#[test]
fn clause_binders_have_row_local_hover_definitions_and_references() {
    let src = "module App.Main exposing (pick)\n\n\
        pick : Option String -> String -> String\n\
        let pick = fun\n  | Some value, fallback when value == fallback -> value\n  | _, value -> value\n";
    let f = fixture_of(&[("src/App/Main.fl", src)]);
    let ide = f.ide();
    let file = f.file("App.Main");
    let at = |i| f.at("App.Main", "value", i);
    for occurrences in [&[0, 1, 2][..], &[3, 4]] {
        let start = at(occurrences[0]);
        let expected = occurrences
            .iter()
            .map(|&i| (file, (at(i), at(i) + 5)))
            .collect::<Vec<_>>();
        for &i in occurrences {
            let (symbol, range) = ide.symbol_at(file, at(i) + 1).expect("row local");
            assert_eq!(range, (at(i), at(i) + 5));
            let (hover, _) = ide.hover(file, at(i) + 1).expect("typed hover");
            assert!(hover.contains("value : String"), "{hover}");
            let def = ide.definition(&symbol).expect("pattern binding");
            assert_eq!(def.target, Target::File(file));
            assert_eq!((def.start, def.end), (start, start + 5));
            assert_eq!(ide.references(&symbol), expected);
        }
    }
}

#[test]
fn defer_completion_stops_at_clause_bodies_inside_a_scope() {
    let src = "module App.Main exposing (run)\n\n\
        inside : Unit\nlet inside = ()\n\n\
        outside : Unit\nlet outside = ()\n\n\
        run : Unit ->{} Unit\nlet run () =\n  scope {\n    let read = fun\n      | true -> inside\n      | false -> ()\n    outside\n    read true\n  }";
    let f = fixture_of(&[("src/App/Main.fl", src)]);
    let ide = f.ide();
    let file = f.file("App.Main");
    let cleanup = |needle| {
        let at = f.at("App.Main", needle, 2);
        ide.complete(file, at + 1, false)
            .iter()
            .any(|c| c.label == "defer")
    };
    assert!(cleanup("outside"));
    assert!(!cleanup("inside"));
}

#[test]
fn clause_pattern_completion_uses_the_type_of_each_column() {
    let src = "module App.Main exposing (choose)\n\n\
        type Color = Red | Blue\n\ntype Size = Big | Small\n\n\
        choose : Color -> Size -> Bool\nlet choose = fun\n  | Red, Big -> true\n  | _, _ -> false\n";
    let f = fixture_of(&[("src/App/Main.fl", src)]);
    let ide = f.ide();
    let file = f.file("App.Main");
    for (column, same_type, other_type) in [("Red", "Blue", "Small"), ("Big", "Small", "Blue")] {
        let items = ide.complete(file, f.at("App.Main", column, 1), false);
        let sort = |name| {
            items
                .iter()
                .find(|c| c.label == name)
                .expect("constructor")
                .sort
        };
        assert!(sort(same_type) < sort(other_type), "{column}");
    }
}
