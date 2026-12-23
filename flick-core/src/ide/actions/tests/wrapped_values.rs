use super::{action, applied, main};

#[test]
fn wrapped_value_fixes_recheck_propagation_in_the_enclosing_stage() {
    for (input, output, expr, propagate, arms) in [
        (
            "Option Int",
            "Int",
            "twice n",
            false,
            "Some value -> value | None -> todo",
        ),
        (
            "Option Int",
            "Option Int",
            "Some (twice n)",
            true,
            "Some value -> value | None -> todo",
        ),
        (
            "Result String Int",
            "Result String Int",
            "Ok (twice n)",
            true,
            "Ok value -> value | Err _ -> todo",
        ),
        (
            "Result Bad Int",
            "Result Bad Int",
            "result { twice n }",
            true,
            "Ok value -> value | Err _ -> todo",
        ),
        (
            "Result Bad Int",
            "Int",
            "twice n",
            false,
            "Ok value -> value | Err _ -> todo",
        ),
    ] {
        let source = format!(
            "module App.Main exposing (..)\n\ntype error Bad = Bad\n\ntwice : Int -> Int\nlet twice x = x + x\n\nf : {input} -> {output}\nlet f n = {expr}\n"
        );
        let (f, _) = main(&source);
        let at = f.at("App.Main", "twice n", 0) + 6;
        let matched = action(&f, at, at, "handle with `match`")
            .unwrap_or_else(|| panic!("{source}\n{:?}", f.ide().analysis.diagnostics));
        assert_eq!(matched.kind, "quickfix");
        assert_eq!(
            applied(&source, &matched),
            source.replace("twice n", &format!("twice (match n with | {arms})"))
        );
        let question = action(&f, at, at, "propagate with `?`");
        assert_eq!(question.is_some(), propagate, "{source}");
        if let Some(q) = question {
            assert_eq!(applied(&source, &q), source.replace("twice n", "twice n?"));
        }
    }
}
