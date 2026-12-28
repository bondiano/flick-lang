//! Calls that wait with different arguments, in the model: it refuses what
//! flick-core refuses in `tests/check/fail/types/type_calls.fl`.

use flick_model::check::Checker;
use flick_model::run;
use flick_model::syntax::{Path, Term};

const REFUSED: &str = include_str!("../../../tests/check/fail/types/type_calls.fl");

#[test]
fn calls_with_different_arguments_stay_apart_in_the_model() {
    // a value of any index in place of the parameter: the signatures check
    let source = REFUSED
        .lines()
        .map(|line| match line.strip_suffix(" t = t") {
            Some(name) if matches!(name, "let closures" | "let binders") => {
                format!("{name} _ = Many\n")
            }
            Some(name) => format!("{name} _ = Tag\n"),
            None => format!("{line}\n"),
        })
        .collect::<String>();
    let modules = run::compile_source(&source).expect("flick-core accepts the signatures");
    let decls = run::decls(&modules);
    let identity = Term::lam("t", Term::Var("t".into()));
    for name in [
        "arguments",
        "variables",
        "swapped",
        "functions",
        "closures",
        "binders",
        "outside",
        "costly",
    ] {
        let scheme = &decls.values[&Path::new("App.TypeCallsFail", name)];
        let error = Checker::new(&decls)
            .check_top(&identity, scheme)
            .expect_err(name);
        assert_eq!(error.rule, "≡-Call", "{name}: {error}");
    }
}
