use crate::source::SourceMap;

/// The type a function without a signature is suggested to have.
fn suggestion(definition: &str) -> String {
    let text = format!(
        "module Probe exposing (..)\n\
         type error NotFound = NotFound Float\n\
         service Users =\n  get : Float ->{{; NotFound}} String\n\
         {definition}\n"
    );
    let mut sources = SourceMap::default();
    let file = sources.add("Probe.fl", text);
    let diagnostics = crate::check(&sources, file);
    let fixes: Vec<&str> = diagnostics
        .iter()
        .flat_map(|d| &d.fixes)
        .map(|f| f.message.as_str())
        .collect();
    match fixes[..] {
        [fix] => fix.to_owned(),
        _ => panic!("expected one suggestion, got {diagnostics:?}"),
    }
}

#[test]
fn lambdas_infer_the_arrow_of_each_stage() {
    assert_eq!(
        suggestion("let f = fun x -> String.trim x ++ \"!\""),
        "add `f : String -> String`"
    );
    assert_eq!(
        suggestion("let f = fun x -> task { Users.get x }"),
        "add `f : Float -> Eff {Users} {NotFound} String`"
    );
    assert_eq!(
        suggestion("let f = fun x -> Users.get (x + 1.0)"),
        "add `f : Float ->{Users; NotFound} String`"
    );
    assert_eq!(
        suggestion("let f = fun x -> fun y -> Users.get (x + y)"),
        "add `f : Float -> Float ->{Users; NotFound} String`"
    );
}
