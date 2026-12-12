use super::*;
use crate::repl::Session;

#[test]
fn repl_simple_expr_loads_only_minimal_builtin_subset() {
    let mut session = Session::new();
    let accepted = session.enter("1 + 1").expect("1 + 1 checks");
    let names = reachable_builtin_names_for_compilation(&accepted.compilation);
    assert!(
        names.len() < 40,
        "expected minimal builtin closure for `1 + 1`, got {} modules: {names:?}",
        names.len()
    );
    for core_mod in ["Prelude", "Instances", "Int", "Option", "Result", "String"] {
        assert!(
            names.iter().any(|n| n == core_mod),
            "expected core module `{core_mod}` in {names:?}"
        );
    }
    for heavy_mod in [
        "Sql",
        "Json",
        "Ui",
        "Arbitrary",
        "Schema",
        "Http.Server",
        "Cron",
        "Crypto",
        "Channel",
        "Stream",
        "Schedule",
    ] {
        assert!(
            !names.iter().any(|n| n == heavy_mod),
            "unrelated module `{heavy_mod}` should not be loaded for `1 + 1`: {names:?}"
        );
    }
    let entries = accepted.phrase.value_globals();
    let lowered = lower_compilation(&accepted.compilation, &entries, false)
        .expect("minimal builtin closure lowers `1 + 1`");
    assert!(!lowered.program.functions.is_empty());
}

#[test]
fn repl_demand_driven_lowering_handles_stdlib_modules() {
    let mut session = Session::new();
    session.enter("import List").expect("List imports");
    let accepted = session
        .enter("List.map (+ 1) [1, 2, 3]")
        .expect("List.map checks");
    let entries = accepted.phrase.value_globals();
    let lowered = lower_compilation(&accepted.compilation, &entries, false)
        .expect("List.map lowers with demand-driven builtins");
    assert!(!lowered.program.functions.is_empty());
}

#[test]
fn repl_string_to_lower_lowers_with_demand_driven_builtins() {
    let mut session = Session::new();
    session.enter("import String").expect("String imports");
    let accepted = session
        .enter("String.to_lower \"ABC\"")
        .expect("String.to_lower checks");
    let entries = accepted.phrase.value_globals();
    let lowered = lower_compilation(&accepted.compilation, &entries, false)
        .expect("String.to_lower lowers with demand-driven builtins");
    assert!(!lowered.program.functions.is_empty());
}

#[test]
fn repl_combiner_bigint_max_lowers_with_demand_driven_builtins() {
    let mut session = Session::new();
    session.enter("import Combiner").expect("Combiner imports");
    let accepted = session
        .enter("Combiner.combine Combiner.bigint_max 1n 2n")
        .expect("Combiner.combine Combiner.bigint_max checks");
    let entries = accepted.phrase.value_globals();
    let lowered = lower_compilation(&accepted.compilation, &entries, false)
        .expect("Combiner.combine Combiner.bigint_max lowers with demand-driven builtins");
    assert!(!lowered.program.functions.is_empty());
}

#[test]
fn repl_schema_redacted_and_datetime_lower_with_demand_driven_builtins() {
    for (module, expr) in [
        ("Schema", "Schema.redacted Schema.string"),
        ("DateTime", "DateTime.from_epoch_seconds 0.0"),
        ("BigDecimal", "BigDecimal.from_integer 42n"),
    ] {
        let mut session = Session::new();
        (session.enter(&format!("import {module}")))
            .unwrap_or_else(|e| panic!("{module} failed to import: {e:?}"));
        let accepted = session
            .enter(expr)
            .unwrap_or_else(|e| panic!("{expr} failed to check: {e:?}"));
        let entries = accepted.phrase.value_globals();
        let lowered = lower_compilation(&accepted.compilation, &entries, false)
            .unwrap_or_else(|e| panic!("{expr} failed to lower: {e}"));
        assert!(!lowered.program.functions.is_empty(), "{expr}");
    }
}

/// A host prepares the built-ins before its first phrase; a plain phrase
/// must find every module it reaches among them.
#[test]
fn a_plain_phrase_reaches_only_prepared_builtins() {
    prepare_builtins();
    let prepared: Vec<String> = reachable_builtins(&[], &[], &[], &[])
        .into_iter()
        .map(|b| b.module.name.clone())
        .collect();
    let mut session = Session::new();
    let accepted = session.enter("1 + 2").expect("1 + 2 checks");
    let reached = reachable_builtin_names_for_compilation(&accepted.compilation);
    let missing: Vec<&String> = reached.iter().filter(|n| !prepared.contains(n)).collect();
    assert!(missing.is_empty(), "not prepared: {missing:?}");
}
