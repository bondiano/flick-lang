//! The definitions, contracts and verdicts one analysis keeps for a reader
//! that compares them with another's.

use std::path::PathBuf;

use super::{HEAD, Memory, host, library, roots};
use crate::diagnostics::Severity;
use crate::ir::{CheckedContract, Expr, ItemKind};
use crate::logic::Program;
use crate::logic::contract::ContractFailure;
use crate::project::{Definitions, definitions, prove};
use crate::source::SourceMap;

/// A function that is `body`, with `clauses` for its contract.
fn contracted(name: &str, clauses: &[&str], body: &str) -> String {
    let clauses = clauses.join("\n  ");
    format!("{name} : Int -> Int\nlet {name} n\nwhere\n  {clauses}\n=\n  {body}\n\n")
}

fn main_with(exposed: &str, rest: &str) -> String {
    format!("module App.Main exposing ({exposed})\n\n{rest}")
}

fn defined(host: &Memory) -> Definitions {
    defined_of(host, &roots())
}

fn defined_of(host: &Memory, roots: &[PathBuf]) -> Definitions {
    let mut sources = SourceMap::default();
    let project = library(&mut sources);
    let (diagnostics, found) = definitions(host, &mut sources, Some(&project), roots, None);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    found.expect("a project without errors")
}

fn body<'a>(found: &'a Definitions, module: &str, name: &str) -> &'a Expr {
    match found.item(module, name).map(|item| &item.kind) {
        Some(ItemKind::Value { body, .. }) => body,
        other => panic!("{module}.{name}: {other:?}"),
    }
}

fn contract<'a>(found: &'a Definitions, module: &str, name: &str) -> &'a CheckedContract {
    (found.contract(module, name)).unwrap_or_else(|| panic!("no contract of {module}.{name}"))
}

const NOT_NEGATIVE: &str = "ensure (fun r -> 0 <= r)";

#[test]
fn a_verdict_is_known_of_each_contract_and_a_rejected_one_helps_no_caller() {
    let main = main_with(
        "plain, kept, careful, broken, caller",
        &[
            "plain : Int -> Int\nlet plain n = n\n\n".to_owned(),
            contracted("kept", &["require (0 <= n)", NOT_NEGATIVE], "n"),
            contracted("careful", &["require (0 <= n)", NOT_NEGATIVE], "kept n"),
            contracted("broken", &[NOT_NEGATIVE], "n"),
            contracted("caller", &[NOT_NEGATIVE], "broken n"),
        ]
        .concat(),
    );
    let host = host(&main);
    let found = defined(&host);

    body(&found, "App.Main", "plain");
    assert!(!found.has_contract("App.Main", "plain"));
    assert!(found.contract("App.Main", "plain").is_none());

    let verdict = |name| &contract(&found, "App.Main", name).verdict;
    assert_eq!(*verdict("kept"), Ok(None));
    assert_eq!(*verdict("careful"), Ok(None));
    let Err(ContractFailure::Postcondition { span, .. }) = verdict("broken") else {
        panic!("{:?}", verdict("broken"));
    };
    let clause = main.rfind("broken : ").expect("declared");
    assert!(
        span.start as usize > clause,
        "{span:?} is of another contract"
    );
    assert!(
        verdict("caller").is_err(),
        "it assumed what `broken` promises"
    );

    // the command says of the same project what the verdicts say
    let mut sources = SourceMap::default();
    let project = library(&mut sources);
    let said = prove(&host, &mut sources, Some(&project), &roots());
    let kept: Vec<_> = ["broken", "caller"]
        .into_iter()
        .filter_map(|name| contract(&found, "App.Main", name).diagnostic())
        .collect();
    assert_eq!(said, kept);
}

#[test]
fn a_rejected_contract_helps_no_caller_in_another_module() {
    let main = [
        "import App.Rules as Rules\n\n".to_owned(),
        contracted(
            "careful",
            &["require (0 <= n)", NOT_NEGATIVE],
            "Rules.kept n",
        ),
        contracted("caller", &[NOT_NEGATIVE], "Rules.broken n"),
    ];
    let host = host(&main_with("careful, caller", &main.concat()));
    let rules = [
        "module App.Rules exposing (kept, broken)\n\n".to_owned(),
        contracted("kept", &["require (0 <= n)", NOT_NEGATIVE], "n"),
        contracted("broken", &[NOT_NEGATIVE], "n"),
    ];
    host.write("/p/src/App/Rules.fl", &rules.concat());
    let found = defined_of(
        &host,
        &[&roots()[..], &["/p/src/App/Rules.fl".into()]].concat(),
    );

    let verdict = |module, name| &contract(&found, module, name).verdict;
    assert!(verdict("App.Rules", "broken").is_err());
    assert!(verdict("App.Main", "caller").is_err());
    assert_eq!(*verdict("App.Rules", "kept"), Ok(None));
    assert_eq!(*verdict("App.Main", "careful"), Ok(None));
}

#[test]
fn two_analyses_keep_their_own_definitions_of_the_same_names() {
    let total = main_with(
        "total",
        &format!(
            "import Other\n\n{}",
            contracted(
                "total",
                &["require (0 <= n && n <= 100)", "ensure (fun r -> n <= r)"],
                "n + Other.fee n",
            )
        ),
    );
    let with_fee = |fee: &str| {
        let host = host(&total);
        let module =
            format!("module Other exposing (fee)\n\nfee : Int -> Int\nlet fee n = {fee}\n");
        host.write("/other/src/Other.fl", &module);
        defined(&host)
    };
    let (old, new) = (
        with_fee("if n == 0 then 0 else 1"),
        with_fee("if n == 0 then 0 else 0 - 1"),
    );

    assert_eq!(
        body(&old, "App.Main", "total"),
        body(&new, "App.Main", "total")
    );
    assert_ne!(body(&old, "Other", "fee"), body(&new, "Other", "fee"));
    assert_eq!(contract(&old, "App.Main", "total").verdict, Ok(None));
    assert!(matches!(
        contract(&new, "App.Main", "total").verdict,
        Err(ContractFailure::Postcondition { .. })
    ));
}

#[test]
fn a_name_is_found_in_the_module_of_its_own_package() {
    let host = host(&main_with(
        "max",
        "import Int\nimport Other\n\nmax : Int -> Int\nlet max n = Int.max n (Other.max n)\n",
    ));
    host.write(
        "/p/src/Int.fl",
        "module Int exposing (max)\n\nmax : Int -> Int -> Int\nlet max a _ = a\n",
    );
    let other = contracted("max", &[NOT_NEGATIVE], "0");
    host.write(
        "/other/src/Other.fl",
        &format!("module Other exposing (max)\n\n{other}"),
    );
    let found = defined(&host);

    let package = |module: &str| {
        let compiled = (found.compilation.modules.iter()).find(|m| m.name == module);
        compiled.expect("a module of the run").package.as_deref()
    };
    assert_eq!(package("Int__own"), None);
    assert_eq!(package("Other"), Some("other"));
    let at = |module| found.item(module, "max").expect("defined").span;
    let places = [at("App.Main"), at("Int__own"), at("Other"), at("Int")];
    for (i, place) in places.iter().enumerate() {
        assert!(!places[..i].contains(place), "{places:?}");
    }
    // no root selects the library: its contract is there, and not verified
    assert!(found.has_contract("Other", "max"));
    assert!(found.contract("Other", "max").is_none());
}

#[test]
fn an_inline_module_is_found_by_the_name_in_the_source_and_in_the_ir() {
    let fee = contracted("fee", &["ensure (fun r -> r == n)"], "same n");
    let inner = format!("{fee}same : Int -> Int\nlet same n = n").replace('\n', "\n  ");
    let found = defined(&host(&main_with(
        "total",
        &format!(
            "module Rates exposing (fee) =\n  {inner}\n\ntotal : Int -> Int\nlet total n = Rates.fee n\n"
        ),
    )));

    assert_eq!(contract(&found, "App.Main.Rates", "fee").verdict, Ok(None));
    assert!(found.has_contract("App.Main", "Rates$fee"));
    assert!(!found.has_contract("App.Main.Rates", "same"));
    assert_eq!(
        body(&found, "App.Main.Rates", "same"),
        body(&found, "App.Main", "Rates$same")
    );
}

#[test]
fn a_refusal_in_generated_code_is_at_the_block_it_comes_from() {
    let block = "pairs { x = n }";
    let text = format!(
        "{HEAD}point : Int -> {{ x : Int; blocks : Float }}\nlet point n\nwhere\n  require (0 <= n)\n=\n  {block}\n"
    );
    let found = defined(&host(&text));
    let Err(ContractFailure::Refused(refused)) = &contract(&found, "App.Main", "point").verdict
    else {
        panic!("a record is outside the domain");
    };
    assert_eq!(text.get(refused.span.range()), Some(block));
}

#[test]
fn a_project_with_an_error_has_no_definitions() {
    let host = host(&main_with("n", "n : Int\nlet n = \"text\"\n"));
    let mut sources = SourceMap::default();
    let project = library(&mut sources);
    let (diagnostics, found) = definitions(&host, &mut sources, Some(&project), &roots(), None);
    assert!(diagnostics.iter().any(|d| d.severity == Severity::Error));
    assert!(found.is_none());
}
