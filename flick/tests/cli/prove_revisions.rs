//! The pairs of revisions in `tests/revisions` and what a comparison of each
//! must say (`docs/formal/revision-comparison.md`). The results are checked
//! apart from `flick prove --against` first: `own` is `flick prove` on each
//! revision, the other obligations are ordinary contracts over both, and every
//! witness is run.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

mod manifest;

use manifest::{
    Case, Manifest, Obligations, Outcome, Own, Revision, Status, corpus, problems, root,
};

use serde_json::{Map, Value};

use super::prove_contracts::{LIB, json_diagnostics};
use crate::common::{flick_in, project};
use crate::repository::Repository;

/// The modules of one revision: name to source.
fn modules(case: &Case, revision: Revision) -> BTreeMap<String, String> {
    let dir = root().join(&case.id).join(revision.directory()).join("App");
    (fs::read_dir(&dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display())))
        .map(|entry| {
            let path = entry.expect("an entry").path();
            let name = path.file_stem().expect("a name").to_string_lossy();
            let source = fs::read_to_string(&path).expect("a source");
            (format!("App.{name}"), source)
        })
        .collect()
}

/// `simplified-branch` as the first part of a module name.
fn prefix(id: &str) -> String {
    (id.split('-'))
        .map(|word| word[..1].to_uppercase() + &word[1..])
        .collect()
}

fn file(module: &str) -> String {
    format!("src/{}.fl", module.replace('.', "/"))
}

/// A module of `App` moved under `prefix`, with its path.
fn under(prefix: &str, module: &str, source: &str) -> (String, String) {
    let source = (source.replace("module App.", &format!("module {prefix}.App.")))
        .replace("import App.", &format!("import {prefix}.App."));
    (file(&format!("{prefix}.{module}")), source)
}

/// A function as its source spells it.
struct Function {
    parameters: Vec<String>,
    /// Of the parameters, each followed by an arrow.
    types: String,
    result: String,
    requires: Vec<String>,
    /// Of `result`.
    ensures: Vec<String>,
}

/// The end of what `text` opens, or where `stop` is outside parentheses.
fn outside(text: &str, stop: impl Fn(char) -> bool) -> usize {
    let mut depth = 0;
    for (at, c) in text.char_indices() {
        match c {
            _ if depth == 0 && stop(c) => return at,
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
    }
    text.len()
}

fn words(text: &str, from: &str, to: &str) -> String {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = String::new();
    let mut rest = text;
    while let Some(first) = rest.chars().next() {
        let len = rest.find(|c| word(c) != word(first)).unwrap_or(rest.len());
        out.push_str(if &rest[..len] == from {
            to
        } else {
            &rest[..len]
        });
        rest = &rest[len..];
    }
    out
}

/// The function `name` of `source`, and `source` without its clauses: a call
/// of a function with a contract is known by the contract alone.
fn function(source: &str, name: &str) -> (Function, String) {
    let signature = (source.lines())
        .find_map(|line| line.strip_prefix(&format!("{name} : ")))
        .expect("a signature");
    let (types, result) = signature.rsplit_once("->").expect("a function");
    let result = result.rsplit("} ").next().unwrap_or(result).trim();
    let start = source
        .find(&format!("\nlet {name} "))
        .expect("a definition");
    let head = &source[start + 1..];
    let end = outside(head, |c| c == '=');
    let (names, mut clauses) = head[..end]
        .split_once("where")
        .unwrap_or((&head[..end], ""));
    let mut out = Function {
        parameters: names
            .split_whitespace()
            .skip(2)
            .map(str::to_owned)
            .collect(),
        types: format!("{types}-> "),
        result: result.to_owned(),
        requires: Vec::new(),
        ensures: Vec::new(),
    };
    while let Some((kind, rest)) = clauses.trim_start().split_once(' ') {
        let len = outside(rest, char::is_whitespace);
        let clause = &rest[..len];
        if kind == "require" {
            out.requires.push(clause.to_owned());
        } else {
            let (binder, promise) = (clause.strip_prefix("(fun "))
                .and_then(|c| c.strip_suffix(')'))
                .and_then(|c| c.split_once(" -> "))
                .expect("a promise about a named result");
            out.ensures
                .push(format!("({})", words(promise, binder, "result")));
        }
        clauses = &rest[len..];
    }
    let bare = format!("{}{} {}", &source[..=start], names.trim_end(), &head[end..]);
    (out, bare)
}

/// The obligations beside `own` as contracts over both revisions, and
/// functions that evaluate the clauses.
fn comparison(case: &Case, old: &Function, new: &Function) -> String {
    let (module, name) = case.compare.rsplit_once('.').expect("a qualified name");
    let prefix = prefix(&case.id);
    assert_eq!(old.parameters, new.parameters, "{}", case.id);
    let all = |clauses: &[String]| match clauses {
        [] => "true".to_owned(),
        clauses => clauses.join(" && "),
    };
    let required = |clauses: &[String]| -> String {
        clauses
            .iter()
            .fold(String::new(), |out, c| out + "  require " + c + "\n")
    };
    let shown = |clauses: &[String]| format!("  ensure (fun _ -> {})\n", all(clauses));
    let given = required(&old.requires);
    let (types, result) = (&old.types, &old.result);
    let parameters = old.parameters.join(" ");
    let mut out = format!("module {prefix}.Compare exposing (..)\n");
    let obligations = case.obligations.as_ref().expect("results");
    let calls = !matches!(obligations.body, Status::Refused | Status::NotChecked);
    if calls {
        for revision in ["New", "Old"] {
            let _ = write!(out, "\nimport {prefix}.{revision}.{module} as {revision}");
        }
        out.push('\n');
    }
    let _ = write!(
        out,
        "
allowed : {types}Bool
let allowed {parameters} = {}

allows : {types}Bool
let allows {parameters} = {}

promised : {types}{result} -> Bool
let promised {parameters} result = {}

promises : {types}{result} -> Bool
let promises {parameters} result = {}
",
        all(&old.requires),
        all(&new.requires),
        all(&old.ensures),
        all(&new.ensures),
    );
    // a clause is read over the integers where it is one of a contract
    let mut contract = |name: &str, types: &str, parameters: &str, clauses: &str, body: &str| {
        let _ = write!(
            out,
            "
{name} : {types}Bool
let {name} {parameters}
where
{clauses}=
  {body}
"
        );
    };
    if obligations.domain != Status::NotChecked {
        let clauses = given.clone() + &shown(&new.requires);
        contract("domain", types, &parameters, &clauses, "true");
        contract(
            "guarantee",
            &format!("{types}{result} -> "),
            &format!("{parameters} result"),
            &(given.clone() + &required(&new.ensures) + &shown(&old.ensures)),
            "true",
        );
    }
    if calls {
        let same = format!("Old.{name} {parameters} == New.{name} {parameters}");
        let clauses = given + "  ensure (fun holds -> holds)\n";
        contract("body", types, &parameters, &clauses, &same);
        let _ = write!(
            out,
            "\nvalues : {types}({result}, {result})\nlet values {parameters} = (Old.{name} {parameters}, New.{name} {parameters})\n"
        );
    }
    out
}

type Findings = BTreeMap<(String, String), String>;

/// What `flick prove` says of the contracts of a project: the code of the
/// first finding of each, by the file and the function it is about.
fn prove(name: &str, files: &BTreeMap<String, String>) -> Findings {
    let mut all = vec![("flick.toml", LIB)];
    all.extend(
        files
            .iter()
            .map(|(path, text)| (path.as_str(), text.as_str())),
    );
    let dir = project(name, &all);
    let run = flick_in(&dir, &["prove", "--diagnostics", "json"]);
    let mut out = BTreeMap::new();
    for finding in json_diagnostics(&run.stderr) {
        let code = finding["code"].as_str().expect("a code");
        if finding["severity"] != "error" && code != "FLICK-T146" {
            continue;
        }
        let path = finding["path"].as_str().expect("a path");
        // a range error names no function, so its place tells
        let named = (finding["message"].as_str())
            .filter(|_| code != "FLICK-T089")
            .and_then(|m| m.split("of `").nth(1));
        let function = named.and_then(|m| m.split('`').next()).unwrap_or_else(|| {
            let source = &files[path];
            let start = finding["range"]["start"].as_u64().expect("a start");
            let start = usize::try_from(start).expect("an offset");
            let line_end = source[start..]
                .find('\n')
                .map_or(source.len(), |n| start + n);
            (source[..line_end].lines().rev())
                .find_map(|line| line.split_once(" : "))
                .map_or("", |(name, _)| name)
        });
        out.entry((path.to_owned(), function.to_owned()))
            .or_insert_with(|| code.to_owned());
    }
    out
}

fn call(function: &str, at: &[i64]) -> String {
    at.iter().fold(function.to_owned(), |mut out, n| {
        let _ = write!(out, " ({n})");
        out
    })
}

/// Whether `at` meets the premises of an obligation, and what it asks there.
fn against(prefix: &str, obligation: &str, at: &[i64], arity: usize) -> String {
    let here = |function: &str, at: &[i64]| call(&format!("{prefix}.{function}"), at);
    let allowed = here("allowed", &at[..arity]);
    match obligation {
        "domain" => format!("({allowed}, {})", here("allows", at)),
        "guarantee" => {
            let promises = here("promises", at);
            format!("({allowed} && {promises}, {})", here("promised", at))
        }
        _ => format!("({allowed}, {})", here(obligation, at)),
    }
}

/// Phrases that run the witnesses of `case`, whose function takes `arity`
/// arguments, with what each must print.
fn witnesses(case: &Case, arity: usize) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let Some(obligations) = &case.obligations else {
        return out;
    };
    let prefix = prefix(&case.id);
    let here = |function: &str, at: &[i64]| call(&format!("{prefix}.{function}"), at);
    if let Own::Refuted { at, revision, .. } = &obligations.own {
        let allowed = *revision == Revision::Baseline || case.outcome == Outcome::Changed;
        out.push((here("allowed", at), format!("{allowed} : Bool")));
    }
    for (name, status) in obligations.others() {
        let Status::Refuted { at, values } = status else {
            continue;
        };
        out.push((
            against(&prefix, name, at, arity),
            "(true, false) : (Bool, Bool)".to_owned(),
        ));
        if let Some([old, new]) = values {
            out.push((here("values", at), format!("({old}, {new}) : (Int, Int)")));
        }
    }
    out
}

/// Compares what was found of `case` with its manifest entry.
fn check(case: &Case, old: &Findings, new: &Findings, both: &Findings) {
    let Some(obligations) = &case.obligations else {
        return;
    };
    let (module, name) = case.compare.rsplit_once('.').expect("a qualified name");
    let prefix = prefix(&case.id);
    let key = (file(&format!("{prefix}.{module}")), name.to_owned());
    let found = [old, new].map(|findings| findings.get(&key).map(String::as_str));
    assert_eq!(found, obligations.own.codes(), "{}", case.id);
    for (name, status) in obligations.others() {
        let wanted = match status {
            Status::Proved => &[][..],
            Status::Refuted { .. } => &["FLICK-T087", "FLICK-T089"],
            Status::Exhausted => &["FLICK-T084"],
            // no contract was written for it
            Status::Refused | Status::NotChecked => continue,
        };
        match both.get(&(file(&format!("{prefix}.Compare")), name.to_owned())) {
            None => assert!(wanted.is_empty(), "{}: `{name}` is proved", case.id),
            Some(code) => assert!(
                wanted.contains(&code.as_str()),
                "{}: `{name}`: {code}",
                case.id
            ),
        }
    }
}

#[test]
fn every_pair_gives_the_results_of_the_manifest() {
    let (text, directories) = corpus();
    let manifest: Manifest = serde_json::from_str(&text).expect("a manifest");
    assert_eq!(problems(&manifest, &directories), Vec::<String>::new());

    let reported = reported("prove_revisions_witnesses", &manifest);
    let mut projects = [Revision::Baseline, Revision::Candidate].map(|r| (r, BTreeMap::new()));
    let mut compared = BTreeMap::new();
    let mut phrases = Vec::new();
    let mut expected = Vec::new();
    for case in &manifest.cases {
        if case.obligations.is_none() {
            continue;
        }
        let (module, name) = case.compare.rsplit_once('.').expect("a qualified name");
        let prefix = prefix(&case.id);
        let mut functions = Vec::new();
        for ((revision, files), side) in projects.iter_mut().zip(["Old", "New"]) {
            for (path, source) in modules(case, *revision) {
                files.extend([under(&prefix, &path, &source)]);
                let mut bare = source;
                if path == module {
                    let (function, without) = function(&bare, name);
                    functions.push(function);
                    bare = without;
                }
                compared.extend([under(&format!("{prefix}.{side}"), &path, &bare)]);
            }
        }
        let text = comparison(case, &functions[0], &functions[1]);
        compared.insert(file(&format!("{prefix}.Compare")), text);

        for (phrase, value) in witnesses(case, functions[0].parameters.len()) {
            phrases.push(format!("import {prefix}.Compare as {prefix}"));
            phrases.push(phrase);
            expected.push(format!("{}: {value}", case.id));
        }
        // the command may show another input than the manifest
        let witness = &of_case(&reported, case)["counterexample"];
        let given = |value: &Value| -> i64 {
            (value.as_str().and_then(|n| n.parse().ok())).expect("an `Int`")
        };
        let named = functions[0].parameters.iter();
        let at = named.map(|name| given(&witness["arguments"][name]));
        let refuted = (case.obligations.iter().flat_map(Obligations::others))
            .find(|(_, status)| matches!(status, Status::Refuted { .. }));
        if let Some((name @ ("domain" | "guarantee"), _)) = refuted {
            let mut at: Vec<i64> = at.collect();
            let arity = at.len();
            if name == "guarantee" {
                at.push(given(&witness["result"]));
            }
            phrases.push(format!("import {prefix}.Compare as {prefix}"));
            phrases.push(against(&prefix, name, &at, arity));
            expected.push(format!("{}: (true, false) : (Bool, Bool)", case.id));
        } else if refuted.is_some() {
            let at: Vec<i64> = at.collect();
            let [old, new] = ["baseline", "candidate"].map(|side| given(&witness[side]));
            assert_ne!(old, new, "{}", case.id);
            phrases.push(format!("import {prefix}.Compare as {prefix}"));
            let here = |function: &str| call(&format!("{prefix}.{function}"), &at);
            phrases.push(format!("({}, {})", here("allowed"), here("values")));
            expected.push(format!(
                "{}: (true, ({old}, {new})) : (Bool, (Int, Int))",
                case.id
            ));
        }
    }

    let [old, new] = projects.map(|(revision, files)| {
        prove(&format!("prove_revisions_{}", revision.directory()), &files)
    });
    let both = prove("prove_revisions_compared", &compared);
    for case in &manifest.cases {
        check(case, &old, &new, &both);
    }

    let mut arguments = vec!["repl"];
    arguments.extend(phrases.iter().flat_map(|phrase| ["--eval", phrase]));
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("prove_revisions_compared");
    let run = flick_in(&dir, &arguments);
    let printed = String::from_utf8_lossy(&run.stdout);
    let printed: Vec<_> = (printed.lines().zip(&expected))
        .map(|(line, want)| format!("{}: {line}", want.split(':').next().unwrap_or_default()))
        .collect();
    assert_eq!(
        printed,
        expected,
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
}

/// What `flick prove --against` reports of each function of the corpus, in a
/// repository `name`.
fn reported(name: &str, manifest: &Manifest) -> Vec<Value> {
    let repository = Repository::new(name);
    repository.write("flick.toml", LIB);
    for revision in [Revision::Baseline, Revision::Candidate] {
        let _ = fs::remove_dir_all(repository.dir.join("src"));
        for case in &manifest.cases {
            for (module, source) in modules(case, revision) {
                let (path, source) = under(&prefix(&case.id), &module, &source);
                repository.write(&path, &source);
            }
        }
        if revision == Revision::Baseline {
            repository.commit("v1");
        }
    }
    let args = ["prove", "--against", "v1", "--diagnostics", "json"];
    let run = repository.run("", &args);
    assert_eq!(run.status.code(), Some(1), "{run:?}");
    let event: Value = serde_json::from_slice(&run.stderr).expect("one event");
    event["functions"].as_array().expect("a list").clone()
}

/// What was reported of the function of `case`.
fn of_case<'a>(functions: &'a [Value], case: &Case) -> &'a Value {
    let (module, name) = case.compare.rsplit_once('.').expect("a qualified name");
    let home = format!("{}.{module}", prefix(&case.id));
    (functions.iter())
        .find(|f| f["module"] == home.as_str() && f["name"] == name)
        .unwrap_or_else(|| panic!("{} is not listed", case.id))
}

#[test]
fn the_command_says_what_the_manifest_does() {
    let (text, _) = corpus();
    let manifest: Manifest = serde_json::from_str(&text).expect("a manifest");
    let functions = reported("prove_revisions_against", &manifest);
    for case in &manifest.cases {
        let (module, name) = case.compare.rsplit_once('.').expect("a qualified name");
        let found = of_case(&functions, case);
        let outcome = case.outcome.word();
        assert_eq!(found["outcome"], outcome, "{}: {found}", case.id);
        let Some(obligations) = &case.obligations else {
            assert_eq!(found["reason"].as_str(), case.reason.as_deref());
            continue;
        };
        for (obligation, wanted) in obligations.words() {
            let said = &found["obligations"][obligation];
            assert_eq!(said, wanted, "{}: {found}", case.id);
        }
        if let Own::Refuted { at, .. } = &obligations.own {
            let source = &modules(case, Revision::Candidate)[module];
            let names = function(source, name).0.parameters;
            let input: Map<String, Value> = (names.into_iter().zip(at))
                .map(|(name, n)| (name, n.to_string().into()))
                .collect();
            let said = &found["counterexample"]["arguments"];
            assert_eq!(said, &Value::from(input), "{}", case.id);
        }
    }
}
