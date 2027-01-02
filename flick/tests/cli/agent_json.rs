//! `flick agent --json`: one value on stdout whatever came of the run, as
//! the published schema describes it.

use std::fs;
use std::path::{Path, PathBuf};

use serde_json::Value;

use super::agent_context::project;
use crate::common::flick_in;

const LETTERS: &str =
    "module App.Letters exposing (greet)\n\ngreet : Int -> Int\nlet /* привет */ greet n = n\n";

/// Beside the two modules of the project: a second one that ends with
/// `Store`, one with nothing in it and one with an error.
const FILES: [(&str, &str); 4] = [
    (
        "src/Old/Store.fl",
        "module Old.Store exposing (size)\n\nsize : Int\nlet size = 1\n",
    ),
    ("src/App/Empty.fl", "module App.Empty exposing ()\n"),
    ("src/App/Letters.fl", LETTERS),
    (
        "src/App/Broken.fl",
        "module App.Broken exposing (total)\n\ntotal : Int -> Int\nlet total n = n + missing\n\nlet twice n = missing n\n",
    ),
];

/// The one value of a run and its exit code.
pub fn ask(dir: &Path, args: &[&str]) -> (Option<i32>, Value) {
    let out = flick_in(dir, args);
    let stdout = String::from_utf8(out.stdout).expect("utf-8");
    assert_eq!(stdout.matches('\n').count(), 1, "{args:?}: {stdout}");
    assert!(!stdout.contains('\u{1b}'), "{args:?}: {stdout}");
    assert_eq!(String::from_utf8_lossy(&out.stderr), "", "{args:?}");
    let value = serde_json::from_str(&stdout).expect("one JSON value");
    (out.status.code(), value)
}

fn context(dir: &Path, args: &[&str]) -> Value {
    let (code, value) = ask(dir, &[&["agent", "--json", "context"], args].concat());
    assert_eq!(code, Some(0), "{value:#}");
    value
}

pub fn schema() -> Value {
    published("agent-v1.json")
}

pub fn published(name: &str) -> Value {
    let schemas = Path::new(env!("CARGO_MANIFEST_DIR")).join("../docs/public/schemas");
    let path = schemas.join(name);
    serde_json::from_str(&fs::read_to_string(path).expect("schema")).expect("JSON")
}

/// Where `value` is not what `schema` says, with the keywords the published
/// one uses. A field it does not describe is an error here, though readers
/// skip it: the schema would be out of date.
pub fn mismatch(root: &Value, schema: &Value, value: &Value, at: &str) -> Option<String> {
    let wrong = |why: &str| Some(format!("{at}: {why}: {value}"));
    if let Some(name) = schema["$ref"].as_str() {
        let name = name.strip_prefix("#/$defs/").expect("a definition");
        return mismatch(root, &root["$defs"][name], value, at);
    }
    if let Some(options) = schema["oneOf"].as_array() {
        let why: Vec<_> = (options.iter())
            .filter_map(|option| mismatch(root, option, value, at))
            .collect();
        return (why.len() + 1 != options.len()).then(|| format!("{at}: one of {why:#?}"));
    }
    if schema.get("const").is_some_and(|only| only != value) {
        return wrong("not the constant");
    }
    if let Some(values) = schema["enum"].as_array()
        && !values.contains(value)
    {
        return wrong("not in the enumeration");
    }
    let kind = match value {
        Value::Null => "null",
        Value::Bool(_) => "boolean",
        Value::Number(number) if number.is_f64() => "number",
        Value::Number(_) => "integer",
        Value::String(_) => "string",
        Value::Array(_) => "array",
        Value::Object(_) => "object",
    };
    let is = |k: &Value| k == kind || (k == "number" && kind == "integer");
    let fits = match &schema["type"] {
        Value::Null => true,
        Value::Array(kinds) => kinds.iter().any(is),
        only => is(only),
    };
    if !fits {
        return wrong("another type");
    }
    let first = schema["prefixItems"].as_array();
    match value {
        Value::Array(items) if first.is_some_and(|first| first.len() != items.len()) => {
            wrong("not as many items")
        }
        Value::Array(items) => (items.iter().enumerate()).find_map(|(i, item)| {
            let schema = first.map_or(&schema["items"], |first| &first[i]);
            mismatch(root, schema, item, &format!("{at}[{i}]"))
        }),
        Value::Object(fields) => {
            // `rewrite` belongs to `--diagnostics json`
            let described = schema["properties"].as_object()?;
            let required = schema["required"].as_array().into_iter().flatten();
            for name in required.filter_map(Value::as_str) {
                if !fields.contains_key(name) {
                    return wrong(&format!("no `{name}`"));
                }
            }
            (fields.iter()).find_map(|(name, field)| match described.get(name) {
                Some(schema) => mismatch(root, schema, field, &format!("{at}.{name}")),
                None => wrong(&format!("`{name}` is not described")),
            })
        }
        _ => None,
    }
}

fn with_more_files(name: &str) -> PathBuf {
    let dir = project(name);
    fs::create_dir_all(dir.join("src/Old")).expect("dirs");
    for (path, text) in FILES {
        fs::write(dir.join(path), text).expect("source");
    }
    dir
}

#[test]
fn every_outcome_is_one_value_with_its_exit_code() {
    let dir = with_more_files("json");
    let outside = dir.with_file_name("json_outside");
    fs::create_dir_all(&outside).expect("dirs");
    let schema = schema();
    for (dir, args, code, command, outcome) in [
        (
            &dir,
            "agent --json context Checkout",
            0,
            "context",
            "success",
        ),
        (
            &dir,
            "agent context Checkout --symbol dispatch --json",
            0,
            "context",
            "success",
        ),
        (
            &dir,
            "agent --json context App.Empty",
            0,
            "context",
            "success",
        ),
        (&dir, "agent --json context Broken", 0, "context", "partial"),
        (
            &dir,
            "agent --json context Chekout",
            1,
            "context",
            "missing",
        ),
        (
            &dir,
            "agent --json context src/None.fl",
            1,
            "context",
            "missing",
        ),
        (
            &dir,
            "agent --json context Checkout --symbol nope",
            1,
            "context",
            "missing",
        ),
        (
            &dir,
            "agent --json context Store",
            1,
            "context",
            "ambiguous",
        ),
        (&dir, "agent --json context", 2, "context", "invalid"),
        (
            &dir,
            "agent --json context Checkout --limit x",
            2,
            "context",
            "invalid",
        ),
        (
            &dir,
            "agent --json context Checkout --package x",
            2,
            "context",
            "invalid",
        ),
        (&dir, "agent --json", 2, "", "invalid"),
        (&dir, "agent --json nothing", 2, "", "invalid"),
        (
            &dir,
            "--nothing agent --json context Checkout",
            2,
            "",
            "invalid",
        ),
        (
            &outside,
            "agent --json context X --project .",
            2,
            "context",
            "invalid",
        ),
    ] {
        let args: Vec<_> = args.split(' ').collect();
        let (exit, value) = ask(dir, &args);
        assert_eq!(exit, Some(code), "{args:?}: {value:#}");
        assert_eq!(value["command"].as_str().unwrap_or_default(), command);
        assert_eq!(value["outcome"], outcome, "{args:?}: {value:#}");
        assert_eq!(mismatch(&schema, &schema, &value, "$"), None, "{args:?}");
        let explained = value["diagnostics"]
            .as_array()
            .is_some_and(|d| !d.is_empty());
        assert_eq!(explained, outcome != "success", "{args:?}: {value:#}");
    }
}

#[test]
fn an_ambiguous_target_lists_what_to_ask_for() {
    let dir = with_more_files("json_ambiguous");
    let (_, value) = ask(&dir, &["agent", "--json", "context", "Store"]);
    let candidates = &value["payload"]["candidates"];
    assert_eq!(*candidates, serde_json::json!(["App.Store", "Old.Store"]));
    for candidate in candidates.as_array().expect("candidates") {
        let name = candidate.as_str().expect("name");
        assert_eq!(context(&dir, &[name])["payload"]["module"], name);
    }
}

#[test]
fn text_and_json_say_the_same_and_stay_the_same() {
    let dir = with_more_files("json_text");
    assert_eq!(context(&dir, &["App.Store"]), context(&dir, &["App.Store"]));
    for target in ["App.Checkout", "App.Broken"] {
        let value = context(&dir, &[target]);
        let text = flick_in(&dir, &["agent", "context", target]);
        let text = String::from_utf8(text.stdout).expect("utf-8");
        let declarations = value["payload"]["declarations"].as_array().expect("array");
        assert_eq!(text.split("\n\n").count(), declarations.len() + 1, "{text}");
        for (said, d) in text.split("\n\n").skip(1).zip(declarations) {
            let place = &d["place"];
            let signature = d["signature"].as_str().unwrap_or("twice : _");
            let path = place["path"].as_str().expect("path");
            let head = format!(
                "{signature}\n// {path}:{}:{}",
                place["line"], place["column"]
            );
            assert!(said.starts_with(&head), "{head} is not in {said}");
            let standing = d["standing"].as_str().expect("standing");
            assert_eq!(
                said.contains(&format!("// {standing}: ")),
                standing != "checked"
            );
        }
    }
}

#[test]
fn init_says_what_it_did_and_a_dry_run_the_same_unwritten() {
    let dir = project("json_init");
    let file = dir.join("AGENTS.md");
    let schema = schema();
    let init = |args: &[&str], code: i32, outcome: &str| {
        let (exit, value) = ask(&dir, &[&["agent", "init", "--json"], args].concat());
        assert_eq!(exit, Some(code), "{args:?}: {value:#}");
        assert_eq!(value["command"], "init");
        assert_eq!(value["outcome"], outcome);
        assert_eq!(mismatch(&schema, &schema, &value, "$"), None, "{args:?}");
        value
    };
    for (before, action) in [
        (None, "created"),
        (Some("# Ours\n"), "appended"),
        (
            Some("<!-- flick:begin -->\n<!-- flick:end -->\n"),
            "updated",
        ),
    ] {
        if let Some(text) = before {
            fs::write(&file, text).expect("write");
        }
        let text = flick_in(&dir, &["agent", "init", "--dry-run"]);
        let text = String::from_utf8(text.stdout).expect("utf-8");
        let planned = init(&["--dry-run"], 0, "success");
        let mut done = init(&[], 0, "success");
        assert_eq!(planned["payload"]["path"], "AGENTS.md");
        assert_eq!(planned["payload"]["action"], action);
        assert_eq!(planned["payload"]["written"], false);
        assert_eq!(done["payload"]["written"], true);
        done["payload"]["written"] = false.into();
        assert_eq!(planned, done);
        let diff = planned["payload"]["diff"].as_str().expect("a diff");
        assert!(diff.starts_with("--- "), "{diff}");
        assert_eq!(text.split_once('\n').map(|(_, rest)| rest), Some(diff));
        assert_eq!(
            init(&[], 0, "success")["payload"],
            serde_json::json!({ "path": "AGENTS.md", "action": "unchanged", "written": false, "diff": "" })
        );
    }
    let broken = "# Ours\n<!-- flick:begin -->\n";
    fs::write(&file, broken).expect("write");
    let said = &init(&[], 2, "invalid")["diagnostics"][0];
    assert_eq!(said["path"], "AGENTS.md");
    assert_eq!(said["range"], serde_json::json!({ "start": 7, "end": 27 }));
    assert_eq!(fs::read_to_string(&file).expect("kept"), broken);
    init(&["--package", "x"], 2, "invalid");
    init(&["--write"], 2, "invalid");
}

#[test]
fn an_unknown_row_is_not_an_empty_one() {
    let dir = with_more_files("json_rows");
    let value = context(&dir, &["App.Broken"]);
    let rows: Vec<_> = (value["payload"]["declarations"].as_array().expect("array"))
        .iter()
        .map(|d| (d["standing"].clone(), d["effects"]["state"].clone()))
        .collect();
    assert_eq!(
        rows,
        [
            ("unconfirmed".into(), "pure".into()),
            ("unknown".into(), "unknown".into())
        ]
    );
}

#[test]
fn a_range_counts_bytes_and_a_column_characters() {
    let dir = with_more_files("json_letters");
    let place = &context(&dir, &["Letters"])["payload"]["declarations"][0]["place"];
    let offset =
        |end: &str| usize::try_from(place["range"][end].as_u64().expect("offset")).expect("small");
    assert_eq!(LETTERS.get(offset("start")..offset("end")), Some("greet"));
    assert_eq!((&place["line"], &place["column"]), (&4.into(), &18.into()));
}

#[test]
fn a_limit_counts_what_it_leaves_out() {
    let dir = project("json_limit");
    let value = context(&dir, &["Store", "--symbol", "Users", "--limit", "1"]);
    let payload = &value["payload"];
    assert_eq!(payload["dependencies"].as_array().map(Vec::len), Some(1));
    assert_eq!(payload["omitted-dependencies"], 1);
    assert_eq!(payload["declarations"][0]["omitted-uses"], 1);
}
