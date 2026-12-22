//! The model checks the programs of `tests/run/model.txt` and runs them,
//! printing what the JS and Go builds print: each is in
//! `tests/run/portable.txt`, whose cases `just e2e` compares on both
//! targets with the same `.stdout`.
//! Every other case of `tests/run` is in `tests/run/model_gaps.txt` (the
//! `stdlib/` ones in `model_gaps_stdlib.txt`) with what
//! stops the model, so a case is run here or says why it is not.

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::{env, fs, panic, thread};

use flick_core::ir::{Expr, ExprKind, ItemKind};
use flick_core::types::Dict;
use flick_core::types::lang::{self, Lang};
use flick_model::eval::Outcome;
use flick_model::run;
use flick_model::syntax::Path as ModelPath;
use flick_model::translate::instance;
use flick_test_support::entries;

#[path = "support/fixture.rs"]
mod fixture;

/// Steps a case may take: enough for every case listed, few enough that a
/// loop in the model fails fast.
const FUEL: u64 = 50_000_000;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/run")
}

fn cases(list: &str) -> Vec<String> {
    let text = fs::read_to_string(root().join(list)).expect("readable list of cases");
    entries(&text).into_iter().map(str::to_owned).collect()
}

#[test]
fn a_field_visitor_rejects_another_fields_dictionary() {
    fn cross_field(expr: &mut Expr) {
        if let ExprKind::Dicts(_, dicts) = &mut expr.kind
            && let [Dict::Given(field)] = dicts.as_mut_slice()
            && field == "a"
        {
            "b".clone_into(field);
        }
        expr.each_child_mut(&mut cross_field);
    }

    let mut modules = run::compile_source(
        "module Main exposing (rendered)\n\
         let rendered = Record.map_fields (Record.ForFields : Record.ForFields Show) \
         (fun _ value -> show value) { a = 1; b = true }\n",
    )
    .expect("record visitor compiles");
    let errors = run::check(&modules, &run::program(&modules));
    assert!(errors.is_empty(), "{errors:?}");
    let mut visitor = None;
    for module in &mut modules {
        for item in &mut Arc::make_mut(&mut module.ir).items {
            if let ItemKind::Instance { info, methods } = &mut item.kind
                && lang::item(Lang::AllFields).is(&info.class.0, &info.class.1)
            {
                visitor = Some(instance(&info.module, &info.name));
                for (_, method) in methods {
                    cross_field(method);
                }
            }
        }
    }
    let visitor = visitor
        .expect("a two-field instance was emitted")
        .to_string();
    let errors = run::check(&modules, &run::program(&modules));
    assert!(errors.iter().any(|e| e.starts_with(&visitor)), "{errors:?}");
}

#[test]
fn parameterized_error_rows_keep_their_arguments() {
    let modules = run::compile_source(
        r"module App.Main exposing (..)
type error Missing a = Missing a
integers : Eff none {Missing Int} Int
let integers = task { from_result (Err (Missing 7)) }
strings : Eff none {Missing String} Int
let strings = task { 0 }
",
    )
    .expect("both declared error rows are valid");
    let mut program = run::program(&modules);
    assert!(run::check(&modules, &program).is_empty());
    let integers = program.globals[&ModelPath::new("App.Main", "integers")].clone();
    program
        .globals
        .insert(ModelPath::new("App.Main", "strings"), integers);
    let errors = run::check(&modules, &program);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("App.Main.strings: "), "{errors:?}");
    assert!(
        errors[0].contains("Int") && errors[0].contains("String"),
        "{errors:?}"
    );
}

#[test]
fn module_dictionaries_are_checked_and_run_in_the_model() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/modules/App/DictionaryMain.fl");
    let modules = run::compile(&file).expect("module fixture compiles");
    let program = run::program(&modules);
    let errors = run::check(&modules, &program);
    assert!(
        errors.is_empty(),
        "model rejects the module fixture: {errors:?}"
    );
    let main = run::main_of(&modules).expect("main");
    let ran = run::run_main(&program, &main, FUEL);
    assert_eq!(ran.stdout, "ok\n", "{:?}", ran.outcome);
}

#[path = "run/implicit_regions.rs"]
mod implicit_regions;
#[path = "run/local_storage.rs"]
mod local_storage;

#[test]
fn higher_order_modules_erase_to_checked_core() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/modules/App/Hom/Main.fl");
    let modules = run::compile(&file).expect("higher-order fixture compiles");
    let templates: Vec<_> = modules
        .iter()
        .filter(|m| m.interface.parameterized.is_some())
        .collect();
    assert!(
        !templates.is_empty(),
        "fixture must include static templates"
    );
    assert!(
        templates.iter().all(|m| m.ir.items.is_empty()),
        "unapplied templates have no executable core items"
    );
    let program = run::program(&modules);
    let errors = run::check(&modules, &program);
    assert!(
        errors.is_empty(),
        "model rejects the higher-order fixture: {errors:?}"
    );
    let main = run::main_of(&modules).expect("main");
    let ran = run::run_main(&program, &main, FUEL);
    assert_eq!(
        ran.stdout, "42 false false false true\n",
        "{:?}",
        ran.outcome
    );
    assert!(
        matches!(ran.outcome, Outcome::Value(_)),
        "{:?}",
        ran.outcome
    );
}

#[test]
fn existential_module_witnesses_run_in_the_model() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/modules/App/Main.fl");
    let modules = run::compile(&file).expect("module fixture compiles");
    let program = run::program(&modules);
    let errors = run::check(&modules, &program);
    assert!(
        errors.is_empty(),
        "model rejects the existential module fixture: {errors:?}"
    );
    let main = run::main_of(&modules).expect("main");
    let ran = run::run_main(&program, &main, FUEL);
    assert_eq!(ran.stdout, "ok\n", "{:?}", ran.outcome);
}

#[test]
fn inline_module_contract_pack_runs_in_the_model() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/run/bootstrap/inline_pack_nominals.fl");
    let modules = run::compile(&file).expect("inline module fixture compiles");
    let program = run::program(&modules);
    let errors = run::check(&modules, &program);
    assert!(
        errors.is_empty(),
        "model rejects the inline packed module fixture: {errors:?}"
    );
    let main = run::main_of(&modules).expect("main");
    let ran = run::run_main(&program, &main, FUEL);
    assert_eq!(ran.stdout, "hello Ada\n", "{:?}", ran.outcome);
}

#[test]
#[ignore = "runs every case of tests/run/model.txt; run `just model`"]
fn model_prints_what_the_builds_print() {
    let portable = cases("portable.txt");
    let only = env::var("FLICK_MODEL_ONLY").ok();
    let mut failures = Vec::new();
    for case in cases("model.txt") {
        assert!(
            portable.contains(&case),
            "`{case}` is in model.txt but not in portable.txt"
        );
        if only.as_ref().is_some_and(|o| !case.contains(o.as_str())) {
            continue;
        }
        let file = root().join(format!("{case}.fl"));
        let expected = fs::read_to_string(root().join(format!("{case}.stdout")))
            .expect("every case has a `.stdout`");
        let modules = match fixture::compile(&file) {
            Ok(modules) => modules,
            Err(e) => {
                failures.push(format!("{case}: does not compile:\n{e}"));
                continue;
            }
        };
        let program = run::program(&modules);
        let errors = run::check(&modules, &program);
        if !errors.is_empty() {
            failures.push(format!(
                "{case}: the model rejects it:\n{}",
                errors.join("\n")
            ));
            continue;
        }
        match run::main_of(&modules).map(|main| run::run_main(&program, &main, FUEL)) {
            Err(e) => failures.push(format!("{case}: {e}")),
            Ok(ran) => {
                let ended = match &ran.outcome {
                    Outcome::Value(_) | Outcome::Raise(_) | Outcome::Die(_) => None,
                    other => Some(format!("{other:?}")),
                };
                if let Some(why) = ended {
                    failures.push(format!(
                        "{case}: the model stopped: {why}\nprinted:\n{}",
                        ran.stdout
                    ));
                } else if ran.stdout != expected {
                    failures.push(format!(
                        "{case}: printed\n{}\nexpected\n{expected}",
                        ran.stdout
                    ));
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// Handlers of `control` operations, which only the Go build runs yet:
/// the model prints what it prints, and a second `resume` is a defect.
#[test]
#[ignore = "runs a program of tests/handlers; run `just model`"]
fn control_handlers_print_what_go_prints() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/handlers/control.fl");
    let modules = run::compile(&file).expect("control.fl compiles");
    let program = run::program(&modules);
    let errors = run::check(&modules, &program);
    assert!(
        errors.is_empty(),
        "the model rejects it:\n{}",
        errors.join("\n")
    );
    let main = run::main_of(&modules).expect("a main");
    let ran = run::run_main(&program, &main, FUEL);
    assert_eq!(
        ran.stdout,
        "[1, 2, 3]\n[3, 2, 1]\nscope closed\n7\n[1, 3]\n(7, 7)\nlast\nfirst\n19\n17\n11\n9\n(2, 7)\n(5, 5)\n(3, 7)\n"
    );
    assert!(
        matches!(&ran.outcome, Outcome::Die(why) if why.contains("`resume` ran twice")),
        "{:?}",
        ran.outcome
    );
}

/// A child reaches the handlers around where it started, as on both targets.
#[test]
#[ignore = "runs a program of tests/handlers; run `just model`"]
fn a_child_reaches_the_handlers_around_it() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/handlers/children.fl");
    let modules = run::compile(&file).expect("children.fl compiles");
    let program = run::program(&modules);
    let errors = run::check(&modules, &program);
    assert!(
        errors.is_empty(),
        "the model rejects it:\n{}",
        errors.join("\n")
    );
    let main = run::main_of(&modules).expect("a main");
    let ran = run::run_main(&program, &main, FUEL);
    assert_eq!(ran.stdout, "record\narm\n", "{:?}", ran.outcome);
}

/// Every case of `tests/run`, by path without `.fl`.
fn every_case() -> Vec<String> {
    let mut found = Vec::new();
    let mut dirs = vec![root()];
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(dir).expect("a directory of cases").flatten() {
            let path = entry.path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|e| e == "fl") {
                let case = path.strip_prefix(root()).expect("under tests/run");
                found.push(case.with_extension("").to_string_lossy().into_owned());
            }
        }
    }
    found.sort();
    found
}

#[test]
fn redaction_context_type_checks_before_the_native_url_call() {
    let modules = fixture::compile(&root().join("stdlib/http/redaction_context.fl"))
        .expect("the URL redaction fixture compiles");
    let errors = run::check(&modules, &run::program(&modules));
    assert!(errors.is_empty(), "{errors:#?}");
}

/// Why the model does not run `case` as the builds do; `None` when it does.
fn gap(case: &str, portable: bool) -> Option<String> {
    let file = root().join(format!("{case}.fl"));
    let Ok(modules) = fixture::compile(&file) else {
        return Some("does not compile alone".to_owned());
    };
    let program = run::program(&modules);
    // `Module.name: (Rule) message`: a form with no translation says which,
    // a rule of the model's own is named with what it rejects
    if let Some(first) = run::check(&modules, &program).first() {
        let line = first.lines().next().unwrap_or_default();
        let (name, rest) = line.split_once(": (").unwrap_or(("", line));
        let (rule, message) = rest.split_once(") ").unwrap_or((rest, ""));
        return Some(match rule {
            "Translation" => message.to_owned(),
            _ => format!("the model's ({rule}) rejects `{name}`"),
        });
    }
    let Ok(main) = run::main_of(&modules) else {
        return Some("has no `main` the model runs".to_owned());
    };
    let ran = run::run_main(&program, &main, FUEL);
    match &ran.outcome {
        Outcome::Stuck(why) => Some(why.lines().next().unwrap_or_default().to_owned()),
        Outcome::OutOfFuel => Some("runs out of the model's steps".to_owned()),
        _ if fs::read_to_string(root().join(format!("{case}.stdout"))).ok() != Some(ran.stdout) => {
            Some("prints something else".to_owned())
        }
        _ if !portable => Some("runs in the model; not in portable.txt".to_owned()),
        _ => None,
    }
}

/// The cases the model does not run say why, in `tests/run/model_gaps.txt`
/// and, for `stdlib/`, `model_gaps_stdlib.txt`:
/// a case that begins to run moves to `model.txt`, a new case is run or says
/// why not, and a reason that changes is written again.
#[test]
#[ignore = "runs every case of tests/run in the model; run `just model`"]
fn a_case_the_model_does_not_run_says_why() {
    let (listed, portable) = (cases("model.txt"), cases("portable.txt"));
    let found: Vec<String> = every_case()
        .into_iter()
        .filter(|case| !listed.contains(case))
        .map(|case| {
            let portable = portable.contains(&case);
            let reason = panic::catch_unwind(|| gap(&case, portable))
                .unwrap_or_else(|_| Some("the model panics".to_owned()));
            match reason {
                Some(reason) => format!("{case} # {reason}"),
                None => format!("{case} # runs as the builds do: move it to model.txt"),
            }
        })
        .collect();
    let text = ["model_gaps.txt", "model_gaps_stdlib.txt"]
        .map(|name| fs::read_to_string(root().join(name)).expect("a list of gaps"))
        .join("\n");
    let written: Vec<&str> = text
        .lines()
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .collect();
    let changed: Vec<String> = (found.iter())
        .filter(|line| !written.contains(&line.as_str()))
        .map(|line| format!("+ {line}"))
        .chain(
            (written.iter())
                .filter(|line| !found.iter().any(|f| f == *line))
                .map(|line| format!("- {line}")),
        )
        .collect();
    assert!(
        changed.is_empty(),
        "tests/run/model_gaps.txt (stdlib/ in model_gaps_stdlib.txt) is not what the model does:\n{}",
        changed.join("\n")
    );
}

#[test]
fn nested_labeled_loop_break_outer() {
    let text = r"module Main exposing (main)

import Host
import Platform
main : Unit ->{Host.Console} Unit
let main () =
  let result =
    'outer : loop {
      let mut i = 0
      'inner : loop {
        i = i + 1
        if i == 3 then break 'outer 42
      }
    }
  Platform.stdout_line (show result)
";
    let modules = run::compile_source(text).expect("source checks");
    let main = run::main_of(&modules).expect("main");
    let program = run::program(&modules);
    assert_eq!(run::check(&modules, &program), Vec::<String>::new());
    let ran = run::run_main(&program, &main, 100_000);
    assert_eq!(ran.stdout, "42\n", "{:?}", ran.outcome);
}

#[test]
fn nested_labeled_loop_continue_outer() {
    let text = r"module Main exposing (main)

import Host
import Platform
main : Unit ->{Host.Console} Unit
let main () =
  let mut outer_count = 0
  let mut inner_count = 0
  'outer : while outer_count < 3 do {
    outer_count = outer_count + 1
    'inner : loop {
      inner_count = inner_count + 1
      continue 'outer
    }
  }
  Platform.stdout_line (show outer_count)
  Platform.stdout_line (show inner_count)
";
    let modules = run::compile_source(text).expect("source checks");
    let main = run::main_of(&modules).expect("main");
    let program = run::program(&modules);
    assert_eq!(run::check(&modules, &program), Vec::<String>::new());
    let ran = run::run_main(&program, &main, 100_000);
    assert_eq!(ran.stdout, "3\n3\n", "{:?}", ran.outcome);
}

#[test]
fn three_level_nested_labeled_loop_break_ancestor() {
    let text = r"module Main exposing (main)

import Host
import Platform
main : Unit ->{Host.Console} Unit
let main () =
  let mut trace = 0
  let result =
    'outer : loop {
      'middle : loop {
        'inner : loop {
          trace = trace + 1
          break 'outer 99
        }
      }
    }
  Platform.stdout_line (show result)
  Platform.stdout_line (show trace)
";
    let modules = run::compile_source(text).expect("source checks");
    let main = run::main_of(&modules).expect("main");
    let program = run::program(&modules);
    assert_eq!(run::check(&modules, &program), Vec::<String>::new());
    let ran = run::run_main(&program, &main, 100_000);
    assert_eq!(ran.stdout, "99\n1\n", "{:?}", ran.outcome);
}

#[test]
fn nested_labeled_loop_break_across_try() {
    let text = r"module Main exposing (main)

import Host
import Platform
type error Missing = Missing

main : Unit ->{Host.Console} Unit
let main () =
  let result =
    'outer : loop {
      'inner : loop {
        try break 'outer 123 with
        | Missing -> ()
      }
    }
  Platform.stdout_line (show result)
";
    let modules = run::compile_source(text).expect("source checks");
    let main = run::main_of(&modules).expect("main");
    let program = run::program(&modules);
    assert_eq!(run::check(&modules, &program), Vec::<String>::new());
    let ran = run::run_main(&program, &main, 100_000);
    assert_eq!(ran.stdout, "123\n", "{:?}", ran.outcome);
}

#[test]
fn nested_labeled_loops_support_distinct_types_for_and_try() {
    let text = r#"module Main exposing (main)

import Host
import Platform
type error Missing = Missing

main : Unit ->{Host.Console} Unit
let main () =
  let answer =
    'outer : loop {
      let n =
        'inner : loop {
          if false then break 'outer "early"
          break 'inner 21
        }
      let mut total = 0
      'items : for x <- [1, 2, 3, 4] do {
        if x == 3 then break 'items
        total = total + x
      }
      try
        'guarded : loop {
          if n + total == 24 then break 'outer "ok"
          break 'guarded
        }
      with
      | Missing -> ()
      break 'outer "fallback"
    }
  Platform.stdout_line answer
"#;
    let modules = run::compile_source(text).expect("source checks");
    let main = run::main_of(&modules).expect("main");
    let program = run::program(&modules);
    let errors = run::check(&modules, &program);
    assert!(
        errors.is_empty(),
        "model rejects translated program: {errors:?}"
    );
    let ran = run::run_main(&program, &main, 100_000);
    assert_eq!(ran.stdout, "ok\n", "{:?}", ran.outcome);
}

#[test]
fn long_stdlib_config_block_translates_and_checks_on_test_stack() {
    let file = root().join("stdlib/effect/config.fl");
    let handle = thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(move || {
            let modules = run::compile(&file).expect("config.fl compiles");
            let program = run::program(&modules);
            let errors = run::check(&modules, &program);
            assert!(errors.is_empty(), "{errors:?}");
        })
        .expect("spawn test thread");
    handle.join().expect("test thread must not overflow stack");
}
