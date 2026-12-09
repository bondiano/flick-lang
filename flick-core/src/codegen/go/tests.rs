use std::collections::{BTreeMap, HashSet};
use std::env::consts::EXE_SUFFIX;
use std::fmt::Write as _;
use std::path::Path;
use std::process::{self, Command};

use super::{Input, Output, RUNTIME, go};
use crate::build::builtin_modules;
use crate::build::go::{bindings, unsupported};
use crate::codegen::Known;
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::ir::tests::lower_text;
use crate::ir::{ItemKind, Module, lang_items};
use crate::syntax::when;
use crate::types::builtins;

/// Execute an emitted Go module in its directory. An explicit output name
/// keeps Go from naming a standalone executable after the module `flick.app`,
/// which macOS treats as an application bundle.
pub(super) fn run_fixture(dir: &Path, env: &[(&str, &str)]) -> process::Output {
    let name = format!("flick-fixture{EXE_SUFFIX}");
    let build = Command::new("go")
        .current_dir(dir)
        .envs(env.iter().copied())
        .args(["build", "-o", &name, "."])
        .output()
        .expect("build Go fixture");
    assert!(
        build.status.success(),
        "go build failed:\n{}\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr),
    );
    Command::new(dir.join(name))
        .current_dir(dir)
        .envs(env.iter().copied())
        .output()
        .expect("run Go fixture")
}

/// The Go program of `text` with the built-in modules.
pub(super) fn build(text: &str) -> Output {
    let ir = lower_text("App", text).expect("lowers");
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    go(&Input {
        own: &[&ir],
        builtins: &builtins,
        entry: &ir.name,
        suites: &[],
        test: false,
        paths: &BTreeMap::new(),
        lines: &[],
        sources: &[],
        foreign: &BTreeMap::new(),
        bindings: bindings(),
        lang: &Known::of(&lang_items()),
    })
}

/// The target diagnostics of `text` with the built-in modules.
fn compile(text: &str) -> Vec<Diagnostic> {
    build(text)
        .diagnostics
        .into_iter()
        .map(unsupported)
        .collect()
}

/// The Go file of the module `App` of `text`.
pub(super) fn app(text: &str) -> String {
    let out = build(text);
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    out.files
        .into_iter()
        .find_map(|(name, go)| name.ends_with("m_App.go").then_some(go))
        .expect("the file of App")
}

#[test]
fn a_dictionary_built_from_others_is_built_once() {
    let go = app(
        "module App exposing (main)\n\nimport Host\nimport Platform\n\n\
         less : Ord a => a -> a -> Bool\nlet less x y = compare x y == LT\n\n\
         below : Option Int -> Bool\nlet below o = less o (Some 5)\n\n\
         both : Option Int -> Bool\nlet both o = below o && less None o\n\n\
         main : Unit ->{Host.Console; AppError} Unit\n\
         let main () = Platform.stdout_line (show (both (Some 1)))\n",
    );
    // `Ord (Option Int)`, given in two functions, is one package variable
    // built on first use; neither function builds it
    let made = "= flickrt.Lazy(func() flickrt.Value { return I_Instances__Ord";
    assert_eq!(go.matches(made).count(), 1, "{go}");
    // set in `init`: a variable whose own value named an instance that names it is a cycle to Go
    assert!(
        go.contains("var K_App__0 func() flickrt.Value\n\nfunc init() { K_App__0 = "),
        "{go}"
    );
    assert_eq!(
        go.matches("I_Instances__Ord_x20__x28_Option").count(),
        1,
        "{go}"
    );
}

#[test]
fn a_dictionary_whose_method_is_computed_is_built_where_it_is_needed() {
    let go = app(
        "module App exposing (main)\n\nimport Host\nimport Platform\n\n\
         class Named a =\n  named : a -> String\n\n\
         instance Show a => Named (Option a) =\n  \
         let named =\n    let prefix = show 1\n    fun _ -> prefix\n\n\
         main : Unit ->{Host.Console; AppError} Unit\n\
         let main () = Platform.stdout_line (named (Some 2))\n",
    );
    // `prefix` is computed when the dictionary is built, by code that may
    // read what the fiber carries: built once it would keep the first answer
    assert!(!go.contains("flickrt.Lazy("), "{go}");
    assert!(
        go.contains("I_App__Named_x20__x28_Option_x20_a_x29_(fb, I_Instances__Show_x20_Int)"),
        "{go}"
    );
}

const SUM: &str = "module App exposing (main, sum)\n\nimport Host\nimport Platform\n\n\
sum : Int -> Int\nlet sum n =\n  let mut acc = 0\n  let mut i = n\n  \
while i > 0 do\n    acc = acc + i\n    i = i - 1\n  acc\n\n\
main : Unit ->{Host.Console; AppError} Unit\nlet main () = Platform.stdout_line (show (sum 3))\n";

#[test]
fn a_while_nothing_leaves_is_a_plain_loop_over_variables_of_their_go_type() {
    let go = app(SUM);
    // boxed variables allocate on every assignment, and flags are tested on every turn
    assert!(go.contains("var l_acc int32 = int32(0)"), "{go}");
    assert!(go.contains("var l_i int32 = l_n"), "{go}");
    assert!(
        !go.contains("_x24_loop") && !go.contains("flickrt.Same"),
        "{go}"
    );
}

const ONCE: &str = "module App exposing (main)\n\nimport Host\nimport Platform\nimport BigInt\n\n\
type Mark = Low | High (Int -> Int)\n\n\
scale : BigInt -> BigInt\nlet scale n =\n  match n with\n  | 0n -> 10n\n  | _ -> n * 10n\n\n\
pick : Bool -> Mark\nlet pick high = if high then High (_ + 1) else Low\n\n\
label : Mark -> String\nlet label mark =\n  match mark with\n  | Low -> \"low\"\n  | High _ -> \"high\"\n\n\
missing : Bool -> a -> Option a\nlet missing ok x = if ok then Some x else None\n\n\
main : Unit ->{Host.Console; AppError} Unit\n\
let main () = Platform.stdout_line (label (pick false) ++ show (missing false 1) ++ BigInt.to_string (scale 2n))\n";

#[test]
fn a_bigint_literal_and_a_builtin_nullary_constructor_are_made_once() {
    let go = app(ONCE);
    // `10n` twice is one variable, and with `0n` in the pattern and `2n` three
    assert_eq!(go.matches("flickrt.BigLit(\"10\")").count(), 1, "{go}");
    assert_eq!(go.matches("flickrt.BigLit(").count(), 3, "{go}");
    // built-in `None` is made once via `flickrt.Nullary`; program `Low` is a zero-size type
    assert_eq!(go.matches("flickrt.Nullary(\"None\")").count(), 1, "{go}");
    assert!(!go.contains("flickrt.Nullary(\"Low#"), "{go}");
    assert!(go.contains("flickrt.Value(T_App__Low{})"), "{go}");
    // each is made by a package variable, not where the code runs
    let made = |line: &&str| line.contains("flickrt.BigLit(") || line.contains("flickrt.Nullary(");
    for line in go.lines().filter(made) {
        assert!(line.starts_with("var K_App__"), "{line}");
    }
}

#[test]
fn the_labels_of_a_record_literal_are_placed_once() {
    let go = app(
        "module App exposing (main)\n\nimport Host\nimport Platform\n\n\
         pair_rev : a -> a -> { x : a; y : a }\nlet pair_rev a b = { y = a; x = b }\n\n\
         swap : { x : a; y : a } -> { x : a; y : a }\nlet swap p = { x = p.y; y = p.x }\n\n\
         replace_y : a -> { x : a; y : a } -> { x : a; y : a }\nlet replace_y v p = { ...p; y = v }\n\n\
         main : Unit ->{Host.Console; AppError} Unit\n\
         let main () = Platform.stdout_line (show (replace_y 3 (swap (pair_rev 1 2))).x)\n",
    );
    // Polymorphic records stay erased; two literals of the same labels in opposite
    // written orders share one canonical ShapeOf.
    assert_eq!(
        go.matches("flickrt.ShapeOf(\"x\", \"y\")").count(),
        1,
        "{go}"
    );
    assert_eq!(go.matches("flickrt.Shaped(K_App__").count(), 3, "{go}");
    assert!(!go.contains("flickrt.Rec("), "{go}");
    // The spread's singleton operand also interns its shape at package scope.
    assert_eq!(go.matches("flickrt.ShapeOf(\"y\")").count(), 1, "{go}");
    let shape = go
        .lines()
        .find(|line| line.starts_with("var ") && line.contains("flickrt.ShapeOf(\"y\")"))
        .and_then(|line| line.split_whitespace().nth(1))
        .expect("the replacement shape is a package variable");
    assert!(
        go.contains(&format!(
            "flickrt.RecordOverlay(l_p, flickrt.Shaped({shape}, l_v))"
        )),
        "{go}"
    );
    assert!(!go.contains("flickrt.With("), "{go}");
    assert!(!go.contains("flickrt.Update("), "{go}");
}

#[test]
fn a_function_of_two_arguments_is_given_both_at_once() {
    let go = app(
        "module App exposing (main)\n\nimport Host\nimport Platform\n\n\
         add : Int -> Int -> Int\nlet add a b = a + b\n\n\
         twice : (Int -> Int -> Int) -> Int -> Int\nlet twice f x = f x x\n\n\
         main : Unit ->{Host.Console; AppError} Unit\n\
         let main () = Platform.stdout_line (show (twice add 1 + twice (fun a b -> a * b) 2))\n",
    );
    // a function of numbers given as a value is one Go function that takes
    // both values, a lambda is one too, and a call through a value gives
    // both arguments: no function is made per argument
    assert!(
        go.contains("return F_App__add(fb, flickrt.AsInt(t1), flickrt.AsInt(t2))"),
        "{go}"
    );
    assert!(
        go.contains("flickrt.Fn2(func(fb *flickrt.Fiber, l_a, l_b flickrt.Value) flickrt.Value"),
        "{go}"
    );
    assert!(go.contains("flickrt.Apply2(fb, l_f, l_x, l_x)"), "{go}");
    assert!(!go.contains("flickrt.Fn(func"), "{go}");
}

#[test]
fn an_argument_that_runs_code_is_not_given_with_the_one_before_it() {
    let go = app(
        "module App exposing (main)\n\nimport Host\nimport Platform\n\n\
         next : Int -> Int\nlet next n = n + 1\n\n\
         twice : (Int -> Int -> Int) -> Int -> Int\nlet twice f x = f x (next x)\n\n\
         main : Unit ->{Host.Console; AppError} Unit\n\
         let main () = Platform.stdout_line (show (twice (fun a b -> a * b) 2))\n",
    );
    // `f x` may fail before `next x` runs, as it does on JavaScript
    assert!(
        go.contains("flickrt.Apply(fb, flickrt.Apply(fb, l_f, l_x), F_App__next(fb, l_x))"),
        "{go}"
    );
}

#[test]
fn a_function_of_more_stages_than_a_word_has_bits_compiles() {
    let names: Vec<String> = (0..65).map(|i| format!("a{i}")).collect();
    let out = build(&format!(
        "module App exposing (main)\n\nimport List\nimport Host\nimport Platform\n\nmain : Unit ->{{Host.Console; AppError}} Unit\nlet main () =\n  \
         let wide = fun {} -> 0\n  Platform.stdout_line (show (List.length [wide]))\n",
        names.join(" ")
    ));
    assert!(!out.files.is_empty(), "{:?}", out.diagnostics);
}

#[test]
fn a_loop_with_an_exit_keeps_the_flags_of_its_exits() {
    let go = app(&SUM.replace(
        "    i = i - 1\n",
        "    i = i - 1\n    if acc > 100 then break\n",
    ));
    assert!(go.contains("_x24_loop"), "{go}");
    assert!(go.contains("var l_acc int32 = int32(0)"), "{go}");
}

#[test]
fn only_a_program_that_names_zones_embeds_the_zone_database() {
    let main_go = |body: &str| {
        let text = format!(
            "module App exposing (main)\n\nimport DateTime\nimport Host\nimport Platform\nmain : Unit ->{{Host.Clock, Host.Console}} Unit\nlet main () = {body}\n"
        );
        let output = build(&text);
        assert_eq!(output.diagnostics, []);
        let (_, main) = output
            .files
            .into_iter()
            .find(|(path, _)| path == "main.go")
            .expect("main.go");
        main.contains("import _ \"time/tzdata\"") && main.contains("flickrt.UseZones()")
    };
    assert!(main_go(
        "Platform.stdout_line (show (Result.is_ok (DateTime.zone_make_named \"Europe/Paris\")))"
    ));
    assert!(!main_go(
        "Platform.stdout_line (DateTime.format_iso (DateTime.add DateTime.Day 1 (DateTime.now ())))"
    ));
}

#[test]
fn only_a_program_that_reaches_an_optional_package_imports_it() {
    let packages = |body: &str| {
        let text = format!(
            "module App exposing (main)\n\nimport Database\nimport Host\nimport Http.ClientRequest\nimport Http.Middleware\nimport Http.ServerRequest\nimport Http.ServerResponse\nimport Platform\nmain : Unit ->{{Host.Console}} Unit\nlet main () = {body}\n"
        );
        let output = build(&text);
        assert_eq!(output.diagnostics, []);
        let main = &output
            .files
            .iter()
            .find(|(path, _)| path == "main.go")
            .expect("main.go")
            .1;
        for package in &output.packages {
            assert!(
                main.contains(&format!("import _ \"flick.app/{package}\"")),
                "{main}"
            );
        }
        output.packages
    };
    assert_eq!(
        packages(
            "provide Database.pg (Database.config \"postgres://x\") { Platform.stdout_line \"pg\" }"
        ),
        ["flickpg"]
    );
    let compressed = |middleware: &str| {
        format!(
            "Platform.stdout_line (show (Http.ServerResponse.status (Http.Middleware.{middleware} \
             {{ algorithms = []; minSize = None; levels = [] }} \
             (fun _ -> Http.ServerResponse.text \"x\" Http.ServerResponse.defaults) \
             (Http.ServerRequest.from_client_request (Http.ClientRequest.get \"http://x/\")))))"
        )
    };
    assert_eq!(packages(&compressed("compression")), ["flickcompress"]);
    assert!(packages(&compressed("compression_web")).is_empty());
    assert!(packages("Platform.stdout_line \"plain\"").is_empty());
}

#[test]
fn optional_packages_are_the_runtime_s() {
    let mut named: Vec<&str> = super::OPTIONAL
        .iter()
        .map(|&(package, _, _)| package)
        .collect();
    let mut embedded: Vec<&str> = super::PACKAGES.iter().map(|p| p.name).collect();
    named.sort_unstable();
    embedded.sort_unstable();
    assert_eq!(named, embedded);
}

#[test]
fn a_program_s_go_mod_requires_the_modules_of_its_packages() {
    use crate::build::go::go_mod;
    assert_eq!(go_mod(&[]), "module flick.app\n\ngo 1.23\n");
    let each = super::PACKAGES.iter().map(|package| vec![package]);
    for packages in each.chain([super::PACKAGES.iter().collect()]) {
        let text = go_mod(&packages);
        let mut required: Vec<&str> = text
            .lines()
            .filter(|line| line.starts_with('\t'))
            .filter_map(|line| line.split_whitespace().next())
            .collect();
        let mut modules: Vec<&str> = packages.iter().flat_map(|p| p.modules.lines()).collect();
        required.sort_unstable();
        modules.sort_unstable();
        assert_eq!(required, modules, "{text}");
        assert!(text.starts_with("module flick.app\n\ngo "), "{text}");
    }
}

#[test]
fn what_the_target_cannot_run_yet_is_reported() {
    let errors = compile(
        "module App exposing (main)\n\nimport Host\nimport Platform\n\
         now : Unit ->{} Float\nforeign now from global \"Date.now\"\n\
         main : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show (now ()))\n",
    );
    assert_eq!(
        errors.iter().map(|error| error.code).collect::<Vec<_>>(),
        [codes::P012]
    );
    assert_eq!(errors[0].severity, Severity::Error);
    assert!(errors[0].span.is_some());
}

#[test]
fn unreachable_foreigns_do_not_reject_a_supported_entry() {
    let errors = compile(
        "module App exposing (main)\n\nimport Host\nimport Platform\n\
         now : Unit ->{} Float\nforeign now from global \"Date.now\"\n\
         main : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line \"hi\"\n",
    );
    assert_eq!(errors, []);
}

#[test]
fn a_missing_local_go_foreign_reports_a_target_diagnostic() {
    let errors = compile(
        "module App exposing (main)\n\
         wait : Float ->{Async;} Unit\nforeign wait from \"./gone.mjs\" \"wait\"\n\
         main : Unit ->{Async;} Unit\nlet main () = wait 1\n",
    );
    assert_eq!(
        errors.iter().map(|error| error.code).collect::<Vec<_>>(),
        [codes::P012]
    );
    assert_eq!(errors[0].severity, Severity::Error);
    assert!(errors[0].span.is_some());
}

/// The `[module]` and export (binding name under `[global M]`) pairs of
/// `js_only.txt`.
fn js_only_exports() -> HashSet<(String, String)> {
    let mut module = "";
    let mut out = HashSet::new();
    for line in include_str!("js_only.txt").lines().map(str::trim) {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        match line.strip_prefix('[').and_then(|l| l.strip_suffix(']')) {
            Some(section) => module = section,
            None => {
                out.insert((module.to_owned(), line.to_owned()));
            }
        }
    }
    out
}

#[test]
fn go_bindings_cover_builtins() {
    let js_only_exports = js_only_exports();
    let available_on_go = |name: &str| {
        builtins()
            .iter()
            .find(|iface| iface.module == name)
            .and_then(|iface| iface.when.as_deref())
            .is_none_or(|cond| {
                when::parse(cond)
                    .expect("valid builtin @when condition")
                    .eval(&|tag| matches!(tag, "go" | "native"))
            })
    };
    let mut missing: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for module in builtin_modules()
        .iter()
        .filter(|m| available_on_go(&m.name))
    {
        for item in &module.items {
            let ItemKind::Foreign(f) = &item.kind else {
                continue;
            };
            let (from, key, export) = match &f.binding {
                flick_ir::Binding::Module { from, name } => {
                    (from.clone(), name.clone(), name.as_str())
                }
                flick_ir::Binding::Global { name } => (
                    format!("global {}", module.name),
                    f.name.clone(),
                    name.as_str(),
                ),
                flick_ir::Binding::Inline(_) => continue,
            };
            if (bindings().lookup(&module.name, &f.name, f.binding.from(), export)).is_some()
                || js_only_exports.contains(&(from.clone(), key))
            {
                continue;
            }
            let entry = format!("{}.{} ({export})", module.name, f.name);
            missing.entry(from).or_default().push(entry);
        }
    }
    let report = missing
        .iter()
        .fold(String::new(), |mut out, (from, names)| {
            let _ = writeln!(out, "{from} ({}): {}", names.len(), names.join(", "));
            out
        });
    assert!(
        missing.is_empty(),
        "foreigns with no go binding, not in js_only.txt:\n{report}"
    );
}

/// The function, variable or constant a line of Go declares at the top
/// level or in a `var` block.
fn declared(line: &str) -> Option<&str> {
    fn ident(s: &str) -> Option<&str> {
        let end = s
            .find(|c: char| !(c.is_alphanumeric() || c == '_'))
            .unwrap_or(s.len());
        (end > 0).then(|| &s[..end])
    }
    if let Some(rest) = line.strip_prefix("func ") {
        return ident(rest);
    }
    if let Some(rest) = line
        .strip_prefix("var ")
        .or_else(|| line.strip_prefix("const "))
    {
        return ident(rest);
    }
    let rest = line.strip_prefix('\t').filter(|r| !r.starts_with('\t'))?;
    ident(rest).filter(|_| rest.contains(" = "))
}

#[test]
fn go_bindings_name_runtime_functions() {
    let defined: HashSet<&str> = RUNTIME
        .iter()
        .flat_map(|(_, text)| text.lines())
        .filter_map(declared)
        .collect();
    let mut unknown: Vec<&str> = bindings()
        .targets()
        .filter(|go| !defined.contains(go))
        .collect();
    unknown.sort_unstable();
    unknown.dedup();
    assert!(
        unknown.is_empty(),
        "bindings to no function of flickrt: {unknown:?}"
    );
}

#[path = "scalar_tests.rs"]
mod scalar_tests;

#[path = "trim_tests.rs"]
mod trim_tests;
