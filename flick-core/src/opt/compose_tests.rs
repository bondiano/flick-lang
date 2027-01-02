//! A composition costs no more than the function it stands for: in release
//! it is the same JS as the code written without it.

use super::tests::release_with;
use crate::build::builtin_modules;
use crate::codegen::{Worker, exported_worker};
use std::collections::HashMap;

use crate::ir::{Expr, ExprKind, Lit, Param, Pat, Stage};
use crate::source::{FileId, Span};

const PRELUDE: &str = "module App exposing (main)\n\nimport Int\nimport Host\nimport Platform\n\n\
    say : String ->{Host.Console} Unit\nlet say line = Platform.stdout_line line\n\n\
    step : Int -> Int\nlet step n =\n  match n with\n  | 0 -> 1\n  | k -> k * 3\n\n\
    shrink : Int -> Int\nlet shrink n =\n  match n with\n  | 1 -> 0\n  | k -> k - 1\n\n\
    big : Int -> Bool\nlet big n = n > 2\n\n\
    seen : Int ->{Host.Console} Int\nlet seen n =\n  say (show n)\n  n\n\n\
    divide : Int -> Int -> Int\nlet divide d =\n  let q = Int.unsafe_div 1 d\n  fun n -> n + q\n\n";

/// The workers of the built-in modules, as a build gives them.
fn workers() -> HashMap<(String, String), Worker> {
    let mut out = HashMap::new();
    for m in builtin_modules() {
        for (n, worker) in m
            .items
            .iter()
            .filter_map(|item| exported_worker(item, &|_| None))
        {
            out.insert((m.name.clone(), n.to_owned()), worker);
        }
    }
    out
}

/// The release JS of the prelude, `definitions` and a `main` of `body`.
fn js(definitions: &str, body: &str) -> String {
    let text = format!(
        "{PRELUDE}{definitions}main : Unit ->{{Host.Console}} Unit\nlet main () =\n{body}\n"
    );
    release_with(&text, &workers())
}

/// `composed` and `written` give the same module.
fn same(composed: (&str, &str), written: (&str, &str)) {
    let (composed, written) = (js(composed.0, composed.1), js(written.0, written.1));
    assert_eq!(composed, written);
}

#[test]
fn an_applied_composition_is_the_nested_call() {
    let call = "  say (show (shrink (step 4)))";
    same(("", "  say (show ((step >> shrink) 4))"), ("", call));
    same(("", "  say (show (4 |> (step >> shrink)))"), ("", call));
    same(("", "  say (show ((shrink << step) 4))"), ("", call));
    same(("", "  say ((step >> shrink >> show) 4)"), ("", call));
    same(
        ("", "  let h = step >> shrink\n  say (show (h 4))"),
        ("", call),
    );
}

#[test]
fn a_named_composition_is_inlined_as_a_written_function() {
    let closed_uses = "  say (show (h 4))\n  say (show (4 |> h))";
    same(
        ("h : Int -> Int\nlet h = step >> shrink\n\n", closed_uses),
        (
            "h : Int -> Int\nlet h = fun x -> shrink (step x)\n\n",
            closed_uses,
        ),
    );
    assert!(js("h : Int -> Int\nlet h = step >> shrink\n\n", closed_uses).contains("say(\"11\")"));
    let dyn_uses = "  let n = seen 4\n  say (show (h n))\n  say (show (n |> h))";
    same(
        ("h : Int -> Int\nlet h = step >> shrink\n\n", dyn_uses),
        (
            "h : Int -> Int\nlet h = fun x -> shrink (step x)\n\n",
            dyn_uses,
        ),
    );
    assert!(js("h : Int -> Int\nlet h = step >> shrink\n\n", dyn_uses).contains("shrink(step(n))"));
    // a method of a known instance is read where the composition calls it,
    // as in the function written out (with closed calls folding to literals)
    let closed_back = js(
        "back : Int -> String\nlet back = show << shrink\n\n",
        "  say (back 4)\n  say (back 5)",
    );
    assert!(
        closed_back.contains("say(\"3\")") && closed_back.contains("say(\"4\")"),
        "{closed_back}"
    );
    let dyn_back = "  let n = seen 4\n  say (back n)\n  say (back (n + 1))";
    let back = js(
        "back : Int -> String\nlet back = show << shrink\n\n",
        dyn_back,
    );
    assert!(
        back.contains("const back = ($x) => $m_Instances.$i_Show_Int.show(shrink($x));"),
        "{back}"
    );
}

#[test]
fn partial_applications_complete_where_the_composition_calls_them() {
    let call = "  say (show (List.filter big (List.map step [1, 2, 3])))";
    same(
        (
            "",
            "  say (show ((List.map step >> List.filter big) [1, 2, 3]))",
        ),
        ("", call),
    );
    let uses = "  say (show (ks [1, 2, 3]))";
    same(
        (
            "ks : List Int -> List Int\nlet ks = List.map step >> List.filter big\n\n",
            uses,
        ),
        (
            "ks : List Int -> List Int\nlet ks = fun xs -> List.filter big (List.map step xs)\n\n",
            uses,
        ),
    );
    assert!(js("", call).contains("filter_pure$2(big, $m_List.map_pure$2(step, [1, 2, 3]))"));
}

#[test]
fn an_effectful_composition_runs_its_calls_in_place() {
    same(
        ("", "  say (show ((seen >> step >> seen) 3))"),
        ("", "  say (show (seen (step (seen 3))))"),
    );
}

#[test]
fn an_operand_that_runs_code_is_evaluated_once_before() {
    // `divide 0` throws as soon as it has its argument: it stays first
    same(
        ("", "  say (show ((divide 0 >> shrink) 4))"),
        ("", "  let f = divide 0\n  say (show (shrink (f 4)))"),
    );
}

#[test]
fn a_pipe_into_a_call_is_the_call() {
    let piped = js("", "  say (show ([1, 2, 3] |> List.map step))");
    assert!(
        piped.contains("$m_List.map_pure$2(step, [1, 2, 3])"),
        "{piped}"
    );
}

/// `Within(outer, (fun x -> acquire (acquire x)) "a")`: both calls acquire
/// into `outer`. Code generation gives the owner to the first call it
/// meets, so the call keeps its shape; without an owner it is reduced.
#[test]
fn a_call_that_acquires_into_an_owner_keeps_its_shape() {
    let span = Span::new(FileId::default(), 0, 1);
    let e = |kind| Expr::new(kind, span);
    let call = |func: Expr, arg: Expr| {
        e(ExprKind::App {
            func: Box::new(func),
            arg: Box::new(arg),
            stage: Stage::Runtime,
            arg_first: false,
        })
    };
    let acquire = || {
        e(ExprKind::Global {
            module: "App".to_owned(),
            name: "acquire".to_owned(),
            type_args: Vec::new(),
        })
    };
    let x = e(ExprKind::Local("x".to_owned()));
    let lambda = e(ExprKind::Lambda {
        params: vec![Param {
            pat: Pat::Bind("x".to_owned()),
            stage: Stage::Runtime,
            ty: None,
            binder_types: Vec::new(),
        }],
        body: Box::new(call(acquire(), call(acquire(), x))),
    });
    let applied = call(lambda, e(ExprKind::Lit(Lit::String("a".to_owned()))));
    let mut owned = e(ExprKind::Within(
        "outer".to_owned(),
        Box::new(applied.clone()),
    ));
    let before = owned.clone();
    super::simplify(&mut owned);
    assert_eq!(owned, before);
    let mut free = applied;
    super::simplify(&mut free);
    let nested = call(
        acquire(),
        call(acquire(), e(ExprKind::Lit(Lit::String("a".to_owned())))),
    );
    assert_eq!(free, nested);
}

/// A value that is a known function given fewer arguments than it takes,
/// each a value or a function written there, is the function it stands
/// for: inlined and folded where it is called. Only the name of its
/// parameter, which the source does not write, differs.
#[test]
fn a_partially_applied_value_is_the_function_it_stands_for() {
    let same_but = |short: &str, long: &str, param: &str, uses: &str| {
        assert_eq!(js(short, uses).replace("$eta0", param), js(long, uses));
    };
    same_but(
        "count : Option Int -> Int\nlet count = Option.with_default 0\n\n",
        "count : Option Int -> Int\nlet count o = Option.with_default 0 o\n\n",
        "o",
        "  say (show (count (Some (seen 12))))\n  say (show (count None))",
    );
    same_but(
        "adults : List Int -> List Int\nlet adults = List.filter (>= 18)\n\n",
        "adults : List Int -> List Int\nlet adults xs = List.filter (>= 18) xs\n\n",
        "xs",
        "  say (show (adults [seen 12, 30]))",
    );
}
