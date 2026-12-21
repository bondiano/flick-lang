//! Scalar unboxed Go representation tests for `codegen::go`.

use std::fmt::Write as _;

use super::super::specialize_tests::{build_go_program, find_go_file};
use super::app;

#[test]
fn a_scalar_stays_in_its_go_type_through_a_choice_and_a_test() {
    let go = app(
        "module App exposing (main)\n\nimport Host\nimport Platform\n\n\
         spread : Int -> Int -> String -> Int\n\
         let spread a b word =\n  \
         let wide = if a > b && not (word < \"m\") then a - b else b - a\n  \
         let mark =\n    match word with\n    | \"none\" -> 0\n    | _ -> 1\n  \
         wide * 2 + mark\n\n\
         main : Unit ->{Host.Console; AppError} Unit\n\
         let main () = Platform.stdout_line (show (spread 5 2 \"word\"))\n",
    );
    // the result of an `if` and of a `match` whose branches are numbers is a number
    assert!(
        go.contains("var t1 int32\n") && go.contains("var t2 int32\n"),
        "{go}"
    );
    assert!(
        go.contains("var l_wide int32 = t1") && go.contains("var l_mark int32 = t2"),
        "{go}"
    );
    // a condition Go holds as a `bool` is tested as it is, ASCII-literal
    // string comparisons use Go's native order directly, and a literal in a
    // pattern is compared as Go compares
    assert!(
        go.contains("if ((l_a > l_b) && !(l_word < \"m\")) {"),
        "{go}"
    );
    assert!(go.contains("if (l_word == \"none\") {"), "{go}");
    for call in [
        "flickrt.Bool(",
        "flickrt.Not(",
        "flickrt.Same(",
        "flickrt.Lt(",
    ] {
        assert!(!go.contains(call), "{call} in {go}");
    }
}

const TYPED: &str = "module App exposing (main)\n\nimport List\nimport Host\nimport Platform\n\n\
fib : Int -> Int\nlet rec fib n = if n < 2 then n else fib (n - 1) + fib (n - 2)\n\n\
first : a -> b -> a\nlet first x _ = x\n\n\
shout : Int -> List String -> Int\n\
let shout n words = n + List.length (List.map (fun word -> word ++ \"!\") words)\n\n\
tick : Int ->{Host.Console} Int\nlet tick n =\n  Platform.stdout_line \"tick\"\n  n + 1\n\n\
main : Unit ->{Host.Console; AppError} Unit\n\
let main () =\n  \
let folded = List.fold_left first 0 [fib 5, shout 1 [\"a\"]]\n  \
Platform.stdout_line (show (tick folded))\n";

#[test]
fn a_function_takes_and_returns_numbers_in_their_go_type() {
    let go = app(TYPED);
    // a number is passed and returned as it is: no value is made for a call
    assert!(
        go.contains("func F_App__fib(fb *flickrt.Fiber, l_n int32) int32 {"),
        "{go}"
    );
    assert!(
        go.contains("F_App__fib(fb, flickrt.SubInt(l_n, int32(1))),"),
        "{go}"
    );
    assert!(!go.contains("flickrt.AsInt(F_App__fib("), "{go}");
    // so is one of a function that runs effects
    assert!(
        go.contains("func F_App__tick(fb *flickrt.Fiber, l_n int32) int32 {"),
        "{go}"
    );
    // a function of values is still a value as it is
    assert!(go.contains("flickrt.Fn2(F_App__first)"), "{go}");
}

#[test]
fn a_function_inside_a_function_of_a_go_type_returns_its_own_values() {
    let go = app(TYPED);
    // `shout` returns an `int32`; the function it passes on returns a text,
    // and is not made to return a number
    assert!(
        go.contains("func F_App__shout(fb *flickrt.Fiber, l_n int32, l_words []string) int32 {"),
        "{go}"
    );
    assert!(
        go.contains("return flickrt.ConcatString(l_word, \"!\")"),
        "{go}"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn left_nested_operator_chains_grow_linearly_in_go_output() {
    let float_chain = |n: usize| {
        let mut expr = String::from("x0");
        for i in 1..n {
            let _ = write!(expr, " + {i}.0");
        }
        format!(
            "module App exposing (main)\nimport Host\nimport Platform\n\
             run : Float -> Float\nlet run x0 = {expr}\n\
             main : Unit ->{{Host.Console}} Unit\nlet main () = Platform.stdout_line (show (run 1.0))\n"
        )
    };
    let small = app(&float_chain(200));
    let large = app(&float_chain(400));
    // Linear growth: doubling the chain length must stay well below 2.5x bytes
    // (quadratic indentation grew ~4x, reaching 240 KB at 400 terms and 24 MB at 4000).
    assert!(
        large.len() < 30_000 && large.len() * 2 < small.len() * 5,
        "float chain grew super-linearly: n=200 -> {} bytes, n=400 -> {} bytes",
        small.len(),
        large.len()
    );

    let str_chain = |n: usize| {
        let terms: Vec<String> = (0..n).map(|i| format!("\"{}\"", i % 10)).collect();
        format!(
            "module App exposing (main)\nimport Host\nimport Platform\n\
             main : Unit ->{{Host.Console}} Unit\nlet main () = Platform.stdout_line ({})\n",
            terms.join(" ++ ")
        )
    };
    let s_small = app(&str_chain(60));
    let s_large = app(&str_chain(120));
    assert!(
        s_large.len() < 20_000 && s_large.len() * 2 < s_small.len() * 5,
        "right-nested string concat chain grew super-linearly: n=60 -> {} bytes, n=120 -> {} bytes",
        s_small.len(),
        s_large.len()
    );

    let release_app = |src: &str| {
        let (arts, diags) = build_go_program(src, true);
        assert!(diags.is_empty(), "{diags:?}");
        find_go_file(&arts, "m_App_Main.go").to_owned()
    };

    let release_float = |n: usize| {
        let mut src = String::from(
            "module App.Main exposing (main)\nimport Host\nimport Platform\n\
             run : Float -> Float\nlet run x0 =\n",
        );
        for i in 1..n {
            let _ = writeln!(src, "  let x{i} = x{} + {i}.0", i - 1);
        }
        let _ = writeln!(src, "  x{}", n - 1);
        src.push_str(
            "main : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show (run 1.0))\n",
        );
        release_app(&src)
    };
    let float_500 = release_float(500);
    let float_1000 = release_float(1000);
    // Previously 1,538,571 bytes at n=1000 (#2382); accumulator layout stays ~45 KB.
    assert!(
        float_1000.len() < 80_000 && float_1000.len() * 2 < float_500.len() * 5,
        "release float let-chain grew super-linearly: n=500 -> {} bytes, n=1000 -> {} bytes",
        float_500.len(),
        float_1000.len()
    );

    let release_str = |n: usize| {
        let mut src = String::from(
            "module App.Main exposing (main)\nimport Host\nimport Platform\n\
             run : String -> String\nlet run x0 =\n",
        );
        for i in 1..n {
            let _ = writeln!(src, "  let x{i} = x{} ++ \"{}\"", i - 1, i % 10);
        }
        let _ = writeln!(src, "  x{}", n - 1);
        src.push_str(
            "main : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (run \"0\")\n",
        );
        release_app(&src)
    };
    let str_200 = release_str(200);
    let str_400 = release_str(400);
    assert!(
        str_400.len() < 40_000 && str_400.len() * 2 < str_200.len() * 5,
        "release string concat let-chain grew super-linearly: n=200 -> {} bytes, n=400 -> {} bytes",
        str_200.len(),
        str_400.len()
    );

    let release_call = |n: usize| {
        let mut src = String::from(
            "module App.Main exposing (main)\nimport Host\nimport Platform\n\
             step : Float -> Float -> Float\n\
             let rec step a b = if b <= 0.0 then a else step (a + b) (b - b)\n\
             run : Float -> Float\nlet run x0 =\n",
        );
        for i in 1..n {
            let _ = writeln!(src, "  let x{i} = step x{} {i}.0", i - 1);
        }
        let _ = writeln!(src, "  x{}", n - 1);
        src.push_str(
            "main : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show (run 1.0))\n",
        );
        release_app(&src)
    };
    let call_200 = release_call(200);
    let call_400 = release_call(400);
    assert!(
        call_400.len() < 50_000 && call_400.len() * 2 < call_200.len() * 5,
        "release nested call let-chain grew super-linearly: n=200 -> {} bytes, n=400 -> {} bytes",
        call_200.len(),
        call_400.len()
    );
}
