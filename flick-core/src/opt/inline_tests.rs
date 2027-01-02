//! Inlining across modules: the small functions of std and core, and the
//! queries of the plugin of std, whose text their methods build.

use super::eval_primitives_tests::emit_js_with_reviewed_primitives;
use super::tests::release;
use flick_backend_support::opt::eval::EvalConfig;

#[test]
fn a_small_function_of_another_module_is_inlined() {
    let js = release(
        "module App exposing (pick, empty)\n\n\
         import Int\nimport List\n\npick : Int\nlet pick = Int.min 3 5\n\n\
         empty : List Int -> Bool\nlet empty xs = List.is_empty xs\n",
    );
    // the bodies of `Int.min` and `List.is_empty`, which name only what
    // their modules export
    assert!(js.contains("export const pick = 3;"), "{js}");
    assert!(
        js.contains("export const empty = (xs) => $m_List$Core.length(xs) === 0;"),
        "{js}"
    );
}

/// A query of the plugin of std: its text, cast as the types of its
/// captures say, is one literal, and its typing function is gone.
#[test]
fn a_query_of_std_folds_into_one_text() {
    let js = release(
        "module App exposing (named)\n\n\
         import Sql exposing (Pg)\n\n\
         sql table Users \"users\" {\n  id : bigint primary key generated always as BigInt\n  name : text not null as String\n}\n\n\
         named : Option String -> Sql.Template Pg Sql.ReadOnly {} { id : BigInt }\n\
         let named tag = sql {\n  from u in Users\n  where is_null $tag || u.name == $tag\n  limit 5\n  select { id = u.id }\n}\n",
    );
    let text = "SELECT \\\"u\\\".\\\"id\\\" AS \\\"id\\\" FROM \\\"users\\\" AS \\\"u\\\" WHERE ((CAST($1 AS text) IS NULL) OR (\\\"u\\\".\\\"name\\\" = CAST($2 AS text))) LIMIT $3";
    assert!(js.contains(&format!("text: \"{text}\"")), "{js}");
    assert!(!js.contains("Derive.query"), "{js}");
    assert!(!js.contains("cast_open"), "{js}");
}

const CHAIN: &str = "module App exposing (chain, kept, passed)\n\n\
import Option\n\nchain : Option Int -> Int\n\
let chain value =\n  \
value\n  |> Option.filter (fun x -> x > 0)\n  |> Option.map (fun x -> x * 2)\n  |> Option.with_default 0\n\n\
kept : Option Int -> Option Int\nlet kept value = Option.map (fun x -> x + 1) value\n\n\
passed : (Int -> Int) -> Option Int -> Option Int\nlet passed f value = Option.map f value\n";

/// A chain of combinators over an option, each given a function written
/// where it is passed: no function is made, and no option between them.
#[test]
fn a_value_built_only_to_be_taken_apart_is_not_built() {
    let js = release(CHAIN);
    let chain = js.split("export const chain").nth(1).expect("chain");
    let chain = chain
        .split("export const kept")
        .next()
        .expect("what follows");
    // two tests and a product: nothing is called, made or allocated
    assert!(
        !chain.contains("$m_Option") && !chain.contains("some("),
        "{js}"
    );
    assert_eq!(chain.matches("=>").count(), 1, "{js}");
    assert!(
        chain.contains("return Math.imul(x$i1, 2);") && chain.contains("return 0;"),
        "{js}"
    );
}

/// A combinator given a function written there is the `match` it is; one
/// given a function it does not know stays a call, as inlining it would
/// spare nothing.
#[test]
fn a_combinator_is_inlined_only_where_that_spares_an_object() {
    let js = release(CHAIN);
    let kept = js.split("export const kept").nth(1).expect("kept");
    let (kept, passed) = kept.split_once("export const passed").expect("passed");
    assert!(!kept.contains("$m_Option.map"), "{js}");
    assert!(passed.contains("$m_Option.map"), "{js}");
}

/// An arm that names the value taken apart reads it by the name it has.
#[test]
fn an_arm_gives_no_second_name_to_what_is_taken_apart() {
    let js = release(
        "module App exposing (fizzbuzz)\n\n\
         fizzbuzz : Int -> String\nlet fizzbuzz n =\n  match n with\n  \
         | n when n % 15 == 0 -> \"FizzBuzz\"\n  | n when n % 3 == 0 -> \"Fizz\"\n  | n -> show n\n",
    );
    assert!(js.contains("if ((n % 15 | 0) === 0) {"), "{js}");
    assert!(js.contains("if ((n % 3 | 0) === 0) {"), "{js}");
    assert!(!js.contains("n$") && !js.contains("  const "), "{js}");
}

/// A callback of a library function runs where it is called: no closure is
/// made for it, and none goes through the runtime.
#[test]
fn a_callback_lands_inside_the_loop_or_branch_that_calls_it() {
    let folded = "sum : List (Option Int) -> Int\nlet sum xs = Option.reduce_compact 0 (+) xs\n";
    let matched = "pick : Option Int -> Int\n\
        let pick x = Option.match_ { onNone = fun () -> 1; onSome = (_ % 3) } x\n";
    for (body, callee) in [(folded, "reduce_compact"), (matched, "match_")] {
        let text = format!("module App exposing (..)\n\nimport Option\n\n{body}");
        let js = emit_js_with_reviewed_primitives(&text, &EvalConfig::default()).0;
        assert!(!js.contains(callee), "{js}");
        assert!(!js.contains("runIn"), "{js}");
    }
}

#[test]
fn optimize_none_keeps_the_body_while_siblings_are_folded() {
    use super::tests::{builtin_arity, builtin_generic};
    use crate::ir::inline_tests::GOALS;
    use crate::ir::tests::lower_text;
    use flick_ir::{ExprKind, ItemKind, Lit, Module};

    fn function<'a>(module: &'a Module, target: &str) -> &'a flick_ir::Expr {
        module
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Value { name, body, .. } if name == target => Some(body),
                _ => None,
            })
            .expect("function")
    }

    let original = lower_text("App", GOALS).expect("lowered");
    let mut optimized = original.clone();
    super::optimize(&mut optimized, &|_| true, &builtin_generic, &builtin_arity);
    assert_eq!(function(&original, "trace"), function(&optimized, "trace"));
    for name in ["fast", "compact", "plain"] {
        let has_six = |module: &Module| {
            function(module, name)
                .any_node(&mut |node| matches!(node.kind, ExprKind::Lit(Lit::Int(6))))
        };
        assert!(!has_six(&original), "{name}");
        assert!(has_six(&optimized), "{name}");
    }
}

/// An overwritten local and a foldable expression make distinct optional
/// rewrites visible in the IR even though neither changes the result.
#[test]
fn optimize_none_preserves_overwritten_stores_and_arithmetic() {
    use super::tests::{builtin_arity, builtin_generic};
    use crate::ir::tests::lower_text;
    use flick_ir::{Arith, BinOp, ExprKind, ItemKind, Lit, Num, Stmt};

    let source = "module App exposing (store)

@optimize(none)
store : Int -> Int
let store n =
  let mut v = n
  v = 1
  v = 2
  v + (3 * 4)
";
    let mut module = lower_text("App", source).expect("lowered");
    super::optimize(&mut module, &|_| true, &builtin_generic, &builtin_arity);
    let ItemKind::Value { body, .. } = &module.items[0].kind else {
        panic!("expected store");
    };
    let ExprKind::Lambda { body, .. } = &body.kind else {
        panic!("expected function");
    };
    let ExprKind::Block(stmts, result) = &body.kind else {
        panic!("expected assignments");
    };
    let [
        Stmt::Var { name, value, .. },
        Stmt::Assign(a, first),
        Stmt::Assign(b, last),
    ] = stmts.as_slice()
    else {
        panic!("expected initialization and both writes: {stmts:?}");
    };
    assert!(matches!(value.kind, ExprKind::Local(_)));
    assert_eq!((a, b), (name, name));
    assert!(matches!(first.kind, ExprKind::Lit(Lit::Int(1))));
    assert!(matches!(last.kind, ExprKind::Lit(Lit::Int(2))));
    let ExprKind::Binary(BinOp::Arith(Arith::Add, Num::Int), read, product) = &result.kind else {
        panic!("expected addition");
    };
    assert!(matches!(&read.kind, ExprKind::Var(v) if v == name));
    let ExprKind::Binary(BinOp::Arith(Arith::Mul, Num::Int), lhs, rhs) = &product.kind else {
        panic!("expected multiplication");
    };
    assert!(matches!(lhs.kind, ExprKind::Lit(Lit::Int(3))));
    assert!(matches!(rhs.kind, ExprKind::Lit(Lit::Int(4))));
}
