//! Statement, block, conditional, match, and loop lowering in JavaScript emission.

use super::{Labels, compile, compile_with, in_typescript, on_rt};
use std::process::Command;

#[test]
fn record_literals_emit_canonical_key_order_while_preserving_source_evaluation_order() {
    let pure_code = compile(
        "module App exposing (make)\n\
         make : Int -> { a : Int; z : Int }\n\
         let make n = { z = n; a = 2 }\n",
    );
    assert!(pure_code.contains("{ a: 2, z: n }"), "{pure_code}");

    let ordered_code = compile(
        "module App exposing (make)\n\
         step : Int -> Int\n\
         let step n = n + 1\n\
         make : Int -> Int -> { a : Int; z : Int }\n\
         let make n m = { z = step n; a = step m }\n",
    );
    let first_call = ordered_code
        .find("step(n)")
        .expect("first field call in source order");
    let second_call = ordered_code
        .find("step(m)")
        .expect("second field call in source order");
    assert!(first_call < second_call, "{ordered_code}");
    assert!(
        ordered_code.contains("const $t1 = step(n);")
            && ordered_code.contains("const $t2 = step(m);")
            && ordered_code.contains("{ a: $t2, z: $t1 }"),
        "{ordered_code}"
    );
}

#[test]
fn a_let_of_a_value_built_by_statements_binds_it_without_a_temporary() {
    let code = compile(
        "module App exposing (left, label, again)\n\n\
         left : List Int -> List Int\n\
         let left xs =\n\
         \x20 let ys = [for x <- xs; if x > 0 yield x]\n\
         \x20 ys\n\n\
         label : Int -> String\n\
         let label n =\n\
         \x20 let s = match n with\n\
         \x20   | 0 -> \"zero\"\n\
         \x20   | _ -> \"many\"\n\
         \x20 s ++ \"!\"\n\n\
         again : Option Int -> Int\n\
         let again v =\n\
         \x20 let v = match v with\n\
         \x20   | Some v -> v + 1\n\
         \x20   | None -> 0\n\
         \x20 v * 2\n",
    );
    assert!(
        code.contains("const ys = [];") && code.contains("ys.push(x);"),
        "{code}"
    );
    assert!(
        code.contains("let s;") && code.contains("s = \"zero\";"),
        "{code}"
    );
    // the arm's `v` and the bound `v` stay apart
    assert!(
        code.contains("let v$2;") && code.contains("v$2 = v$1 + 1"),
        "{code}"
    );
    assert!(!code.contains("$t"), "{code}");
}

#[test]
fn the_last_arm_of_a_match_falls_out_of_its_block_without_a_break() {
    let text = "module App exposing (again, sign)\n\n\
                again : Option Int -> Int\n\
                let again v =\n\
                \x20 let w = match v with\n\
                \x20   | Some x -> x + 1\n\
                \x20   | None -> 0\n\
                \x20 w * 2\n\n\
                sign : Int -> Int\n\
                let sign n =\n\
                \x20 let s = match n with\n\
                \x20   | x when x > 0 -> 1\n\
                \x20   | x when x < 0 -> -1\n\
                \x20   | _ -> 0\n\
                \x20 s + 1\n";
    for release in [false, true] {
        let code = compile_with(text, release, Labels::default()).code;
        let (again, sign) = code.split_once("export const sign").expect(&code);
        // every arm but the last leaves the block
        assert_eq!(again.matches("break $m").count(), 1, "{code}");
        assert_eq!(sign.matches("break $m").count(), 2, "{code}");
        assert!(
            again.contains("w = 0;") && sign.contains("s = 0;"),
            "{code}"
        );
    }
}

#[test]
fn discarded_conditionals_emit_statements_and_used_conditionals_keep_their_value() {
    let code = compile(
        "module App exposing (discarded, returned)\n\n\
         discarded : Bool -> Int\n\
         let discarded flag =\n\
         \x20 let mut n = 0\n\
         \x20 if flag then { n = 1 } else { n = 2 }\n\
         \x20 ignore (if flag then { n = 3; 4 } else { n = 5; 6 })\n\
         \x20 n\n\n\
         returned : Bool -> Int\n\
         let returned flag =\n\
         \x20 let mut n = 0\n\
         \x20 let chosen = if flag then { n = 1; n } else { n = 2; n }\n\
         \x20 chosen\n",
    );
    let (discarded, returned) = code.split_once("export const returned").expect(&code);
    assert_eq!(discarded.matches("if (flag) {").count(), 2, "{code}");
    for assignment in ["n = 1;", "n = 2;", "n = 3;", "n = 5;"] {
        assert!(discarded.contains(assignment), "{code}");
    }
    assert!(!discarded.contains("$t"), "{code}");
    assert!(
        returned.contains("let chosen;") && returned.contains("chosen = n;"),
        "{code}"
    );
    assert!(returned.contains("return chosen;"), "{code}");
}

#[test]
fn a_while_nothing_leaves_is_a_plain_loop_in_javascript() {
    let text = "module App exposing (sum)\n\nsum : Int -> Int\nlet sum n =\n  let mut acc = 0\n  \
                let mut i = n\n  while i > 0 do\n    acc = acc + i\n    i = i - 1\n  acc\n";
    let plain = compile(text);
    assert!(plain.contains("if (!(i > 0)) break;"), "{plain}");
    assert!(!plain.contains("$loop"), "{plain}");
    // a local variable and a loop need nothing of the runtime
    let rt = on_rt(text);
    assert!(rt.contains("let acc = 0") && !rt.contains("import"), "{rt}");
    // a statement-position exit emits direct `break;` without completion flags (#2249)
    let left = compile(&text.replace(
        "    i = i - 1\n",
        "    i = i - 1\n    if acc > 100 then break\n",
    ));
    assert!(left.contains("break;") && !left.contains("$loop"), "{left}");
    // an expression-position exit still falls back to completion flags
    let expr_exit = compile(&text.replace(
        "    i = i - 1\n",
        "    i = i - 1\n    let _ = if acc > 100 then break else ()\n    ()\n",
    ));
    assert!(expr_exit.contains("$loop"), "{expr_exit}");
}

#[test]
fn explicit_unit_stages_have_zero_javascript_parameters() {
    let source = "module App exposing (..)\n\
        answer : Unit -> Int\nlet answer () = 42\n\
        ignored : Int -> Int\nlet ignored _ = 7\n\
        later : Int -> Unit -> Int\nlet later n () = n\n";
    for release in [false, true] {
        let js = super::compile_with(source, release, super::Labels::default()).code;
        assert!(js.contains("answer = () => 42"), "{js}");
        let probe = format!(
            "{js}\nif (answer.length !== 0 || ignored.length !== 1 || later.length !== 1 || later(6).length !== 0 || later(6)() !== 6) throw Error('incorrect arity or result');"
        );
        let run = Command::new("node")
            .args(["--input-type=module", "-e", &probe])
            .output()
            .expect("run JS");
        assert!(
            run.status.success(),
            "{}",
            String::from_utf8_lossy(&run.stderr)
        );
        assert!(
            js.contains("() => n") || js.contains("() => later$2("),
            "{js}"
        );
    }
    let js = super::on_rt(
        "module App exposing (main)\n\n\
        import Host\nimport Platform\n\n\
        main : Unit ->{Host.Console} Unit\nlet main () =\n  Platform.stdout_line \"a\"\n  Platform.stdout_line \"b\"\n",
    );
    assert!(js.contains("main = function* ()"), "{js}");
}

#[test]
fn release_inlines_single_use_constructor_fields_in_tree_traversal() {
    let source = "module App exposing (..)\n\
        type Tree a = Leaf | Node (Tree a) a (Tree a)\n\
        to_list : Tree a -> List a\nlet rec to_list = fun\n  | Leaf -> []\n  | Node left value right -> to_list left ++ [value] ++ to_list right\n\
        twice : Tree Int -> Int\nlet twice = fun\n  | Leaf -> 0\n  | Node _ value _ -> value + value\n";
    let debug = super::compile(source);
    assert!(debug.contains("const left = $clause._0;"), "{debug}");
    let release = super::compile_with(source, true, super::Labels::default()).code;
    let traversal = super::export_of(&release, "to_list");
    for name in ["left", "value", "right"] {
        assert!(
            !traversal.contains(&format!("const {name} =")),
            "{traversal}"
        );
    }
    for field in ["_0", "_1", "_2"] {
        assert!(
            traversal.contains(&format!("$clause.{field}")),
            "{traversal}"
        );
    }
    assert!(
        super::export_of(&release, "twice").contains("const value ="),
        "{release}"
    );
}

#[test]
fn an_applied_unit_lambda_is_called_without_an_argument() {
    // TypeScript rejects an argument to the zero-parameter arrow (TS2554)
    let source = "module App exposing (..)\n\
        double : Int -> Int\nlet double x = x * 2\n\
        composed : Int -> Int\nlet composed n = ((fun () -> n) >> double) ()\n\
        unit_of : Int -> Unit\nlet unit_of _ = ()\n\
        applied : Int -> Int\nlet applied n = (fun () -> n + 1) (unit_of n)\n";
    for release in [false, true] {
        let js = compile_with(source, release, Labels::default()).code;
        for arrow in ["() => n)(", "() => n + 1 | 0)("] {
            let passed = js.split(arrow).skip(1).any(|rest| !rest.starts_with(')'));
            assert!(!passed, "{js}");
        }
    }
    let debug = compile(source);
    assert!(debug.contains("(() => n)()"), "{debug}");
    // the argument still runs, before the call
    assert!(debug.contains("unit_of(n);"), "{debug}");
    assert!(debug.contains("(() => n + 1 | 0)()"), "{debug}");
    let ts = in_typescript(source);
    assert!(ts.contains("((): any => n)()"), "{ts}");
    // TypeScript types any other inline callee itself: it becomes `any`
    let picked = in_typescript(
        "module App exposing (..)\n\
         pick : Bool -> Int\nlet pick c = (if c then fun () -> 1 else fun () -> 2) ()\n",
    );
    assert!(
        picked.contains("((c ? (): any => 1 : (): any => 2) as any)(undefined)"),
        "{picked}"
    );
}

const DIRECT_LOOP_JS_SRC: &str = r"module App exposing (walk, sum_skip, match_switch_break, nested_single, expr_fallback, multi_level)

type Step = Go Int | Skip | Stop Int | Double Int

walk : Int -> Int -> Int
let walk start hops =
  let mut cur = start
  let mut d = hops
  loop {
    if d <= 0 then break
    cur = cur * 3 + 1
    d = d - 1
  }
  cur

sum_skip : Int -> Int
let sum_skip n =
  let mut i = 0
  let mut rem3 = 0
  let mut acc = 0
  loop {
    if i >= n then break acc
    i = i + 1
    rem3 = if rem3 == 2 then 0 else rem3 + 1
    if rem3 == 0 then continue
    acc = acc + i
  }

match_switch_break : Int -> Int
let match_switch_break n =
  let mut tag = 0
  let mut acc = 0
  loop {
    match tag with
    | 0 -> acc = acc + 1
    | 1 -> acc = acc + 2
    | 2 ->
      tag = 3
      continue
    | 3 -> if acc >= n then break acc else acc = acc + 3
    | _ -> break acc
    tag = if tag == 3 then 0 else tag + 1
  }

nested_single : Int -> Int
let nested_single n =
  let mut total = 0
  let mut i = 0
  loop {
    if i >= n then break total
    let mut j = 0
    loop {
      if j >= i then break
      total = total + 1
      j = j + 1
    }
    i = i + 1
  }

expr_fallback : Int -> Int
let expr_fallback n =
  let mut i = 0
  loop {
    let v = if i >= n then break (i * 10) else i
    i = v + 1
  }

multi_level : Int -> Int
let multi_level limit =
  let mut acc = 0
  let mut i = 0
  'outer: loop {
    if i >= 10 then break acc
    let mut j = 0
    loop {
      if j >= 10 then break
      acc = acc + 1
      if acc >= limit then break 'outer acc
      j = j + 1
    }
    i = i + 1
  }
";

#[test]
fn direct_loop_emits_native_break_continue_and_falls_back_on_complex_exits_in_js() {
    let source = DIRECT_LOOP_JS_SRC;
    for release in [false, true] {
        let js = compile_with(source, release, Labels::default()).code;
        for name in ["walk", "sum_skip", "match_switch_break", "nested_single"] {
            let body = super::export_of(&js, name);
            assert!(
                !body.contains("$step"),
                "release={release} `{name}` unexpectedly kept $step:\n{body}"
            );
        }
        assert!(
            super::export_of(&js, "expr_fallback").contains("$step"),
            "release={release} expr_fallback must fall back:\n{js}"
        );
        assert!(
            super::export_of(&js, "multi_level").contains("$step"),
            "release={release} multi_level must fall back:\n{js}"
        );
        if release {
            let sw = super::export_of(&js, "match_switch_break");
            assert!(
                sw.contains("switch (") && sw.contains(": while (true)") && sw.contains("break $l"),
                "release switch-in-loop must label outer loop for break:\n{sw}"
            );
        }
        let probe = format!(
            "{js}\n\
             const got = [walk(1)(3), sum_skip(10), match_switch_break(15), nested_single(5), expr_fallback(4), multi_level(17)];\n\
             const exp = [40, 37, 15, 10, 40, 17];\n\
             if (JSON.stringify(got) !== JSON.stringify(exp)) throw Error('mismatch: ' + JSON.stringify(got));"
        );
        let run = Command::new("node")
            .args(["--input-type=module", "-e", &probe])
            .output()
            .expect("run JS");
        assert!(
            run.status.success(),
            "release={release}:\nstderr: {}\njs:\n{js}",
            String::from_utf8_lossy(&run.stderr)
        );
    }
}
