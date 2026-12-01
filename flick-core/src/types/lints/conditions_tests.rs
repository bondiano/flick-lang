use crate::diagnostics::{Code, codes};
use crate::types::lint_tests::fixed;
use crate::types::lint_tests::{HEAD, assert_fix, assert_fix_allowing, check};

const CMP: &str = "f : Float -> Float -> Bool\n";
const FLAG: &str = "f : Bool -> String\n";

/// T097 left on a function whose fixed body is the subject: T097 would
/// rewrite it again.
const KEPT_FUNCTION: &[Code] = &[codes::T097];

#[test]
fn an_if_of_true_and_false_is_its_condition() {
    assert_fix_allowing(
        &format!("{CMP}let f a b = if a == b then true else false\n"),
        "FLICK-T040",
        &format!("{CMP}let f a b = a == b\n"),
        KEPT_FUNCTION,
    );
    assert_fix(
        &format!("{CMP}let f a b = if a < b then false else true\n"),
        "FLICK-T040",
        &format!("{CMP}let f a b = not (a < b)\n"),
    );
    assert_fix(
        "is_ok : Int -> Bool\nlet is_ok = (> 0)\nf : Int -> Bool\nlet f n = if is_ok n then true else false\n",
        "FLICK-T040",
        "is_ok : Int -> Bool\nlet is_ok = (> 0)\nf : Int -> Bool\nlet f n = is_ok n\n",
    );
    assert_fix(
        "is_ok : Int -> Bool\nlet is_ok = (> 0)\nf : Int -> Bool\nlet f n = if is_ok n then false else true\n",
        "FLICK-T040",
        "is_ok : Int -> Bool\nlet is_ok = (> 0)\nf : Int -> Bool\nlet f n = not (is_ok n)\n",
    );
    assert_fix(
        "f : Bool -> Bool\nlet f flag = if (not flag) then true else false\n",
        "FLICK-T040",
        "f : Bool -> Bool\nlet f flag = (not flag)\n",
    );
    assert_fix(
        "f : Bool -> Bool\nlet f flag = if not flag then false else true\n",
        "FLICK-T040",
        "f : Bool -> Bool\nlet f flag = not (not flag)\n",
    );
}

#[test]
fn an_if_not_swaps_its_branches() {
    assert_fix(
        &format!("{FLAG}let f done = if not done then \"pending\" else \"done\"\n"),
        "FLICK-T041",
        &format!("{FLAG}let f done = if done then \"done\" else \"pending\"\n"),
    );
    // `else ()` is left to T028
    let unit = format!("{HEAD}f : Bool -> Unit\nlet f c = if not c then () else ()\n");
    assert_eq!(fixed(&unit, "FLICK-T041"), None);
}

#[test]
fn an_if_alone_in_an_else_joins_the_chain() {
    assert_fix(
        "f : Float -> String\nlet f n =\n  if n > 0 then \"+\"\n  else\n    if n < 0 then \"-\" else \"0\"\n",
        "FLICK-T042",
        "f : Float -> String\nlet f n =\n  if n > 0 then \"+\"\n  else if n < 0 then \"-\" else \"0\"\n",
    );
}

#[test]
fn a_literal_moves_to_the_right_of_a_comparison() {
    assert_fix_allowing(
        "f : Float -> Bool\nlet f n = 10 >= n\n",
        "FLICK-T043",
        "f : Float -> Bool\nlet f n = n <= 10\n",
        KEPT_FUNCTION,
    );
    let both = format!("{HEAD}f : Bool\nlet f = 1 == 2\n");
    assert_eq!(fixed(&both, "FLICK-T043"), None);
}

#[test]
fn a_known_condition_keeps_its_branch_only_on_request() {
    let text = format!("{HEAD}f : Float\nlet f = if 1 > 2 then 1 else 2\n");
    assert!(check(&text).iter().any(|d| d.code == codes::T045));
    assert_eq!(
        fixed(&text, "FLICK-T045").as_deref(),
        Some(format!("{HEAD}f : Float\nlet f = 2\n").as_str())
    );
    // Atomic tuple and record-update branches stay unparenthesized;
    // function applications get parenthesized as one operand.
    for (body, want) in [
        (
            "f : (Int, Int)\nlet f = if true then (1, 2) else (3, 4)\n",
            "f : (Int, Int)\nlet f = (1, 2)\n",
        ),
        (
            "f : { a : Int } -> { a : Int }\nlet f r = if true then { ...r; a = 1 } else r\n",
            "f : { a : Int } -> { a : Int }\nlet f r = { ...r; a = 1 }\n",
        ),
        (
            "inc : Int -> Int\nlet inc = (+ 1)\nf : Int -> Int\nlet f n = if true then inc n else n\n",
            "inc : Int -> Int\nlet inc = (+ 1)\nf : Int -> Int\nlet f n = (inc n)\n",
        ),
    ] {
        assert_fix(body, "FLICK-T045", want);
    }
}

#[test]
fn a_match_on_a_bool_is_an_if() {
    assert_fix(
        &format!("{FLAG}let f b = match b with\n  | false -> \"no\"\n  | _ -> \"yes\"\n"),
        "FLICK-T046",
        &format!("{FLAG}let f b = if b then \"yes\" else \"no\"\n"),
    );
}

#[test]
fn int_division_uses_integer_semantics_in_t040_and_t045() {
    // Issue #1207: at `Int`, `1 / 2` truncates to `0`, so `1 / 2 != 0` is `false`.
    let repro = format!(
        "{HEAD}choose : Bool -> Bool\nlet choose flag = if flag then 1 / 2 != 0 else false\n"
    );
    assert!(
        !check(&repro).iter().any(|d| d.code == codes::T040),
        "T040 must not treat `Int` `1 / 2 != 0` as `true`"
    );
    assert_eq!(fixed(&repro, "FLICK-T040"), None);

    // Since `1 / 2 != 0` is `false`, `if flag then 1 / 2 != 0 else true` is `not flag`.
    assert_fix(
        "choose : Bool -> Bool\nlet choose flag = if flag then 1 / 2 != 0 else true\n",
        "FLICK-T040",
        "choose : Bool -> Bool\nlet choose flag = not flag\n",
    );

    // `3 / 2` truncates to `1`, so `3 / 2 == 1` is `true`.
    assert_fix(
        "choose : Bool -> Bool\nlet choose flag = if flag then 3 / 2 == 1 else false\n",
        "FLICK-T040",
        "choose : Bool -> Bool\nlet choose flag = flag\n",
    );

    // T045 must also see `1 / 2 != 0` as `false` and keep the `else` branch.
    let t045 = format!("{HEAD}f : Int\nlet f = if 1 / 2 != 0 then 1 else 2\n");
    let warning = check(&t045)
        .into_iter()
        .find(|d| d.code == codes::T045)
        .expect("T045 warning on constant Int division condition");
    assert!(
        warning.message.contains("`false`"),
        "expected always `false`, got: {}",
        warning.message
    );
    assert_eq!(
        fixed(&t045, "FLICK-T045").as_deref(),
        Some(format!("{HEAD}f : Int\nlet f = 2\n").as_str())
    );
}

#[test]
fn explicit_float_division_keeps_t040_fix() {
    assert_fix(
        "choose : Bool -> Bool\nlet choose flag = if flag then 1.0 / 2.0 != 0.0 else false\n",
        "FLICK-T040",
        "choose : Bool -> Bool\nlet choose flag = flag\n",
    );
    assert_fix(
        "choose : Bool -> Bool\nlet choose flag = if flag then 1 / 2.0 != 0 else false\n",
        "FLICK-T040",
        "choose : Bool -> Bool\nlet choose flag = flag\n",
    );
    assert_fix(
        "choose : Bool -> Bool\nlet choose flag = if flag then 1.0f32 / 2.0f32 != 0.0f32 else false\n",
        "FLICK-T040",
        "choose : Bool -> Bool\nlet choose flag = flag\n",
    );
}

#[test]
fn division_by_zero_and_wrapping_overflow_follow_typed_semantics() {
    // At `Int`, total `/` yields `0` on division by zero, so `1 / 0 != 0` is `false`.
    let int_div_zero = format!(
        "{HEAD}choose : Bool -> Bool\nlet choose flag = if flag then 1 / 0 != 0 else false\n"
    );
    assert!(!check(&int_div_zero).iter().any(|d| d.code == codes::T040));
    assert_eq!(fixed(&int_div_zero, "FLICK-T040"), None);

    assert_fix(
        "choose : Bool -> Bool\nlet choose flag = if flag then 1 / 0 == 0 else false\n",
        "FLICK-T040",
        "choose : Bool -> Bool\nlet choose flag = flag\n",
    );

    // At `Float`, `1.0 / 0.0` is `Infinity != 0.0` (`true`).
    assert_fix(
        "choose : Bool -> Bool\nlet choose flag = if flag then 1.0 / 0.0 != 0.0 else false\n",
        "FLICK-T040",
        "choose : Bool -> Bool\nlet choose flag = flag\n",
    );

    // `Int` 32-bit wrapping arithmetic and `MIN / -1` do not panic and wrap like runtime.
    assert_fix(
        "choose : Bool -> Bool\nlet choose flag = if flag then 2147483647 + 1 < 0 else false\n",
        "FLICK-T040",
        "choose : Bool -> Bool\nlet choose flag = flag\n",
    );
    assert_fix(
        "choose : Bool -> Bool\nlet choose flag = if flag then (-2147483648) / (-1) < 0 else false\n",
        "FLICK-T040",
        "choose : Bool -> Bool\nlet choose flag = flag\n",
    );

    // Fixed-width `Int8` with unsuffixed literals settled to `Int8`.
    assert_fix(
        "choose : Bool -> Bool\nlet choose flag = if flag then 127i8 + 1 < 0 else false\n",
        "FLICK-T040",
        "choose : Bool -> Bool\nlet choose flag = flag\n",
    );
    let int8_div = format!(
        "{HEAD}choose : Bool -> Bool\nlet choose flag = if flag then 1i8 / 2 != 0 else false\n"
    );
    assert_eq!(fixed(&int8_div, "FLICK-T040"), None);

    // `BigInt` division and i128 overflow decline safely.
    for body in [
        "choose : Bool -> Bool\nlet choose flag = if flag then 1n / 2n != 0n else false\n",
        "choose : Bool -> Bool\nlet choose flag = if flag then 1n / 0n != 0n else false\n",
        "choose : Bool -> Bool\nlet choose flag = if flag then (2n ** 100n) * (2n ** 100n) != 0n else false\n",
        // Polymorphic `Numeric a` has unknown division semantics (`Int` vs `Float`), so decline.
        "choose : Numeric a => Bool -> a -> Bool\nlet choose flag x = if flag then (if true then 1 else x) / 2 != 0 else false\n",
    ] {
        let text = format!("{HEAD}{body}");
        assert_eq!(fixed(&text, "FLICK-T040"), None, "{body}");
    }
}
