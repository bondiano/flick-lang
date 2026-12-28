use super::tests::{action, applied, main};

#[test]
fn inline_refuses_ref_reads_and_aliases_and_runtime_calls() {
    // Exact #1213 reproducer: moving `Ref.get r` across `Ref.set r 9` changes 1 to 9.
    let direct = "\
module App.Main exposing (answer)

answer : Unit ->{} Int
let answer () =
  let r = Ref.make 1
  let saved = Ref.get r
  Ref.set r 9
  saved
";
    let (f, _) = main(direct);
    let at = f.at("App.Main", "saved =", 0);
    assert!(
        action(&f, at, at, "inline `saved`").is_none(),
        "must not inline `Ref.get r` across `Ref.set r 9`"
    );

    // Alias of `Ref.get` still carries `Stage::Runtime`.
    let aliased = "\
module App.Main exposing (answer)

answer : Unit ->{} Int
let answer () =
  let r = Ref.make 1
  let read = Ref.get
  let saved = read r
  Ref.set r 9
  saved
";
    let (f, _) = main(aliased);
    let at = f.at("App.Main", "saved =", 0);
    assert!(
        action(&f, at, at, "inline `saved`").is_none(),
        "must not inline alias of `Ref.get`"
    );

    // Pipe into `Ref.get` is also a `Stage::Runtime` call.
    let piped = "\
module App.Main exposing (answer)

answer : Unit ->{} Int
let answer () =
  let r = Ref.make 1
  let saved = r |> Ref.get
  Ref.set r 9
  saved
";
    let (f, _) = main(piped);
    let at = f.at("App.Main", "saved =", 0);
    assert!(
        action(&f, at, at, "inline `saved`").is_none(),
        "must not inline piped `Ref.get`"
    );

    // Same-statement mutation before the use also breaks if an effectful call is inlined.
    let same_stmt = "\
module App.Main exposing (answer)

answer : Unit ->{} (Unit, Int)
let answer () =
  let r = Ref.make 1
  let saved = Ref.get r
  (Ref.set r 9, saved)
";
    let (f, _) = main(same_stmt);
    let at = f.at("App.Main", "saved =", 0);
    assert!(
        action(&f, at, at, "inline `saved`").is_none(),
        "must not inline `Ref.get r` even into the immediately next statement"
    );
}

#[test]
fn inline_refuses_sync_reads_and_effectful_expressions() {
    // `Stage::Sync` call must also not be inlined across a write.
    let sync_call = "\
module App.Main exposing (answer)

@sync reader
service Read =
  get : Unit -> Int

service Write =
  set : Int -> Unit

answer : Unit ->{Read, Write} Int
let answer () =
  let saved = Read.get ()
  Write.set 9
  saved
";
    let (f, _) = main(sync_call);
    let at = f.at("App.Main", "saved =", 0);
    assert!(
        action(&f, at, at, "inline `saved`").is_none(),
        "must not inline `Stage::Sync` call `Read.get`"
    );

    // `echo`, `await`, `lazy`, and `?` carry observable effects / control flow.
    let effectful_forms = "\
module App.Main exposing (a, b, c)

a : Int -> Int
let a n =
  let logged = echo n
  logged + logged

b : Option Int -> Option Int
let b opt =
  let v = opt?
  Some (v + 1)

c : Unit ->{} (Int, Int)
let c () =
  let r = Ref.make 1
  let cell = lazy { Ref.get r }
  (await cell, await cell)
";
    let (f, _) = main(effectful_forms);
    let at = f.at("App.Main", "logged =", 0);
    assert!(action(&f, at, at, "inline `logged`").is_none(), "echo");
    let at = f.at("App.Main", "v =", 0);
    assert!(action(&f, at, at, "inline `v`").is_none(), "question");
    let at = f.at("App.Main", "cell =", 0);
    assert!(action(&f, at, at, "inline `cell`").is_none(), "lazy cell");
}

#[test]
fn inline_refuses_non_trivial_pure_calls_when_eval_point_or_count_changes() {
    let src = "\
module App.Main exposing (..)

work : Int -> Int
let work n = n * 2

dup : Int -> Int
let dup n =
  let y = work n
  y + y

intervening : Int -> Int
let intervening n =
  let y = work n
  let z = n + 1
  y + z

in_lambda : Int -> List Int -> List Int
let in_lambda n xs =
  let y = work n
  List.map (fun x -> x + y) xs

in_branch : Bool -> Int -> Int
let in_branch flag n =
  let y = work n
  if flag then y else 0

in_short_circuit : Option Int -> Int -> Int
let in_short_circuit opt n =
  let y = work n
  opt orelse y

in_loop : List Int -> Int -> Int
let in_loop xs n =
  let y = work n
  let mut sum = 0
  for x <- xs do sum = sum + x + y
  sum

shadowed : Int -> Int
let shadowed a =
  let saved = a
  let a = 99
  saved + a
";
    let (f, _) = main(src);
    for (idx, label) in [
        (0, "multiple uses"),
        (1, "intervening statements"),
        (2, "deferred inside lambda"),
        (3, "conditional branch"),
        (4, "short-circuit rhs"),
        (5, "repeated inside loop"),
    ] {
        let at = f.at("App.Main", "y =", idx);
        assert!(
            action(&f, at, at, "inline `y`").is_none(),
            "must refuse inlining pure call for {label}"
        );
    }
    let at = f.at("App.Main", "saved =", 0);
    assert!(
        action(&f, at, at, "inline `saved`").is_none(),
        "must refuse inlining when free local is shadowed at use"
    );
}

#[test]
fn inline_still_allows_pure_immediate_and_trivial_values() {
    let src = "\
module App.Main exposing (immediate_call, trivial_multi)

double : Int -> Int
let double n = n * 2

immediate_call : Int -> Int
let immediate_call n =
  let doubled = double n
  doubled + 1

trivial_multi : Int -> Int
let trivial_multi n =
  let k = 42
  let other = n + 1
  k + other + k
";
    let (f, text) = main(src);
    let at = f.at("App.Main", "doubled =", 0);
    let a = action(&f, at, at, "inline `doubled`").expect("inline pure immediate call");
    let out = applied(&text, &a);
    assert!(out.contains("(double n) + 1"), "{out}");

    let at = f.at("App.Main", "k =", 0);
    let a = action(&f, at, at, "inline `k`").expect("inline trivial literal");
    let out = applied(&text, &a);
    assert!(out.contains("42 + other + 42"), "{out}");
}

#[test]
fn extract_keeps_a_clause_guard_at_the_final_application() {
    // At construction this value must return a function, even when testing the guard would diverge.
    let src = "module App.Main exposing (choose)\n\n\
        probe : Unit -> Bool\nlet rec probe () = probe ()\n\n\
        choose : Bool -> Bool -> Bool\nlet choose =\n  fun\n    | true, true when probe () -> true\n    | _, _ -> false\n";
    let (f, _) = main(src);
    let at = f.at("App.Main", "probe () -> true", 0);
    assert!(action(&f, at, at + 8, "extract `").is_none());
}
