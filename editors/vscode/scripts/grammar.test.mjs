// Validates `editors/vscode/syntaxes/flick.tmLanguage.json`: JSON schema,
// regex compilation, keyword scopes (including contextual keywords), and word
// boundary isolation against partial identifiers and member accesses.
//
//   node --test editors/vscode/scripts/grammar.test.mjs

import assert from "node:assert/strict";
import { test } from "node:test";
import { compilePatterns, grammar, scopesFor } from "./grammar-helper.mjs";

test("flick.tmLanguage.json is valid and every pattern compiles", () => {
  assert.equal(grammar.name, "Flick");
  assert.equal(grammar.scopeName, "source.flick");
  assert.deepEqual(grammar.fileTypes, ["fl"]);
  compilePatterns(grammar);
});

test("atomic marks a record field and stays an ordinary label or binding elsewhere", () => {
  for (const line of ["type alias R = { atomic hits : Int }", "  atomic hits : Int", "{ x : Int; atomic hits : Int }"]) {
    assert.ok(scopesFor(line, "atomic").includes("keyword.other.flick"), line);
  }
  for (const line of ["let atomic = 1", "{ atomic : Int }", "r.atomic", "{ @tag atomic hits : Int }"]) {
    assert.ok(!scopesFor(line, "atomic").includes("keyword.other.flick"), line);
  }
});

test("contextual effect, sql, and control keywords receive expected TextMate scopes", () => {
  assert.ok(scopesFor("effect Emit a =", "effect").includes("keyword.other.flick"));
  assert.ok(scopesFor("  effect Ask a =", "effect").includes("keyword.other.flick"));
  assert.ok(scopesFor("  tail ping : Unit ->{} Unit", "tail").includes("keyword.other.flick"));
  assert.ok(scopesFor("  abort throw : forall b. String ->{} b", "abort").includes("keyword.other.flick"));
  assert.ok(scopesFor("  control emit : a ->{} Unit", "control").includes("keyword.other.flick"));
  assert.ok(scopesFor("  | return () -> []", "return").includes("keyword.control.flick"));
  assert.ok(scopesFor("  | return x -> x + 1", "return").includes("keyword.control.flick"));
  assert.ok(scopesFor("let q = sql { from u in Users; select u }", "sql").includes("keyword.other.flick"));
  assert.ok(scopesFor("let q = sql params { from u in Users }", "sql").includes("keyword.other.flick"));
  assert.ok(scopesFor('sql table Users "users" {', "sql").includes("keyword.other.flick"));
  assert.ok(scopesFor('sql migration 1 "init" {', "sql").includes("keyword.other.flick"));
  assert.ok(scopesFor("let s = sql scope (a in Articles) { where a.live }", "sql").includes("keyword.other.flick"));
  assert.ok(scopesFor("let o = sql order (a in Articles) { desc a.id }", "sql").includes("keyword.other.flick"));
  assert.ok(scopesFor("let e = sql expr (a in Articles) { a.title }", "sql").includes("keyword.other.flick"));
  assert.ok(scopesFor("let c = codec Profile.schema {", "codec").includes("keyword.other.flick"));
  assert.ok(scopesFor("type Box = exists A : Type. A", "exists").includes("keyword.other.flick"));
  assert.ok(scopesFor("let y = do { a <- x and b <- y; pure (a, b) }", "and").includes("keyword.other.flick"));
  assert.ok(scopesFor("module M : Sig with type M.T = Int and type M.U = String", "and").includes("keyword.other.flick"));
  assert.ok(scopesFor("module Std.Prelude exposing (identity, module List)", "module List").includes("keyword.other.flick"));
  assert.ok(scopesFor("type alias UserId = String", "alias").includes("keyword.other.flick"));
  assert.ok(scopesFor("unboxed type Token = Token String", "unboxed").includes("keyword.other.flick"));
  assert.ok(scopesFor("  deriving Semigroup, Monoid via CountSum", "deriving").includes("keyword.other.flick"));
  assert.ok(scopesFor("  deriving Semigroup, Monoid via CountSum", "via").includes("keyword.other.flick"));
  assert.ok(scopesFor("  deriving Monoid via (Monoids.Last String)", "via").includes("keyword.other.flick"));
  assert.ok(scopesFor("opaque untagged type Method = Get = \"GET\"", "untagged").includes("keyword.other.flick"));
  assert.ok(scopesFor("let mod_val = pack Mod as Sig", "pack").includes("keyword.other.flick"));
  assert.ok(scopesFor("let x = unpack boxed as M, v in v", "unpack").includes("keyword.other.flick"));
  assert.ok(scopesFor("  server fn ping x = x", "server").includes("keyword.other.flick"));
  assert.ok(scopesFor("  server fn ping x = x", "fn").includes("keyword.other.flick"));
  assert.ok(scopesFor("let view x = ui { text x }", "ui").includes("keyword.other.flick"));
  assert.ok(!scopesFor("  component model", "component").includes("keyword.other.flick"));
  assert.ok(scopesFor('suite "Users" {', "suite").includes("keyword.other.flick"));
  assert.ok(scopesFor("proof same where same_type a a = refl", "proof").includes("keyword.other.flick"));
  assert.ok(scopesFor("proof same where same_type a a = refl", "same").includes("entity.name.function.flick"));
  assert.ok(scopesFor("  law kept (v : f a) where equal v v", "law").includes("keyword.other.flick"));
  // a module contract's proof requirement, indented in `type module`
  assert.ok(scopesFor("  proof order_laws where lawful Ord Key from order", "proof").includes("keyword.other.flick"));
  assert.ok(scopesFor("  proof order_laws where lawful Ord Key from order", "order_laws").includes("entity.name.function.flick"));
  assert.ok(scopesFor("  require (x > 0)", "require").includes("keyword.other.flick"));
  assert.ok(scopesFor("let inc x where ensure (fun y -> y > x) = x + 1", "ensure").includes("keyword.other.flick"));
  assert.ok(scopesFor('  test.skip "trims" {', "test").includes("keyword.other.flick"));
  assert.ok(scopesFor('  test.skip "trims" {', "skip").includes("keyword.other.flick"));
  assert.ok(scopesFor('test.only "alone" {}', "only").includes("keyword.other.flick"));
  assert.ok(scopesFor('  test "slow" timeout 500 {', "timeout").includes("keyword.other.flick"));
  assert.ok(scopesFor('suite.skip "net" timeout 500 {', "skip").includes("keyword.other.flick"));
  assert.ok(scopesFor('  before_each { reset () }', "before_each").includes("keyword.other.flick"));
  assert.ok(scopesFor("  after_all {", "after_all").includes("keyword.other.flick"));
  assert.ok(scopesFor('suite parallel "pool" {', "parallel").includes("keyword.other.flick"));
  assert.ok(scopesFor('suite.skip parallel "pool" timeout 50 {', "timeout").includes("keyword.other.flick"));
  assert.ok(scopesFor("  fixture conn = connect ()", "fixture").includes("keyword.other.flick"));
  assert.ok(scopesFor('  test.each [(1, 2)] "adds {0}" (a, b) {', "each").includes("keyword.other.flick"));
  assert.ok(scopesFor("test.each rows \"is {0}\" (n) {}", "test").includes("keyword.other.flick"));
  assert.ok(scopesFor("  fixture shared concurrent pool = make 4", "shared").includes("keyword.other.flick"));
  assert.ok(scopesFor("  fixture shared concurrent pool = make 4", "concurrent").includes("keyword.other.flick"));
  assert.ok(scopesFor("for x <- xs do { break }", "for").includes("keyword.control.flick"));
  assert.ok(scopesFor("for x <- xs yield x", "yield").includes("keyword.control.flick"));
  assert.ok(scopesFor("'outer: loop { continue 'outer }", "continue").includes("keyword.control.flick"));
  assert.ok(scopesFor("  defer { close () }", "defer").includes("keyword.control.flick"));
  assert.ok(scopesFor("  errdefer { rollback () }", "errdefer").includes("keyword.control.flick"));
  assert.ok(scopesFor("  use c <- ScopedRef.use r", "use").includes("keyword.other.flick"));
  assert.ok(scopesFor("  use <- run", "use").includes("keyword.other.flick"));
  assert.ok(scopesFor("  use (a, b) _ <- pairs", "use").includes("keyword.other.flick"));
  assert.ok(scopesFor("let shared = lazy { load id }", "lazy").includes("keyword.control.flick"));
  assert.ok(scopesFor("let host = a orelse b", "orelse").includes("keyword.operator.word.flick"));
  assert.ok(scopesFor("let r = { orelse }", "orelse").includes("keyword.operator.word.flick"));
  assert.ok(scopesFor("let r = { catch }", "catch").includes("keyword.control.flick"));
  assert.ok(scopesFor("let x = a orelse b == c", "orelse").includes("keyword.operator.word.flick"));
  assert.ok(scopesFor("let r = result { work () }", "result").includes("keyword.control.flick"));
  assert.ok(scopesFor("load id catch | NotFound _ -> guest", "catch").includes("keyword.control.flick"));
  assert.ok(scopesFor("  catch", "catch").includes("keyword.control.flick"));
  assert.ok(scopesFor("  catch | NotFound _ -> 0", "catch").includes("keyword.control.flick"));
  assert.ok(scopesFor("  let Some x = m else 0", "let").includes("keyword.other.flick"));
  assert.ok(scopesFor("  let Some x = m else 0", "else").includes("keyword.control.flick"));
  assert.ok(scopesFor("  let [first, ...rest] = xs else []", "else").includes("keyword.control.flick"));
  assert.ok(scopesFor('foreign pure cos from inline "(d) => Math.cos(d)"', "inline").includes("keyword.other.flick"));
  assert.ok(scopesFor('foreign pure cos from inline "(d) => Math.cos(d)"', "cos").includes("entity.name.function.flick"));
  assert.ok(scopesFor('foreign pure cos from inline "(d) => Math.cos(d)"', '"(d) => Math.cos(d)"').includes("string.quoted.double.flick"));
  assert.ok(scopesFor('foreign module inline "const k = 1;"', "foreign").includes("keyword.other.flick"));
  assert.ok(scopesFor('foreign module inline "const k = 1;"', "module").includes("keyword.other.flick"));
  assert.ok(scopesFor('foreign module inline "const k = 1;"', "inline").includes("keyword.other.flick"));
  assert.ok(scopesFor('foreign module inline "const k = 1;"', '"const k = 1;"').includes("string.quoted.double.flick"));
  assert.ok(scopesFor('@export "addNumbers"', "@export").includes("entity.other.attribute-name.flick"));
  assert.ok(scopesFor('@export "addNumbers"', '"addNumbers"').includes("string.quoted.double.flick"));
  assert.ok(scopesFor("@inline always", "@inline").includes("entity.other.attribute-name.flick"));
  assert.ok(scopesFor("@inline always", "always").includes("keyword.other.flick"));
  assert.ok(scopesFor("@no_alloc when wasm", "@no_alloc").includes("entity.other.attribute-name.flick"));
  assert.ok(scopesFor("@no_alloc when wasm", "when").includes("keyword.control.flick"));
  assert.ok(scopesFor("@inline never", "never").includes("keyword.other.flick"));
  for (const mode of ["pure", "sync"]) {
    assert.ok(scopesFor(`@specialize ${mode}`, "@specialize").includes("entity.other.attribute-name.flick"));
    const binding = `  @specialize ${mode} "fast"`;
    assert.ok(scopesFor(binding, mode).includes("keyword.other.flick"));
    assert.ok(scopesFor(binding, '"fast"').includes("string.quoted.double.flick"));
    assert.ok(!scopesFor(`let ${mode} x = x`, mode).includes("keyword.other.flick"));
  }
  const native = '  @native pure global "Math.abs" when js';
  for (const word of ["pure", "global"]) {
    assert.ok(scopesFor(native, word).includes("keyword.other.flick"));
  }
  for (const mode of ["speed", "size", "none"]) {
    for (const attr of [`@optimize(${mode})`, `@optimize ${mode}`]) {
      assert.ok(scopesFor(attr, "@optimize").includes("entity.other.attribute-name.flick"));
      assert.ok(scopesFor(attr, mode).includes("keyword.other.flick"));
    }
  }
  assert.ok(!scopesFor("let speed = size", "size").includes("keyword.other.flick"));
  assert.ok(!scopesFor("@optimize.plugin speed", "speed").includes("keyword.other.flick"));
  assert.ok(scopesFor("@inline.hot never", "@inline.hot").includes("entity.other.attribute-name.flick"));
  assert.ok(!scopesFor("let x = never always", "always").includes("keyword.other.flick"));
  assert.ok(scopesFor('@meta.prefix "v1"', "@meta.prefix").includes("entity.other.attribute-name.flick"));
  assert.ok(scopesFor('  @rename "user_id" userName : String', "@rename").includes("entity.other.attribute-name.flick"));
  assert.ok(scopesFor('  @default -1 retries : Int', "@default").includes("entity.other.attribute-name.flick"));
  assert.ok(scopesFor("@capability Send when Send k, Send v", "@capability").includes("entity.other.attribute-name.flick"));
  assert.ok(!scopesFor("@capability Send when Send k, Send v", "k,").includes("entity.other.attribute-name.flick"));
  assert.ok(scopesFor('@reviewed "pkg@1.2.0 sha256:0123"', "@reviewed").includes("entity.other.attribute-name.flick"));
  assert.ok(scopesFor('@reviewed "pkg@1.2.0 sha256:0123"', '"pkg@1.2.0 sha256:0123"').includes("string.quoted.double.flick"));
});

test("await keeps its control scope except in method names", () => {
  assert.ok(scopesFor("  await : a ->{r; e} b", "await").includes("entity.name.function.flick"));
  assert.ok(scopesFor("  let await input = run input", "await").includes("entity.name.function.flick"));
  assert.ok(scopesFor("  Awaitable.await input", "await").includes("variable.other.member.flick"));
  assert.ok(scopesFor("  await input", "await").includes("keyword.control.flick"));
});

test("word boundaries prevent spurious keyword matches on partial identifiers and member accesses", () => {
  const nonKeywordCases = [
    ["let sql_query = 1", "sql_query"],
    ["let abort_flag = true", "abort_flag"],
    ["let returning_value = 42", "returning_value"],
    ["let tail_call : Int = 1", "tail_call"],
    ["let control_flow : Int = 1", "control_flow"],
    ["let effect_id = 1", "effect_id"],
    ["let my_sql = sql_query { 1 }", "sql_query"],
    ["let x = row.sql", "sql"],
    ["let test = suite", "test"],
    ["let x = timeout 500 task", "timeout"],
    ["let before_each = 1", "before_each"],
    ["  fixture shared = 1", "shared"],
    ["let x = rows.each", "each"],
    ["let fixture = shared parallel", "fixture"],
    ["let x = parallel concurrent", "concurrent"],
    ["let x = Test.test \"a\" check", "test"],
    ["let x = item.effect", "effect"],
    ["let x = state.abort", "abort"],
    ["let x = state.control", "control"],
    ["let x = list.tail", "tail"],
    ["let x = res.return", "return"],
    ["let sql = { a = 1 }", "sql"],
    ["let effect = 1", "effect"],
    ["let tail = 1", "tail"],
    ["let abort = 1", "abort"],
    ["let control = 1", "control"],
    ["let return = 1", "return"],
    ["  | return -> 0", "return"],
    ["  | returning_value -> 0", "returning_value"],
    ["let ok = File.exists path", "exists"],
    ["let exists_flag = false", "exists_flag"],
    ["let x = and_then f y", "and_then"],
    ["let and = 1", "and"],
    ["let codec_json = 1", "codec_json"],
    ["let pack_bytes = 1", "pack_bytes"],
    ["let unpack_value = 1", "unpack_value"],
    ["let alias_name = 1", "alias_name"],
    ["let unboxed_val = 1", "unboxed_val"],
    ["let proof = 1", "proof"],
    ["let p = trans proof h", "proof"],
    ["let law = 1", "law"],
    ["let require = 1", "require"],
    ["let x = ensure y", "ensure"],
    ["let defer = 1", "defer"],
    ["let errdefer = 2", "errdefer"],
    ["let x = (defer) { a = 1 }", "defer"],
    ["let x = (errdefer) { a = 1 }", "errdefer"],
    ["let x = obj.defer", "defer"],
    ["let x = obj.errdefer", "errdefer"],
    ["let x = defer_cleanup ()", "defer_cleanup"],
    ["let use = 1", "use"],
    ["  use x", "use"],
    ["let r = Resource.use res ping", "use"],
    ["let r = ScopedRef.use r (fun c -> c)", "use"],
    ["let x = r.orelse", "orelse"],
    ["let f = .orelse", "orelse"],
    ["let f = .?orelse", "orelse"],
    ["let rec_val = { orelse = 1 }", "orelse"],
    ["type T = { orelse : Int }", "orelse"],
    ["type T = { orelse? : Int }", "orelse"],
    ["type T = { atomic? : Bool }", "atomic"],
    ["let orelse_val = 1", "orelse_val"],
    ["let result = 1", "result"],
    ["let x = (result) { field = 1 }", "result"],
    ["let x = obj.result", "result"],
    ["let result_value = 1", "result_value"],
    ["let r = { catch = f }", "catch"],
    ["let r = { ...state; user.catch = f }", "catch"],
    ["let r = { ...state; user.orelse = f }", "orelse"],
    ["type T = { catch : Int }", "catch"],
    ["type T = { catch? : Int }", "catch"],
    ["let { catch = h } = r", "catch"],
    ["let x = r.catch", "catch"],
    ["let f = .catch", "catch"],
    ["let f = .?catch", "catch"],
    ["let x = Layer.catch f", "catch"],
    ["  catch FsError.from_js", "catch"],
    ["catch : Int -> Int", "catch"],
    ['foreign pure catch from "./x.js" "catch"', "catch"],
    ["let catch_all = 1", "catch_all"],
    ["let inline = 1", "inline"],
    ["let export = 1", "export"],
    ["let via = 1", "via"],
    ["let x = r.via", "via"],
    ["let via_route = 1", "via_route"],
    ["type T = { via : Int }", "via"],
  ];

  for (const [line, word] of nonKeywordCases) {
    const scopes = scopesFor(line, word);
    assert.ok(
      !scopes.some((s) => s.startsWith("keyword.")),
      `expected "${word}" in "${line}" NOT to match keyword scope, got ${JSON.stringify(scopes)}`,
    );
  }
});
