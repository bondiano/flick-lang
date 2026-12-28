// Validates `editors/vscode/syntaxes/flick.tmLanguage.json` for expression,
// type-row, clause-function, and local-state syntax constructs.
//
//   node --test editors/vscode/scripts/grammar-syntax.test.mjs

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { grammar, scopesFor, tokenizeLine } from "./grammar-helper.mjs";

test("the labels of an accessor are members, keywords included, and its dots operators", () => {
  const line = "let c = List.map .address.city users";
  for (const word of ["address", "city"]) {
    assert.ok(scopesFor(line, word).includes("variable.other.member.flick"), word);
  }
  const dot = line.indexOf(".address");
  const covering = tokenizeLine(line).find((t) => t.start <= dot && dot < t.end);
  assert.ok(covering.scopes.includes("keyword.operator.flick"), JSON.stringify(covering));
  assert.ok(scopesFor("let n = user |> .name", "name").includes("variable.other.member.flick"));
  for (const word of ["echo", "todo"]) {
    const scopes = scopesFor(`let x = List.map .${word} logs`, word);
    assert.ok(scopes.includes("variable.other.member.flick"), `${word}: ${JSON.stringify(scopes)}`);
  }
});

test("a projection starts at an adjacent dot and brace outside a grouped import", () => {
  const begin = new RegExp(grammar.repository.projection.begin);
  assert.ok(begin.test("List.map .{ id; email } users"));
  assert.ok(begin.test("(.{ id })"));
  assert.ok(!begin.test("import Prefix.{A, B}"));
  assert.ok(!begin.test(". { id }"));
});

test("a hyphenated package before an imported module is one name", () => {
  for (const name of ["my-lib", "type-utils", "lib-2", "base-64bit"]) {
    const line = `import ${name}.Duration as D`;
    assert.ok(scopesFor(line, "import").includes("keyword.other.flick"), name);
    assert.ok(scopesFor(line, name).includes("variable.other.flick"), name);
    assert.ok(scopesFor(line, "Duration").includes("entity.name.type.flick"), name);
  }
  assert.ok(scopesFor("let n = a-b", "-").includes("keyword.operator.flick"));
});

test("an optional step `.?label` reads `.?` as an operator and its label as a member", () => {
  const covering = (line, at) => tokenizeLine(line).find((t) => t.start <= at && at < t.end);
  for (const line of ["let c = user.address.?city", "let c = .?address.?city", "let c = maybe |> .?address.?city", "let c = user.?city?"]) {
    for (const word of ["address", "city"].filter((w) => line.includes(w))) {
      assert.ok(scopesFor(line, word).includes("variable.other.member.flick"), `${word} in ${line}`);
    }
    const step = line.indexOf(".?");
    for (const at of [step, step + 1]) {
      assert.ok(covering(line, at).scopes.includes("keyword.operator.flick"), `${at} in ${line}`);
    }
  }
  for (const word of ["echo", "todo"]) {
    const scopes = scopesFor(`let x = List.map .?${word} logs`, word);
    assert.ok(scopes.includes("variable.other.member.flick"), `${word}: ${JSON.stringify(scopes)}`);
  }
  // propagation then a field, and `?` after a path, stay as they were
  const question = "let c = user?.city";
  assert.ok(covering(question, question.indexOf("?")).scopes.includes("keyword.operator.flick"));
  assert.ok(scopesFor(question, "city").includes("variable.other.member.flick"));
  assert.ok(scopesFor(question, "user").includes("variable.other.flick"));
  const trailing = "let c = user.?city?";
  assert.ok(covering(trailing, trailing.length - 1).scopes.includes("keyword.operator.flick"));
  // a range before `?` is still a range
  const range = "let r = 0..?x";
  assert.equal(covering(range, range.indexOf("..")).text, "..");
});

test("`_` and numbered placeholders are placeholders; `_0`, `_01` and `_name` stay names", () => {
  const placeholder = "variable.language.placeholder.flick";
  for (const [line, at] of [
    ["let a = List.map (_1.width * _2.height) boxes", "_1"],
    ["let a = List.map (_1.width * _2.height) boxes", "_2"],
    ["let n = List.map _.name users", "_"],
    ["let n = List.find (_.?address) people", "_"],
    ["let d = List.map (_12 - _3) rows", "_12"],
    ["  | (_, b) -> b", "_"],
  ]) {
    assert.ok(scopesFor(line, at).includes(placeholder), `${at} in ${line}`);
  }
  assert.ok(scopesFor("let n = List.map _.name users", "name").includes("variable.other.member.flick"));
  for (const word of ["_0", "_01", "_1x", "_x1", "_name"]) {
    const scopes = scopesFor(`let y = ${word} + 1`, word);
    assert.ok(!scopes.includes(placeholder) && scopes.includes("variable.other.flick"), `${word}: ${JSON.stringify(scopes)}`);
  }
  // the operator of a section keeps its scope, unary minus and reversed operands included
  for (const [line, op] of [["let s = List.fold (+) 0 xs", "+"], ["let h = List.map (/ 2) xs", "/"], ["let t = List.map (10 /) xs", "/"], ["let l = List.map (- 1) xs", "-"]]) {
    assert.ok(scopesFor(line, op).includes("keyword.operator.flick"), line);
  }
});

test("a braced effect row begins only where `{` touches `->`", () => {
  const begin = new RegExp(grammar.repository["effect-row"].begin);
  assert.ok(begin.test("f : A ->{Log; E} B"));
  assert.ok(begin.test("f : A ->{} B"));
  assert.ok(!begin.test("f : A -> { x : Int }"));
  assert.ok(!begin.test("let g = fun x -> { a = 1 }"));
});

test("an arrow touching a named effect set or a term constructor stays an operator", () => {
  for (const [line, names] of [
    ["special_car : List Value ->EvalEffects Value", ["EvalEffects", "Value"]],
    ["f : A ->Sets.Held (List B)", ["Sets", "Held", "List", "B"]],
    ["let wrap = fun x ->Some x", ["Some"]],
  ]) {
    assert.ok(scopesFor(line, "->").includes("keyword.operator.flick"), line);
    for (const name of names) {
      assert.ok(scopesFor(line, name).includes("entity.name.type.flick"), name);
    }
  }
});

test("REPL-only `let!` highlights as a keyword for variable and pattern bindings", () => {
  const simple = "let! x = task { 42 }";
  assert.ok(scopesFor(simple, "let!").includes("keyword.other.flick"), simple);
  assert.ok(scopesFor(simple, "x").includes("variable.other.flick"), simple);

  const tuple = "let! (a, b) = pair";
  assert.ok(scopesFor(tuple, "let!").includes("keyword.other.flick"), tuple);
  assert.ok(scopesFor(tuple, "a").includes("variable.other.flick"), tuple);
  assert.ok(scopesFor(tuple, "b").includes("variable.other.flick"), tuple);

  const spaced = "let !x = 1";
  assert.ok(!tokenizeLine(spaced).some((t) => t.text === "let!"), spaced);
});

test("record spreads share ellipsis tokens without changing with handlers", () => {
  const source = "let value = { ...base; name = \"Ada\"; ...overrides }";
  const spreads = tokenizeLine(source).filter((token) => token.text === "...");
  assert.equal(spreads.length, 2);
  for (const token of spreads) assert.ok(token.scopes.includes("keyword.operator.flick"));
  assert.ok(scopesFor("try work () with | _ -> ()", "with").includes("keyword.control.flick"));
});

test("a char index is one character, and a loop label stays a label", () => {
  for (const char of ["'a'", "'🦌'", "'\\n'", "'\\u{1F98C}'"]) {
    const scopes = scopesFor(`type let C = [${char}]`, char);
    assert.ok(scopes.includes("constant.character.flick"), `${char}: ${JSON.stringify(scopes)}`);
  }
  assert.ok(scopesFor("'outer: loop { break 'outer }", "'outer").includes("entity.name.label.flick"));
});

test("provide lists keep layer names, service implementations and separators distinct", () => {
  const inline = "provide fake_terminal, File.node { run () }";
  for (const [word, scope] of [
    ["provide", "keyword.other.flick"], ["fake_terminal", "variable.other.flick"],
    ["File", "entity.name.type.flick"], ["node", "variable.other.member.flick"],
  ]) {
    assert.ok(scopesFor(inline, word).includes(scope), word);
  }
  for (const line of [inline, "  a,", "  S impl,"]) {
    assert.ok(scopesFor(line, ",").includes("punctuation.separator.flick"), line);
  }
  assert.ok(scopesFor("  S impl,", "impl").includes("variable.other.flick"));
});

test("clause functions highlight complete and incomplete rows", () => {
  const row = "  | return , Some x | Other x when x > 0 -> x";
  assert.ok(scopesFor(row, "return").includes("variable.other.flick"));
  for (const [word, scope] of [
    ["Some", "entity.name.type.flick"], [",", "punctuation.separator.flick"],
    ["when", "keyword.control.flick"], ["->", "keyword.operator.flick"],
  ]) {
    assert.ok(scopesFor(row, word).includes(scope), word);
  }
  assert.ok(scopesFor("(fun", "fun").includes("keyword.other.flick"));
  assert.ok(scopesFor("  | Some x,", ",").includes("punctuation.separator.flick"));
});

test("lambda shorthand keeps its parameter separate and leaves string escapes alone", () => {
  const call = "List.map (\\user -> user.email) users";
  assert.ok(scopesFor(call, "\\").includes("keyword.other.flick"));
  assert.ok(scopesFor(call, "user").includes("variable.other.flick"));
  assert.ok(scopesFor(call, "->").includes("keyword.operator.flick"));
  assert.ok(scopesFor('"\\n"', "\\").includes("string.quoted.double.flick"));
});

test("pressing Enter after fun or provide indents its rows", () => {
  const url = new URL("../language-configuration.json", import.meta.url);
  const pattern = new RegExp(JSON.parse(readFileSync(url, "utf8")).indentationRules.increaseIndentPattern);
  assert.match("let zip = fun", pattern);
  assert.match("let zip = \\", pattern);
  assert.match("xs |> List.map (fun", pattern);
  assert.doesNotMatch("let f = config.fun", pattern);
  assert.match("let run () = provide", pattern);
  assert.doesNotMatch("let f = Layer.provide", pattern);
});

test("local state blocks keep mut reserved while local is an ordinary name", () => {
  for (const source of ["mut { 42 }", "mut heap { 42 }"]) {
    assert.ok(scopesFor(source, "mut").includes("keyword.other.flick"));
  }
  assert.ok(!scopesFor("let x = local { value = 42 }", "local").includes("keyword.other.flick"));
});

test("mut s is one element of a row: its region ends at the next separator", () => {
  const local = grammar.repository["effect-row"].patterns[0];
  assert.ok(new RegExp(local.begin).test("mut s"));
  const end = new RegExp(local.end);
  for (const rest of ["; Full}", ", Async; E}", " | r}", "}"]) {
    assert.ok(end.test(rest), rest);
  }
  assert.ok(!end.test(" s"));
});
