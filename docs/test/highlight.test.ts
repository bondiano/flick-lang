import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createHighlighterCore } from "shiki/core";
import { createJavaScriptRegexEngine } from "shiki/engine/javascript";
import type { LanguageRegistration } from "shiki/core";
import darkPlus from "shiki/themes/dark-plus.mjs";
import { flickDark, flickLight } from "../src/styles/code-themes.mjs";
import { highlight, loadHighlighting } from "../src/playground/highlight.ts";

const grammar = JSON.parse(readFileSync(new URL("../../editors/vscode/syntaxes/flick.tmLanguage.json", import.meta.url), "utf8")) as LanguageRegistration;
const flnGrammar = JSON.parse(readFileSync(new URL("../../editors/vscode/syntaxes/fln.tmLanguage.json", import.meta.url), "utf8")) as LanguageRegistration;

test("interpolated expressions use code colours in both site themes and the playground", async () => {
  const highlighter = await createHighlighterCore({
    engine: createJavaScriptRegexEngine(),
    themes: [flickLight, flickDark],
    langs: [{ ...grammar, name: "flick" }],
  });
  // Compile the lazy grammar before timing-sensitive tokenization, as in loadHighlighting.
  highlighter.codeToTokensBase(String.raw`"value \{x}"`, { lang: "flick", theme: flickLight.name, tokenizeTimeLimit: 0 });
  const source = String.raw`let label = "Pokémon \{pokemon.name} (#\{if ready then 1 else 2}): \{String.join ", " { types = ["electric"] }.types}; \{"nested \{pokemon.id}"} done"`;
  try {
    for (const theme of [flickLight, flickDark]) {
      const tokens = highlighter.codeToTokensBase(source, { lang: "flick", theme: theme.name }).flat();
      const colour = (word: string): string | undefined => {
        const at = source.indexOf(word);
        assert.ok(at >= 0, word);
        return tokens.find(token => token.offset <= at && at < token.offset + token.content.length)?.color;
      };
      assert.equal(colour("pokemon.name"), theme.fg.toUpperCase(), theme.name);
      assert.equal(colour("ready"), theme.fg.toUpperCase(), theme.name);
      assert.equal(colour("pokemon.id"), theme.fg.toUpperCase(), theme.name);
      assert.notEqual(colour("if ready"), colour("Pokémon"), theme.name);
      assert.notEqual(colour("1 else"), colour("Pokémon"), theme.name);
      assert.equal(colour("electric"), colour("Pokémon"), theme.name);
      assert.equal(colour("nested"), colour("Pokémon"), theme.name);
      assert.equal(colour("done"), colour("Pokémon"), theme.name);
      assert.notEqual(colour("\\{pokemon.name"), colour("Pokémon"), theme.name);
    }
  } finally {
    highlighter.dispose();
  }

  await loadHighlighting();
  const text = `${source}\r\n\r\n${String.raw`let raw = r"literal \{pokemon.name}"`}\r\n`;
  const tokens = highlight(text, "flick");
  assert.equal(tokens.map(token => token.text).join(""), text);
  const classAt = (word: string, last = false): string | undefined => {
    const at = last ? text.lastIndexOf(word) : text.indexOf(word);
    let offset = 0;
    for (const token of tokens) {
      offset += token.text.length;
      if (offset > at) return token.class_name;
    }
    return undefined;
  };
  assert.equal(classAt("Pokémon"), "fp-token-string");
  assert.equal(classAt("pokemon.name"), "");
  assert.equal(classAt("ready"), "");
  assert.equal(classAt("pokemon.id"), "");
  assert.equal(classAt("if ready"), "fp-token-keyword");
  assert.equal(classAt("electric"), "fp-token-string");
  assert.equal(classAt("done"), "fp-token-string");
  assert.equal(classAt("pokemon.name", true), "fp-token-string");
  assert.notEqual(classAt("\\{pokemon.name"), "fp-token-string");
});

test("interpolation uses standard embedded scopes in VS Code themes", async () => {
  const highlighter = await createHighlighterCore({
    engine: createJavaScriptRegexEngine(),
    themes: [darkPlus],
    langs: [{ ...grammar, name: "flick" }],
  });
  try {
    highlighter.codeToTokensBase(String.raw`"value \{x}"`, { lang: "flick", theme: darkPlus.name, tokenizeTimeLimit: 0 });
    const source = String.raw`"hello \{name} \{if ready then count else 0} done"`;
    const tokens = highlighter.codeToTokensBase(source, { lang: "flick", theme: darkPlus.name }).flat();
    const colour = (word: string): string | undefined => {
      const at = source.indexOf(word);
      return tokens.find(token => token.offset <= at && at < token.offset + token.content.length)?.color;
    };
    const code = highlighter.codeToTokensBase("name", { lang: "flick", theme: darkPlus.name })[0][0];
    assert.equal(colour("name"), code.color);
    assert.notEqual(colour("name"), colour("hello"));
    assert.notEqual(colour("\\{"), colour("hello"));
    assert.equal(colour("hello"), colour("done"));
  } finally {
    highlighter.dispose();
  }
});

test("a projection scopes each field as a member, including contextual labels", async () => {
  const highlighter = await createHighlighterCore({
    engine: createJavaScriptRegexEngine(),
    themes: [],
    langs: [{ ...grammar, name: "flick" }],
  });
  try {
    const language = highlighter.getLanguage("flick");
    let line = "let rows = List.map .{ id; /* } */ email";
    let result = language.tokenizeLine(line, null);
    const scopes = (word: string): readonly string[] => {
      const at = line.indexOf(word);
      assert.ok(at >= 0, word);
      return result.tokens.find(t => t.startIndex <= at && at < t.endIndex)?.scopes ?? [];
    };
    assert.ok(scopes(".{").includes("keyword.operator.flick"));
    assert.ok(scopes("id").includes("variable.other.member.flick"));
    assert.ok(scopes("email").includes("variable.other.member.flick"));
    line = "  catch; orelse } users";
    result = language.tokenizeLine(line, result.ruleStack);
    assert.ok(scopes("catch").includes("variable.other.member.flick"));
    assert.ok(scopes("orelse").includes("variable.other.member.flick"));
    assert.ok(scopes("users").includes("variable.other.flick"));
    line = "import Prefix.{A, B}";
    result = language.tokenizeLine(line, result.ruleStack);
    assert.ok(scopes("A").includes("entity.name.type.flick"));
  } finally {
    highlighter.dispose();
  }
});

test("CLI clauses and parameter names are scoped without leaking through nested braces", async () => {
  const highlighter = await createHighlighterCore({
    engine: createJavaScriptRegexEngine(),
    themes: [],
    langs: [{ ...grammar, name: "flick" }],
  });
  try {
    const language = highlighter.getLanguage("flick");
    let result = language.tokenizeLine('let command = cli "plan" {', null);
    const scopes = (line: string, word: string): readonly string[] => {
      result = language.tokenizeLine(line, result.ruleStack);
      const at = line.indexOf(word);
      assert.ok(at >= 0, word);
      const token = result.tokens.find((token) => token.startIndex <= at && at < token.endIndex);
      assert.ok(token, `${word} in ${line}`);
      return token.scopes;
    };
    assert.ok(scopes('  description "Plan tasks"', "description").includes("keyword.other.flick"));
    assert.ok(scopes('  flag overhead "o" : Option Number', "overhead").includes("variable.parameter.flick"));
    assert.ok(scopes("  arg tasks : List String", "tasks").includes("variable.parameter.flick"));
    assert.ok(scopes("  handle fun { overhead; tasks } ->", "handle").includes("keyword.other.flick"));
    assert.ok(scopes("    let options = { flag = overhead }", "flag").includes("variable.other.flick"));
    assert.ok(scopes("    ignore (options, tasks)", "tasks").includes("variable.other.flick"));
    scopes("}", "}");
    assert.ok(scopes("let value = description", "description").includes("variable.other.flick"));
    assert.ok(scopes('let group = cli "tool" { subcommand command }', "subcommand").includes("keyword.other.flick"));
    assert.ok(scopes("let member = Cli.flag", "flag").includes("variable.other.member.flick"));
  } finally {
    highlighter.dispose();
  }
});

test("plugin heads in imports and server functions are scoped, `cli` elsewhere is a name", async () => {
  const highlighter = await createHighlighterCore({
    engine: createJavaScriptRegexEngine(),
    themes: [],
    langs: [{ ...grammar, name: "flick" }],
  });
  try {
    const language = highlighter.getLanguage("flick");
    const scopes = (line: string, word: string): readonly string[] => {
      const result = language.tokenizeLine(line, null);
      const at = line.indexOf(word);
      assert.ok(at >= 0, word);
      const token = result.tokens.find((token) => token.startIndex <= at && at < token.endIndex);
      assert.ok(token, `${word} in ${line}`);
      return token.scopes;
    };
    const imported = "import Pairs exposing (Pair, plugin pairs)";
    assert.ok(scopes(imported, "plugin").includes("keyword.other.flick"));
    assert.ok(scopes(imported, "pairs").includes("entity.name.function.macro.flick"));
    assert.ok(scopes("server fn ping n = n", "fn").includes("keyword.other.flick"));
    assert.ok(!scopes("let tool = cli", "cli").includes("keyword.other.flick"));
  } finally {
    highlighter.dispose();
  }
});

test("the two parts of an arrow's row have their own scopes, and names in them keep theirs", async () => {
  const highlighter = await createHighlighterCore({
    engine: createJavaScriptRegexEngine(),
    themes: [],
    langs: [{ ...grammar, name: "flick" }],
  });
  try {
    const language = highlighter.getLanguage("flick");
    const line = "load : UserId ->{Users, Log {a}; NotFound} (Unit ->{; Other} View) ->{mut heap} Unit";
    const { tokens } = language.tokenizeLine(line, null);
    const scopes = (word: string): readonly string[] => {
      const start = line.indexOf(word);
      return tokens.find((token) => token.startIndex <= start && start < token.endIndex)?.scopes ?? [];
    };
    assert.ok(scopes("Users").includes("meta.effect-row.needs.flick"));
    assert.ok(scopes("Users").includes("entity.name.type.flick"));
    assert.ok(scopes("Log").includes("meta.effect-row.needs.flick"));
    assert.ok(scopes("NotFound").includes("meta.effect-row.fails.flick"));
    assert.ok(!scopes("NotFound").includes("meta.effect-row.needs.flick") || scopes("NotFound").indexOf("meta.effect-row.fails.flick") > scopes("NotFound").indexOf("meta.effect-row.needs.flick"));
    assert.ok(scopes("Other").includes("meta.effect-row.fails.flick"));
    assert.ok(scopes("mut").includes("keyword.other.flick"));
    assert.ok(scopes("heap").includes("meta.effect-row.local.flick"));
    assert.ok(scopes("heap").includes("variable.other.flick"));
    assert.ok(!scopes("UserId").some((scope) => scope.startsWith("meta.effect-row")));
    assert.ok(!scopes("View").some((scope) => scope.startsWith("meta.effect-row")));
  } finally {
    highlighter.dispose();
  }
});

test("a service-only arrow ends its scope without a semicolon", async () => {
  const highlighter = await createHighlighterCore({
    engine: createJavaScriptRegexEngine(),
    themes: [],
    langs: [{ ...grammar, name: "flick" }],
  });
  try {
    const language = highlighter.getLanguage("flick");
    const line = "load : Unit ->{Async, Log | r} Result";
    const { tokens } = language.tokenizeLine(line, null);
    const scopes = (word: string): readonly string[] => {
      const at = line.indexOf(word);
      return tokens.find((token) => token.startIndex <= at && at < token.endIndex)?.scopes ?? [];
    };
    for (const word of ["Async", "Log", "r}"]) {
      assert.ok(scopes(word).includes("meta.effect-row.needs.flick"));
      assert.ok(!scopes(word).includes("meta.effect-row.fails.flick"));
    }
    assert.ok(!scopes("Result").some((scope) => scope.startsWith("meta.effect-row")));
  } finally {
    highlighter.dispose();
  }
});

test("a hole of a string is code, and a brace in it does not close the hole", async () => {
  const highlighter = await createHighlighterCore({
    engine: createJavaScriptRegexEngine(),
    themes: [],
    langs: [{ ...grammar, name: "flick" }],
  });
  try {
    const language = highlighter.getLanguage("flick");
    const line = 'let s = "total \\{sum { a = 1 }.a} for \\{"x"} and \\{(\\x -> x * x) 3} done"';
    const { tokens } = language.tokenizeLine(line, null);
    const scopes = (word: string): readonly string[] => {
      const start = line.indexOf(word);
      assert.ok(start >= 0, word);
      return tokens.find((token) => token.startIndex <= start && start < token.endIndex)?.scopes ?? [];
    };
    assert.ok(scopes("total").includes("string.quoted.double.flick"));
    assert.ok(!scopes("total").includes("meta.interpolation.flick"));
    assert.ok(scopes("\\{sum").includes("punctuation.section.embedded.begin.flick"));
    assert.ok(scopes("sum").includes("meta.interpolation.flick"));
    assert.ok(scopes(".a}").includes("meta.interpolation.flick"));
    assert.ok(scopes(" for").includes("string.quoted.double.flick"));
    assert.ok(!scopes(" for").includes("meta.interpolation.flick"));
    assert.ok(scopes("\\x").includes("keyword.other.flick"));
    assert.ok(scopes("x ->").includes("variable.other.flick"));
    assert.ok(scopes("done").includes("string.quoted.double.flick"));
    assert.ok(!scopes("done").includes("meta.interpolation.flick"));
    // a hole left open ends with its line, as the compiler reads it
    const open = language.tokenizeLine('let s = "a \\{b', null);
    const next = language.tokenizeLine("let t = 1", open.ruleStack);
    assert.ok(next.tokens.every((token) => !token.scopes.includes("string.quoted.double.flick")));
  } finally {
    highlighter.dispose();
  }
});

test("`let mut` declares a variable, not a function", async () => {
  const highlighter = await createHighlighterCore({
    engine: createJavaScriptRegexEngine(),
    themes: [],
    langs: [{ ...grammar, name: "flick" }],
  });
  try {
    const language = highlighter.getLanguage("flick");
    const line = "  let mut total = n";
    const { tokens } = language.tokenizeLine(line, null);
    const scopes = (word: string): readonly string[] => {
      const start = line.indexOf(word);
      return tokens.find((token) => token.startIndex <= start && start < token.endIndex)?.scopes ?? [];
    };
    assert.ok(scopes("mut").includes("keyword.other.flick"));
    assert.ok(scopes("total").includes("variable.other.flick"));
    assert.ok(!scopes("total").includes("entity.name.function.flick"));
  } finally {
    highlighter.dispose();
  }
});

test("loop and while keep ordinary-name highlighting outside loop syntax", async () => {
  const highlighter = await createHighlighterCore({ engine: createJavaScriptRegexEngine(), themes: [], langs: [{ ...grammar, name: "flick" }] });
  try {
    const language = highlighter.getLanguage("flick");
    for (const [line, word, keyword] of [
      ["let saved = loop", "loop", false],
      ["let saved = while", "while", false],
      ["let f while = (while true, do { pure () })", "while", false],
      ["loop { break }", "loop", true],
      ["while ready do { continue }", "while", true],
    ] as const) {
      const at = line.lastIndexOf(word);
      const scopes = language.tokenizeLine(line, null).tokens.find(t => t.startIndex <= at && at < t.endIndex)?.scopes ?? [];
      assert.equal(scopes.includes("keyword.control.flick"), keyword, line);
    }
  } finally { highlighter.dispose(); }
});

test("`<|`, `>>` and `<<` are one operator each", async () => {
  const highlighter = await createHighlighterCore({
    engine: createJavaScriptRegexEngine(),
    themes: [],
    langs: [{ ...grammar, name: "flick" }],
  });
  try {
    const language = highlighter.getLanguage("flick");
    const line = "let h = f <| g >> k << m |> n";
    const { tokens } = language.tokenizeLine(line, null);
    for (const op of ["<|", ">>", "<<", "|>"]) {
      const at = line.indexOf(op);
      const token = tokens.find((t) => t.startIndex === at);
      assert.ok(token, op);
      assert.equal(token.endIndex, at + 2, op);
      assert.ok(token.scopes.includes("keyword.operator.flick"), op);
    }
  } finally { highlighter.dispose(); }
});

test("effect, sql, and contextual keywords obey word boundaries in Shiki", async () => {
  const highlighter = await createHighlighterCore({
    engine: createJavaScriptRegexEngine(),
    themes: [],
    langs: [{ ...grammar, name: "flick" }],
  });
  try {
    const language = highlighter.getLanguage("flick");
    const scopes = (line: string, word: string): readonly string[] => {
      const result = language.tokenizeLine(line, null);
      const at = line.indexOf(word);
      assert.ok(at >= 0, word);
      const token = result.tokens.find((t) => t.startIndex <= at && at < t.endIndex);
      assert.ok(token, `${word} in ${line}`);
      return token.scopes;
    };

    assert.ok(scopes("effect Emit a =", "effect").includes("keyword.other.flick"));
    assert.ok(scopes("  tail ping : Unit ->{} Unit", "tail").includes("keyword.other.flick"));
    assert.ok(scopes("  abort throw : forall b. String ->{} b", "abort").includes("keyword.other.flick"));
    assert.ok(scopes("  control emit : a ->{} Unit", "control").includes("keyword.other.flick"));
    assert.ok(scopes("  | return () -> []", "return").includes("keyword.control.flick"));
    assert.ok(scopes("let q = sql params { from u in Users }", "sql").includes("keyword.other.flick"));
    assert.ok(scopes('sql table Users "users" {', "sql").includes("keyword.other.flick"));
    assert.ok(scopes("let c = codec Profile.schema {", "codec").includes("keyword.other.flick"));
    assert.ok(scopes("type Box = exists A : Type. A", "exists").includes("keyword.other.flick"));
    assert.ok(scopes("do { a <- x and b <- y; pure (a, b) }", "and").includes("keyword.other.flick"));
    assert.ok(scopes("type alias UserId = String", "alias").includes("keyword.other.flick"));
    assert.ok(scopes("opaque unboxed type Token = Token String", "unboxed").includes("keyword.other.flick"));

    for (const [line, word] of [
      ["let sql_query = 1", "sql_query"],
      ["let abort_flag = true", "abort_flag"],
      ["let returning_value = 1", "returning_value"],
      ["let tail_call : Int = 1", "tail_call"],
      ["let control_flow : Int = 1", "control_flow"],
      ["let effect_id = 1", "effect_id"],
      ["  | return -> 0", "return"],
      ["let x = row.sql", "sql"],
      ["let x = row.abort", "abort"],
    ] as const) {
      assert.ok(!scopes(line, word).some((s) => s.startsWith("keyword.")), `${word} in ${line}`);
    }
  } finally { highlighter.dispose(); }
});

test("fln blocks highlight comments, strings without interpolation, suffixes, records, and constructors", async () => {
  const highlighter = await createHighlighterCore({
    engine: createJavaScriptRegexEngine(),
    themes: [flickLight, flickDark],
    langs: [{ ...flnGrammar, name: "fln" }],
  });
  try {
    const language = highlighter.getLanguage("fln");
    const sample = 'App.Config { host = "no \\{interp}"; port = 8080u16; ratio = 1.5f32; big = 10n; raw = r#"hi"#; ok = true; unit = () } // note';
    const { tokens } = language.tokenizeLine(sample, null);
    const scopes = (word: string): readonly string[] => {
      const at = sample.indexOf(word);
      assert.ok(at >= 0, word);
      return tokens.find((t) => t.startIndex <= at && at < t.endIndex)?.scopes ?? [];
    };
    assert.ok(scopes("App").includes("entity.name.type.fln"));
    assert.ok(scopes("Config").includes("entity.name.type.fln"));
    assert.ok(scopes("host").includes("variable.other.member.fln"));
    assert.ok(scopes("\\{").includes("invalid.illegal.escape.fln"));
    assert.ok(!scopes("interp").includes("meta.interpolation.flick"));
    assert.ok(scopes("8080u16").includes("constant.numeric.fln"));
    assert.ok(scopes("1.5f32").includes("constant.numeric.fln"));
    assert.ok(scopes("10n").includes("constant.numeric.fln"));
    assert.ok(scopes("hi").includes("string.quoted.other.raw.fln"));
    assert.ok(scopes("true").includes("constant.language.boolean.fln"));
    assert.ok(scopes("()").includes("constant.language.unit.fln"));
    assert.ok(scopes("// note").includes("comment.line.double-slash.fln"));
  } finally {
    highlighter.dispose();
  }

  await loadHighlighting();
  const text = '// header\nApp.Config { host = "localhost"; port = 8080u16 }\n';
  const tokens = highlight(text, "fln");
  assert.equal(tokens.map((t) => t.text).join(""), text);
  assert.ok(tokens.some((t) => t.text.includes("// header") && t.class_name === "fp-token-comment"));
  assert.ok(tokens.some((t) => t.text === "App" && t.class_name === "fp-token-keyword"));
  assert.ok(tokens.some((t) => t.text.includes("localhost") && t.class_name === "fp-token-string"));
  assert.ok(tokens.some((t) => t.text === "8080u16" && t.class_name === "fp-token-string"));
});

test("playground highlights TypeScript .d.ts declarations", async () => {
  await loadHighlighting();
  const dts = [
    "// generated",
    'import type { EffectValue as $Effect } from "@flick-lang/runtime";',
    'export declare const main: (arg: undefined) => $Effect<undefined, never, never>;',
    "",
  ].join("\n");
  const tokens = highlight(dts, "typescript");
  assert.equal(tokens.map((t) => t.text).join(""), dts);
  assert.ok(tokens.some((t) => t.text.includes("// generated") && t.class_name === "fp-token-comment"));
  assert.ok(tokens.some((t) => t.text === "import" && t.class_name === "fp-token-keyword"));
  assert.ok(tokens.some((t) => t.text === "declare" && t.class_name === "fp-token-keyword"));
  assert.ok(tokens.some((t) => t.text.includes("@flick-lang/runtime") && t.class_name === "fp-token-string"));
});
