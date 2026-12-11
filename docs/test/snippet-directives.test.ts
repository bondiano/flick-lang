import assert from "node:assert/strict";
import { test } from "node:test";
import { extractHoverSummary } from "../src/snippet/analyze.ts";
import { compiledOffsetToVisible, parseSnippetDirectives } from "../src/snippet/directives.ts";

test("cut directives hide lines while preserving 1:1 line positions in compiled source", () => {
  const src = [
    "module Main exposing (main)",
    "let hidden_before = 1",
    "// ---cut---",
    "let shown_a = hidden_before + 1",
    "let shown_b = shown_a + 1",
    "// ---cut-after---",
    "main : Unit -> Unit",
    "let main () = ()",
  ].join("\n");

  const parsed = parseSnippetDirectives(src);
  assert.equal(parsed.visibleLines.length, 2);
  assert.equal(parsed.visibleLines[0]?.text, "let shown_a = hidden_before + 1");
  assert.equal(parsed.visibleLines[0]?.originalLineNumber, 4);
  assert.equal(parsed.visibleLines[1]?.text, "let shown_b = shown_a + 1");
  assert.equal(parsed.visibleLines[1]?.originalLineNumber, 5);
  assert.ok(parsed.compiledSource.includes("let hidden_before = 1"));
  assert.ok(parsed.compiledSource.includes("let main () = ()"));
  assert.ok(!parsed.compiledSource.includes("---cut---"));
  assert.ok(!parsed.compiledSource.includes("---cut-after---"));

  const shownOffset = parsed.compiledSource.indexOf("shown_b");
  const mapped = compiledOffsetToVisible(parsed, shownOffset);
  assert.deepEqual(mapped, { visibleLine: 1, column: 4 });
  assert.equal(compiledOffsetToVisible(parsed, parsed.compiledSource.indexOf("hidden_before")), null);
});

test("type pin `// ^?` resolves column and UTF-16 compiled offset accurately", () => {
  const src = [
    "module Main exposing (f)",
    "let f () =",
    "  let текст = \"Привет\"",
    "  let value = текст",
    "  //  ^?",
    "  value",
  ].join("\n");

  const parsed = parseSnippetDirectives(src);
  assert.equal(parsed.visibleLines.length, 5);
  assert.equal(parsed.pins.length, 1);
  const pin = parsed.pins[0]!;
  assert.equal(pin.visibleLine, 3);
  assert.equal(pin.column, 6);
  assert.equal(parsed.compiledSource.slice(pin.compiledOffset, pin.compiledOffset + 5), "value");
});

test("rustdoc hidden `# ` lines are compiled without prefix and omitted from visible output", () => {
  const src = [
    "# module Main exposing (x)",
    "#",
    "let x = 42",
  ].join("\n");

  const parsed = parseSnippetDirectives(src);
  assert.equal(parsed.visibleLines.length, 1);
  assert.equal(parsed.visibleLines[0]?.text, "let x = 42");
  assert.equal(parsed.compiledSource, "module Main exposing (x)\n\nlet x = 42");
});

test("extractHoverSummary pulls concise type block out of compiler hover Markdown", () => {
  const md = "```flick\nload_greeting : Int ->{Users; NotFound} String\n```\n\nDefined in `Main`.";
  assert.equal(extractHoverSummary(md), "load_greeting : Int ->{Users; NotFound} String");
});
