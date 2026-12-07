import assert from "node:assert/strict";
import { test } from "node:test";

import * as CoreString from "@flick-lang/runtime/core/String";
import { intParse as coreIntParse } from "@flick-lang/runtime/core/text";
import { EQ } from "@flick-lang/runtime/core/data";
import * as EffectString from "../src/effect/String.ts";
import { intParse as effectIntParse } from "../src/stdlib/text.ts";
import { tag } from "@flick-lang/runtime/tags";
import { type Case, counts, each, finite, indices, none, plain, registerParityTests, some } from "./core-parity.ts";

// oxlint-disable typescript/no-unsafe-call, typescript/no-unsafe-member-access, typescript/no-unsafe-return

const texts = ["", "a", "abc", "  hi  ", "a\nb\r\nc\rd\n", "\n", "\r\n\r\n", "x\n", "😀é", "İstanbul", "ß"];
const words = [
  "",
  "fooBar",
  "FooBar",
  "foo_bar",
  "foo-bar baz",
  "XMLHttpRequest",
  "version2Api",
  "v2",
  "__",
  "_a_b",
  "a__b",
  "_",
  "___",
  "already_snake_",
  "  --  ",
  "ABC123def",
];
const nfc = (name: string) => ({ _tag: tag(`String.NormalForm.${name}`) });

const stringCases: Record<string, Array<Case>> = {
  trim: each(texts, (s) => (m) => m.trim(s)),
  trimStart: each(texts, (s) => (m) => m.trimStart(s)),
  trimEnd: each(texts, (s) => (m) => m.trimEnd(s)),
  length: each(texts, (s) => (m) => m.length(s)),
  isNonEmpty: each(texts, (s) => (m) => m.isNonEmpty(s)),
  flickSplit: each(["", ",", "a", "b"], (sep) => (m) => texts.concat(["a,b,,c", "ba"]).map((s) => m.flickSplit(sep, s))),
  flickIncludes: each(["", "a", "bc", "z"], (p) => (m) => texts.map((s) => m.flickIncludes(p, s))),
  flickStartsWith: each(["", "a", " "], (p) => (m) => texts.map((s) => m.flickStartsWith(p, s))),
  flickEndsWith: each(["", "c", "\n"], (p) => (m) => texts.map((s) => m.flickEndsWith(p, s))),
  flickIndexOf: each(["", "a", "b", "z"], (p) => (m) => texts.map((s) => m.flickIndexOf(p, s))),
  flickLastIndexOf: each(["", "a", "b", "z"], (p) => (m) => texts.map((s) => m.flickLastIndexOf(p, s))),
  toUpperCase: each(texts, (s) => (m) => m.toUpperCase(s)),
  toLowerCase: each(texts, (s) => (m) => m.toLowerCase(s)),
  flickToLocaleUpperCase: each(["en", "tr"], (l) => (m) => texts.map((s) => m.flickToLocaleUpperCase(l, s))),
  flickToLocaleLowerCase: each(["en", "tr"], (l) => (m) => texts.map((s) => m.flickToLocaleLowerCase(l, s))),
  capitalize: each(texts.concat(["élan", "😀x"]), (s) => (m) => m.capitalize(s)),
  uncapitalize: each(texts.concat(["ÉLAN", "ABC"]), (s) => (m) => m.uncapitalize(s)),
  flickSlice: each(indices, (a) => (m) => indices.map((b) => m.flickSlice(a, b, "abcdef"))),
  flickSubstring: each(indices, (a) => (m) => indices.map((b) => m.flickSubstring(a, b, "abcdef"))),
  flickTakeLeft: each(counts, (n) => (m) => texts.map((s) => m.flickTakeLeft(n, s))),
  flickTakeRight: each(counts, (n) => (m) => texts.map((s) => m.flickTakeRight(n, s))),
  flickAt: each(indices, (i) => (m) => texts.map((s) => m.flickAt(i, s))),
  flickCharAt: each(indices, (i) => (m) => texts.map((s) => m.flickCharAt(i, s))),
  flickCharCodeAt: each(indices, (i) => (m) => texts.map((s) => m.flickCharCodeAt(i, s))),
  flickCodePointAt: each(indices, (i) => (m) => texts.map((s) => m.flickCodePointAt(i, s))),
  flickLocaleCompare: each(["en", "sv", "de"], (l) => (m) =>
    [["a", "b"], ["b", "a"], ["a", "a"], ["ä", "z"], ["", "a"]].map(([x, y]) => m.flickLocaleCompare(l, x, y)),
  ),
  flickNormalize: each(["NFC", "NFD", "NFKC", "NFKD", "Other"], (f) => (m) =>
    ["é", "é", "ﬁ", ""].map((s) => m.flickNormalize(nfc(f), s)),
  ),
  flickPadStart: each(finite, (n) => (m) => ["", "ab"].map((s) => m.flickPadStart(n, "xy", s))),
  flickPadEnd: each(finite, (n) => (m) => ["", "ab"].map((s) => m.flickPadEnd(n, "xy", s))),
  flickRepeat: each(finite, (n) => (m) => texts.map((s) => m.flickRepeat(n, s))),
  flickLines: each(texts.concat(["\r", "a\r\n", "\n\n", "a\rb"]), (s) => (m) => m.flickLines(s)),
  flickLinesWithSeparators: each(texts.concat(["\r", "a\r\n", "\n\n"]), (s) => (m) => m.flickLinesWithSeparators(s)),
  stripMargin: each(["  |a\n  |b", "|x\r\n  y\n\t|z", "", "   ", "a|b"], (s) => (m) => m.stripMargin(s)),
  flickStripMarginWith: each(["#", "|"], (c) => (m) => ["  #a\n  |b", " #"].map((s) => m.flickStripMarginWith(c, s))),
  // legacy curried aliases kept for callers that still import them
  split: each(["", ",", "a", "b"], (sep) => (m) => texts.concat(["a,b,,c", "ba"]).map((s) => m.split(sep)(s))),
  includes: each(["", "a", "bc", "z"], (p) => (m) => texts.map((s) => m.includes(p)(s))),
  startsWith: each(["", "a", " "], (p) => (m) => texts.map((s) => m.startsWith(p)(s))),
  endsWith: each(["", "c", "\n"], (p) => (m) => texts.map((s) => m.endsWith(p)(s))),
  indexOf: each(["", "a", "b", "z"], (p) => (m) => texts.map((s) => m.indexOf(p)(s))),
  lastIndexOf: each(["", "a", "b", "z"], (p) => (m) => texts.map((s) => m.lastIndexOf(p)(s))),
  toLocaleUpperCase: each(["en", "tr"], (l) => (m) => texts.map((s) => m.toLocaleUpperCase(l)(s))),
  toLocaleLowerCase: each(["en", "tr"], (l) => (m) => texts.map((s) => m.toLocaleLowerCase(l)(s))),
  slice: each(indices, (a) => (m) => indices.map((b) => m.slice(a, b)("abcdef"))),
  substring: each(indices, (a) => (m) => indices.map((b) => m.substring(a, b)("abcdef"))),
  takeLeft: each(counts, (n) => (m) => texts.map((s) => m.takeLeft(n)(s))),
  takeRight: each(counts, (n) => (m) => texts.map((s) => m.takeRight(n)(s))),
  at: each(indices, (i) => (m) => texts.map((s) => m.at(i)(s))),
  charAt: each(indices, (i) => (m) => texts.map((s) => m.charAt(i)(s))),
  charCodeAt: each(indices, (i) => (m) => texts.map((s) => m.charCodeAt(i)(s))),
  codePointAt: each(indices, (i) => (m) => texts.map((s) => m.codePointAt(i)(s))),
  padStart: each(finite, (n) => (m) => ["", "ab"].map((s) => m.padStart(n, "xy")(s))),
  padEnd: each(finite, (n) => (m) => ["", "ab"].map((s) => m.padEnd(n, "xy")(s))),
  repeat: each(finite, (n) => (m) => texts.map((s) => m.repeat(n)(s))),
  stripMarginWith: each(["#", "|"], (c) => (m) => ["  #a\n  |b", " #"].map((s) => m.stripMarginWith(c)(s))),
  snakeToCamel: each(words, (s) => (m) => m.snakeToCamel(s)),
  snakeToPascal: each(words, (s) => (m) => m.snakeToPascal(s)),
  snakeToKebab: each(words, (s) => (m) => m.snakeToKebab(s)),
  camelToSnake: each(words, (s) => (m) => m.camelToSnake(s)),
  pascalToSnake: each(words, (s) => (m) => m.pascalToSnake(s)),
  kebabToSnake: each(words, (s) => (m) => m.kebabToSnake(s)),
  noCase: each(words, (s) => (m) => m.noCase(s)),
  pascalCase: each(words, (s) => (m) => m.pascalCase(s)),
  camelCase: each(words, (s) => (m) => m.camelCase(s)),
  constantCase: each(words, (s) => (m) => m.constantCase(s)),
  configCase: each(words, (s) => (m) => m.configCase(s)),
  kebabCase: each(words, (s) => (m) => m.kebabCase(s)),
  snakeCase: each(words, (s) => (m) => m.snakeCase(s)),
};

registerParityTests([
  { module: "String", files: ["String.fl"], core: CoreString, effect: EffectString, cases: stringCases },
]);

test("core/String.flickLocaleCompare gives Prelude orderings", () => {
  assert.equal(CoreString.flickLocaleCompare("en", "a", "a"), EQ);
});

test("intParse in both runtime and effect-ts obeys the ECMAScript whitespace contract", () => {
  const accepted: ReadonlyArray<readonly [string, number]> = [
    ["36", 36],
    ["+36", 36],
    ["-36", -36],
    ["-0", 0],
    ["+0", 0],
    [" \t\n\v\f\r 36 \r\f\v\n\t ", 36],
    ["\uFEFF36\u00A0", 36],
    ["\u00A036\uFEFF", 36],
    ["\uFEFF-0\u00A0", 0],
    ["-2147483648", -2147483648],
    ["2147483647", 2147483647],
  ];
  const rejected = [
    "",
    "   ",
    "+",
    "-",
    "\u008536",
    "36\u0085",
    "\u180E36",
    "\u200B36",
    "3 6",
    "3\u00A06",
    "3\uFEFF6",
    "+ 36",
    "- 36",
    "-2147483649",
    "2147483648",
    "4.5",
  ];
  for (const [label, fn] of [
    ["runtime", coreIntParse],
    ["effect-ts", effectIntParse],
  ] as const) {
    for (const [input, want] of accepted) {
      const got = fn(input);
      assert.deepStrictEqual(plain(got), some(want), `${label} ${JSON.stringify(input)}`);
      if (want === 0 && got._tag === "Some") {
        assert.equal(Object.is(got.value, 0), true, `${label} normalized zero ${JSON.stringify(input)}`);
      }
    }
    for (const input of rejected) {
      assert.deepStrictEqual(plain(fn(input)), none, `${label} ${JSON.stringify(input)}`);
    }
  }
});
