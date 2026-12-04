import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import { prepareConsumer } from "./consumer.mjs";
import { checkEditor } from "./editor-check.mjs";

const repo = path.resolve(import.meta.dirname, "../..");
const binary = path.resolve(process.env.FLICK_BIN ?? path.join(repo, "target/debug/flick"));
const supplied = process.argv.slice(2);
assert.ok(supplied.length === 0 || supplied.length === 2, "Usage: node check.mjs [rust.wasm flick.wasm]");
const [rust, flick] = supplied.length ? supplied : [
  path.join(repo, "target/wasm32-wasip2/release/flick_example_typed_dsl.wasm"),
  path.join(import.meta.dirname, "plugin/flick/dist/component.wasm"),
];
const digest = (file) => createHash("sha256").update(readFileSync(file)).digest("hex");
assert.notEqual(digest(rust), digest(flick), "The two implementations must supply different components");

// CLI diagnostic offsets count UTF-8 bytes. LSP coordinates count UTF-16 units.
function rangeOf(source, fragment) {
  const index = source.indexOf(fragment);
  assert.notEqual(index, -1, fragment);
  const start = Buffer.byteLength(source.slice(0, index));
  return { start, end: start + Buffer.byteLength(fragment) };
}

async function verify(root, component) {
  const app = prepareConsumer(root, component);
  const file = path.join(app, "src/Main.fl");
  const original = readFileSync(file, "utf8");
  const env = {
    ...process.env,
    FLICK_STD_PATH: path.resolve(process.env.FLICK_STD_PATH ?? path.join(repo, "packages/std")),
    XDG_CACHE_HOME: path.join(root, "cache"),
    FLICK_STORE: path.join(root, "store"),
    FLICK_WASMTIME_CACHE_DIR: path.join(root, "wasmtime"),
  };
  function invoke(...args) {
    const result = spawnSync(binary, ["--offline", ...args], { cwd: app, env, encoding: "utf8" });
    if (result.error) throw result.error;
    return result;
  }

  function run(source, expected) {
    writeFileSync(file, source);
    const result = invoke("run");
    assert.equal(result.status, 0, result.stderr);
    assert.equal(result.stdout.trim(), expected);
  }

  run(original, "Ok 42");
  await checkEditor(binary, env, app, original);
  run(original.replace("positive 42", "positive 0"), "Err NotPositive");
  run(original.replace("let answer = validate { positive 42 }", "let answer =\n  let positive = 21\n  validate { positive (positive * 2) }"), "Ok 42");

  for (const [body, code, message, span] of [
    ["negative 42", "validation/V001", "expected `positive` followed by an Int expression", "negative"],
    ['positive "💫"', "FLICK-T003", "expected `Int`, found `String`", '"💫"'],
    ["positive (", "FLICK-S007", "expected an expression, found end of file", "positive ("],
    ["positive 42, 43", "validation/V001", "expected one expression", "validate { positive 42, 43 }"],
  ]) {
    const source = original.replace("positive 42", body);
    writeFileSync(file, source);
    const result = invoke("check", "--diagnostics", "json");
    assert.equal(result.status, 1, result.stderr);
    const errors = result.stderr.trim().split("\n").map((line) => JSON.parse(line))
      .filter((diagnostic) => diagnostic.severity === "error");
    assert.equal(errors.length, 1, result.stderr);
    const [error] = errors;
    assert.equal(error.code, code);
    assert.equal(error.message, message);
    assert.equal(error.path.replaceAll("\\", "/"), "src/Main.fl");
    const expected = rangeOf(source, span);
    assert.deepEqual(error.range, code === "FLICK-S007" ? { start: expected.end, end: expected.end } : expected);
    if (code === "FLICK-T003") {
      assert.deepEqual(error.related.map((note) => ({ ...note, path: note.path.replaceAll("\\", "/") })), [{
        path: "src/Main.fl",
        range: rangeOf(source, `validate { ${body} }`),
        message: "`PositiveDsl.positive` takes `Int` as its 1st argument",
      }]);
    }
  }
}

const tmp = path.join(repo, "target/tmp");
mkdirSync(tmp, { recursive: true });
const root = mkdtempSync(path.join(tmp, "typed-dsl-"));
try {
  for (const [language, component] of [["Rust", rust], ["Flick", flick]]) {
    await verify(path.join(root, language), component);
    console.log(`${language} passed validation, diagnostic, source range, completion and hover checks`);
  }
} finally {
  rmSync(root, { force: true, recursive: true });
}
