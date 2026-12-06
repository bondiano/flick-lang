import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { delimiter, join } from "node:path";
import { fileURLToPath } from "node:url";
import test from "node:test";

const script = fileURLToPath(new URL("./index.mjs", import.meta.url));
const metadataName = "__wasm_bindgen_unstable";
const leb = (value) => {
  const bytes = [];
  do {
    const next = value & 127;
    value >>>= 7;
    bytes.push(next | (value ? 128 : 0));
  } while (value);
  return bytes;
};
const text = (value) => [...leb(Buffer.byteLength(value)), ...Buffer.from(value)];
const section = (id, bytes) => [id, ...leb(bytes.length), ...bytes];
const fixture = (metadata = true, rightFactor = 7) => {
  // By default both exports call an observable import, then compute 6 * 7. Deduplication
  // merges their identical bodies; size optimization also folds the product.
  const body = [0, 0x10, 0, 0x1a, 0x41, 6, 0x41, 7, 0x6c, 0x0b];
  const rightBody = [0, 0x10, 0, 0x1a, 0x41, 6, 0x41, rightFactor, 0x6c, 0x0b];
  return Buffer.from([
    0, 97, 115, 109, 1, 0, 0, 0,
    ...section(1, [1, 0x60, 0, 1, 0x7f]),
    ...section(2, [1, ...text("env"), ...text("touch"), 0, 0]),
    ...section(3, [2, 0, 0]),
    ...section(7, [2, ...text("left"), 0, 1, ...text("right"), 0, 2]),
    ...section(10, [2, ...leb(body.length), ...body, ...leb(rightBody.length), ...rightBody]),
    ...(metadata ? section(0, [...text(metadataName), 1, 2, 3, 4]) : []),
  ]);
};
const temporary = (t) => {
  const directory = mkdtempSync(join(tmpdir(), "flick-wasm-opt-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  return directory;
};

test("size optimization preserves exports, import effects and bindgen metadata", (t) => {
  const directory = temporary(t);
  const file = join(directory, "compiler.wasm");
  const deduplicated = join(directory, "deduplicated.wasm");
  const before = fixture();
  writeFileSync(file, before);
  execFileSync("wasm-opt", [file, "--duplicate-function-elimination", "--converge",
    "--strip-debug", "--strip-producers", "-o", deduplicated]);
  execFileSync(process.execPath, [script, file]);
  const after = readFileSync(file);
  assert.ok(after.length < readFileSync(deduplicated).length,
    "optimize instructions beyond duplicate elimination");
  const module = new WebAssembly.Module(after);
  const original = new WebAssembly.Module(before);
  assert.deepEqual(WebAssembly.Module.imports(module), WebAssembly.Module.imports(original));
  assert.deepEqual(WebAssembly.Module.exports(module), WebAssembly.Module.exports(original));
  assert.deepEqual(WebAssembly.Module.customSections(module, metadataName),
    WebAssembly.Module.customSections(original, metadataName));
  let calls = 0;
  const { exports } = new WebAssembly.Instance(module, { env: { touch: () => ++calls } });
  assert.equal(exports.left(), 42);
  assert.equal(exports.right(), 42);
  assert.equal(calls, 2);
});

test("similar functions keep distinct constants and observable import calls", (t) => {
  const file = join(temporary(t), "compiler.wasm");
  writeFileSync(file, fixture(true, 8));
  execFileSync(process.execPath, [script, file]);
  let calls = 0;
  const module = new WebAssembly.Module(readFileSync(file));
  const { exports } = new WebAssembly.Instance(module, { env: { touch: () => ++calls } });
  assert.equal(exports.left(), 42);
  assert.equal(exports.right(), 48);
  assert.equal(calls, 2);
});

test("named functions have the same packaged order in either link order", (t) => {
  const directory = temporary(t);
  const left = "(func $alpha (result i32) (i32.mul (call $touch) (i32.const 6)))";
  const right = "(func $beta (result i32) (i32.add (call $touch) (i32.const 1)))";
  const outputs = [[left, right], [right, left]].map((bodies, i) => {
    const file = join(directory, `order-${i}.wasm`);
    const input = `(module (import "env" "touch" (func $touch (result i32)))
      ${bodies.join("\n")}
      (export "left" (func $alpha)) (export "right" (func $beta)))`;
    execFileSync("wasm-opt", ["-", "-g", "--quiet", "-o", file], { input });
    execFileSync(process.execPath, [script, file]);
    const bytes = readFileSync(file);
    const module = new WebAssembly.Module(bytes);
    const { exports } = new WebAssembly.Instance(module, { env: { touch: () => 7 } });
    assert.equal(exports.left(), 42);
    assert.equal(exports.right(), 8);
    return bytes;
  });
  assert.deepEqual(outputs[0], outputs[1]);
});

test("packaging keeps the function order of a stripped constant module", (t) => {
  const file = join(temporary(t), "stripped.wasm");
  const functions = Array.from({ length: 12 }, (_, i) =>
    `(func (export "value${i}") (result i32) (i32.const ${i}))`);
  execFileSync("wasm-opt", ["-", "-Oz", "--strip-debug", "--strip-producers", "-o", file], {
    input: `(module ${functions.join("\n")})`,
  });
  const before = readFileSync(file);
  execFileSync(process.execPath, [script, file]);
  assert.deepEqual(readFileSync(file), before);
});

test("lost bindgen metadata rejects the output without replacing the input", (t) => {
  const directory = temporary(t);
  const file = join(directory, "compiler.wasm");
  const output = join(directory, "without-metadata.wasm");
  const before = fixture();
  writeFileSync(file, before);
  writeFileSync(output, fixture(false));
  const optimizer = join(directory, "wasm-opt");
  writeFileSync(optimizer, `#!${process.execPath}\nimport { copyFileSync } from "node:fs";
if (process.argv.includes("--version")) console.log("wasm-opt version 133");
else copyFileSync(process.env.OPTIMIZER_OUTPUT, process.argv[process.argv.indexOf("-o") + 1]);
`, { mode: 0o755 });
  const result = spawnSync(process.execPath, [script, file], {
    encoding: "utf8",
    env: { ...process.env, PATH: `${directory}${delimiter}${process.env.PATH}`,
      OPTIMIZER_OUTPUT: output },
  });
  assert.notEqual(result.status, 0);
  assert.match(result.stderr, /metadata/);
  assert.deepEqual(readFileSync(file), before);
  assert.ok(!readdirSync(directory).some((name) => name.endsWith(".dedup")));
});

test("strips unused wit-bindgen component-type custom sections while keeping bindgen metadata", (t) => {
  const file = join(temporary(t), "compiler.wasm");
  const witName = "component-type:wit-bindgen:0.63.0:flick:backend@0.1.0:world";
  const withWit = Buffer.concat([
    fixture(true),
    Buffer.from(section(0, [...text(witName), 9, 8, 7, 6, 5])),
  ]);
  writeFileSync(file, withWit);
  execFileSync(process.execPath, [script, file]);
  const module = new WebAssembly.Module(readFileSync(file));
  assert.equal(WebAssembly.Module.customSections(module, witName).length, 0);
  assert.deepEqual(
    WebAssembly.Module.customSections(module, metadataName),
    WebAssembly.Module.customSections(new WebAssembly.Module(withWit), metadataName),
  );
});

test("rust v0 mangled functions are grouped deterministically by module path", (t) => {
  const directory = temporary(t);
  const f1 = "(func $_RNvMNtCs1234_5alpha3mod1a (result i32) (i32.mul (call $touch) (i32.const 3)))";
  const f2 = "(func $_RNvNtCs1234_5alpha3mod1b (result i32) (i32.add (call $touch) (i32.const 5)))";
  const f3 = "(func $_RNvMNtCs1234_4beta3mod1c (result i32) (i32.sub (call $touch) (i32.const 1)))";
  const outputs = [[f1, f3, f2], [f3, f2, f1]].map((bodies, i) => {
    const file = join(directory, `rust-v0-${i}.wasm`);
    const input = `(module (import "env" "touch" (func $touch (result i32)))
      ${bodies.join("\n")}
      (export "a" (func $_RNvMNtCs1234_5alpha3mod1a))
      (export "b" (func $_RNvNtCs1234_5alpha3mod1b))
      (export "c" (func $_RNvMNtCs1234_4beta3mod1c)))`;
    execFileSync("wasm-opt", ["-", "-g", "--quiet", "-o", file], { input });
    execFileSync(process.execPath, [script, file]);
    const bytes = readFileSync(file);
    const { exports } = new WebAssembly.Instance(new WebAssembly.Module(bytes), {
      env: { touch: () => 10 },
    });
    assert.equal(exports.a(), 30);
    assert.equal(exports.b(), 15);
    assert.equal(exports.c(), 9);
    return bytes;
  });
  assert.deepEqual(outputs[0], outputs[1]);
});
