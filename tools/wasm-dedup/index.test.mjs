import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { delimiter, join } from "node:path";
import { fileURLToPath } from "node:url";
import test from "node:test";

import { rustNameSortKey } from "./index.mjs";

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

for (const [profile, args] of [["compiler", []], ["vm", ["--vm"]]]) {
  test(`${profile} preserves distinct constants and observable import calls`, (t) => {
    const file = join(temporary(t), `${profile}.wasm`);
    writeFileSync(file, fixture(true, 8));
    execFileSync(process.execPath, [script, file, ...args]);
    let calls = 0;
    const module = new WebAssembly.Module(readFileSync(file));
    const { exports } = new WebAssembly.Instance(module, { env: { touch: () => ++calls } });
    assert.equal(exports.left(), 42);
    assert.equal(exports.right(), 48);
    assert.equal(calls, 2);
  });
}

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

test("compiler functions with the same signature stay together after imports", (t) => {
  const file = join(temporary(t), "signatures.wasm");
  const input = `(module (import "env" "touch" (func $touch (result i32)))
    (func $alpha (export "left") (result i32) (i32.mul (call $touch) (i32.const 6)))
    (func $beta (export "middle") (param i32) (result i32) (i32.sub (local.get 0) (call $touch)))
    (func $gamma (export "right") (result i32) (i32.add (call $touch) (i32.const 1))))`;
  execFileSync("wasm-opt", ["-", "-g", "--quiet", "-o", file], { input });
  execFileSync(process.execPath, [script, file]);
  const bytes = readFileSync(file);
  const index = (name) => {
    const entry = Buffer.from([...text(name), 0]);
    const start = bytes.indexOf(entry);
    assert.notEqual(start, -1);
    return bytes[start + entry.length];
  };
  assert.equal(Math.abs(index("left") - index("right")), 1);
  const { exports } = new WebAssembly.Instance(new WebAssembly.Module(bytes), {
    env: { touch: () => 7 },
  });
  assert.deepEqual([exports.left(), exports.middle(9), exports.right()], [42, 2, 8]);
});

test("frequently called functions keep a one-byte index across name sorting", (t) => {
  const file = join(temporary(t), "calls.wasm");
  // Alphabetical order alone puts $zzHot past the first 128 function indices.
  const cold = Array.from({ length: 130 }, (_, i) =>
    `(func $cold${i} (export "value${i}") (result i32) (i32.const ${i}))`);
  const input = `(module (import "env" "touch" (func $touch))
    ${cold.join("\n")}
    (func $zzHot (export "frequent") ${"(call $touch) ".repeat(8)})
    (func $run (export "run") ${"(call $zzHot) ".repeat(12)}))`;
  execFileSync("wasm-opt", ["-", "-g", "--quiet", "-o", file], { input });
  execFileSync(process.execPath, [script, file]);
  const bytes = readFileSync(file);
  const entry = Buffer.from([...text("frequent"), 0]); // export name and function kind
  const offset = bytes.indexOf(entry);
  assert.notEqual(offset, -1);
  assert.ok(bytes[offset + entry.length] < 128, "the function index fits in one LEB128 byte");
  let calls = 0;
  const { exports } = new WebAssembly.Instance(new WebAssembly.Module(bytes), {
    env: { touch: () => { calls++; } },
  });
  exports.run();
  assert.equal(calls, 96);
  assert.equal(exports.value129(), 129);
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

test("rustNameSortKey parses v0 segments, disambiguators, punycode, underscores, and backrefs", () => {
  assert.equal(rustNameSortKey("plain_symbol"), "plain_symbol");
  assert.equal(
    rustNameSortKey("_RNvMNtCs1234_5alpha3mod1a"),
    "alpha::mod::a|_RNvMNtCs1234_5alpha3mod1a",
  );
  assert.equal(
    rustNameSortKey("_RNvNtCs1234_5alpha3mod1b"),
    "alpha::mod::b|_RNvNtCs1234_5alpha3mod1b",
  );
  // Real inherent impl with backref B4_ and underscore-prefixed identifier 4__foo
  assert.equal(
    rustNameSortKey("_RNvMs0_NtCs9AbC_5alpha3modNtB4_3Bar4__foo"),
    "alpha::mod::Bar::_foo|_RNvMs0_NtCs9AbC_5alpha3modNtB4_3Bar4__foo",
  );
  // Punycode identifier prefix `u` and digit-prefixed identifier `2_1a`
  assert.equal(
    rustNameSortKey("_RNvCs1_5alphau7_foo_bar2_1a"),
    "alpha::foo_bar::1a|_RNvCs1_5alphau7_foo_bar2_1a",
  );
  // Generic instantiation with `i16` (`s`), constant `Kh2a_`, and lifetime `L0_`
  assert.equal(
    rustNameSortKey("_RINvNtCs12_4core3ops5applysKh2a_L0_E"),
    "core::ops::apply|_RINvNtCs12_4core3ops5applysKh2a_L0_E",
  );
  // Closure with `NC` and zero-length unnamed closure segment `s_0`
  assert.equal(
    rustNameSortKey("_RNvNCNvCs12_5alpha4main3runs_0"),
    "alpha::main::run|_RNvNCNvCs12_5alpha4main3runs_0",
  );
  // Invalid/unparseable _R symbol preserves fallback name
  assert.equal(rustNameSortKey("_R???"), "_R???");
  // Associated type projection `Y`, dyn trait `D` with lifetime binder `G`, extern ABI `FK`,
  // LLVM suffix, and truncated/overflow inputs never crash and preserve grouping
  assert.equal(
    rustNameSortKey("_RNvYNtCs1234_5alpha3FooNtCs1234_5alpha3Bar4quux"),
    "alpha::Foo::alpha::Bar::quux|_RNvYNtCs1234_5alpha3FooNtCs1234_5alpha3Bar4quux",
  );
  assert.equal(
    rustNameSortKey("_RNvCs1_5alphaDFG0_NtCs1_4core3ops2Fnp3FooaEL0_3bar"),
    "alpha::core::ops::Fn::Foo::bar|_RNvCs1_5alphaDFG0_NtCs1_4core3ops2Fnp3FooaEL0_3bar",
  );
  assert.equal(
    rustNameSortKey("_RNvCs1_5alphaFKCaaEL_3foo"),
    "alpha::foo|_RNvCs1_5alphaFKCaaEL_3foo",
  );
  assert.equal(
    rustNameSortKey("_RNvNtCs1_5alpha3mod4main.llvm.12345"),
    "alpha::mod::main|_RNvNtCs1_5alpha3mod4main.llvm.12345",
  );
  for (const edge of ["_R", "_RN", "_RC", "_RNvC9999999999_foo", "_RNvCs1_999999999foo"]) {
    assert.equal(rustNameSortKey(edge), edge);
  }
});

const readDataSegmentCount = (bytes) => {
  const readLebAt = (offset) => {
    let value = 0;
    let shift = 0;
    while (true) {
      const byte = bytes[offset++];
      value |= (byte & 0x7f) << shift;
      if ((byte & 0x80) === 0) return [value, offset];
      shift += 7;
    }
  };
  let pos = 8;
  while (pos < bytes.length) {
    const id = bytes[pos++];
    const [len, bodyStart] = readLebAt(pos);
    if (id === 11) {
      const [count] = readLebAt(bodyStart);
      return count;
    }
    pos = bodyStart + len;
  }
  return 0;
};

test("skips memory-packing so zero-padded data gaps do not fragment into microsegments", (t) => {
  const directory = temporary(t);
  const file = join(directory, "data-gap.wasm");
  const zeros = "\\00".repeat(32);
  const input = `(module
    (memory 1)
    (data (i32.const 1024) "alpha${zeros}beta${zeros}gamma")
    (func (export "read") (result i32) (i32.load8_u (i32.const 1024))))`;
  execFileSync("wasm-opt", ["-", "-g", "--quiet", "-o", file], { input });
  assert.equal(readDataSegmentCount(readFileSync(file)), 1);
  execFileSync(process.execPath, [script, file]);
  const bytes = readFileSync(file);
  assert.equal(readDataSegmentCount(bytes), 1);
  const { exports } = new WebAssembly.Instance(new WebAssembly.Module(bytes));
  assert.equal(exports.read(), "a".charCodeAt(0));
});
