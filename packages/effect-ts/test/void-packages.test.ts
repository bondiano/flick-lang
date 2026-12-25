import assert from "node:assert/strict";
import { existsSync, globSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { assemble } from "../tools/assemble.ts";

test("two packages cannot own the same adapter module and removed modules leave the build", (t) => {
  const root = mkdtempSync(join(tmpdir(), "flick-providers-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const first = join(root, "first");
  const second = join(root, "second");
  const output = join(root, "assembled");
  for (const dir of [first, second]) mkdirSync(join(dir, "http"), { recursive: true });
  const file = join("http", "handler.ts");
  writeFileSync(join(first, file), "first");
  assemble([first, second], output);
  assert.equal(readFileSync(join(output, file), "utf8"), "first");
  writeFileSync(join(second, file), "second");
  assert.throws(() => assemble([first, second], output), /handler\.ts/);
  rmSync(join(first, file));
  rmSync(join(second, file));
  assemble([first, second], output);
  assert.throws(() => readFileSync(join(output, file)), { code: "ENOENT" });
});

test("every Void foreign binding resolves through the published Effect adapter paths", async () => {
  const owners = new Map<string, string>();
  const exports = new Map<string, Set<string>>();
  for (const owner of ["void-http", "void-rpc", "void-browser"]) {
    const src = new URL(`../../${owner}/src/`, import.meta.url);
    const files = globSync("**/*.fl", { cwd: src });
    assert.ok(files.length, `missing ${owner} sources`);
    for (const file of files) {
      const source = readFileSync(new URL(file, src), "utf8");
      for (const line of source.split("\n")) {
        if (!line.startsWith("foreign ")) continue;
        const [, key, name] = / from "flick:([^"]+)" "([^"]+)"/.exec(line) ?? [];
        assert.ok(key && name, `${owner}/${file}: ${line}`);
        // A provider can expose one implementation through several signatures.
        // The shared runtime itself supplies identity and other core helpers.
        const path = key === "rt" ? "" : key.startsWith("runner/") ? `/${key}` : `/effect/${key}`;
        if (path) {
          const implementation = new URL(`../effect-ts${path}.ts`, src);
          assert.ok(existsSync(implementation), `missing ${owner} implementation of ${key}`);
          const binding = `${key}.${name}`;
          assert.equal(owners.get(binding) ?? owner, owner, `multiple owners of ${binding}`);
          owners.set(binding, owner);
        }
        const names = exports.get(path) ?? new Set<string>();
        names.add(name);
        exports.set(path, names);
      }
    }
  }
  await Promise.all([...exports].map(async ([path, names]) => {
    const mod: unknown = await import(`@flick-lang/effect-ts${path}`);
    assert.ok(mod !== null && typeof mod === "object");
    for (const name of names) assert.ok(Object.hasOwn(mod, name), `missing ${path}.${name}`);
  }));
});
