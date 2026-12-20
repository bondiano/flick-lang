// Project watches over `flick-repl/0.1` (#1536), driven through the client's
// own connection:
//
//   FLICK_BIN=$PWD/target/debug/flick node --test editors/vscode/scripts/repl-watch.test.mjs

import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { createRequire } from "node:module";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const require = createRequire(import.meta.url);
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const { ReplConnection, newerWatchSnapshot } = require(path.join(root, "repl-protocol.js"));

const calc = (factor) =>
  `module App.Calc exposing (price)\n\nprice : Int -> Int\nlet price x = x * ${factor}\n`;
const cart = "module App.Cart exposing (total)\nimport App.Calc\ntotal : Int\nlet total = App.Calc.price 21\n";

test("an older watch snapshot never replaces a newer one", () => {
  const at = (seq) => ({ seq, revision: seq, watches: [] });
  assert.equal(newerWatchSnapshot(undefined, at(1)).seq, 1);
  assert.equal(newerWatchSnapshot(at(3), at(2)).seq, 3);
  assert.equal(newerWatchSnapshot(at(3), at(3)).seq, 3);
  assert.equal(newerWatchSnapshot(at(3), at(4)).seq, 4);
  assert.equal(newerWatchSnapshot(at(3), { ok: false }).seq, 3);
});

test(
  "real FLICK_BIN: register a watch, follow a saved dependency and read diagnostics",
  { skip: !process.env.FLICK_BIN },
  async (t) => {
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), "flick-vscode-watch-"));
    t.after(() => fs.rmSync(dir, { recursive: true, force: true }));
    fs.mkdirSync(path.join(dir, "src", "App"), { recursive: true });
    fs.writeFileSync(
      path.join(dir, "flick.toml"),
      'schema-version = 1\n\n[project]\nkind = "lib"\nsource-dir = "src"\n',
    );
    const save = (rel, text) => {
      const file = path.join(dir, "src", rel);
      fs.writeFileSync(`${file}.tmp`, text);
      fs.renameSync(`${file}.tmp`, file);
    };
    save("App/Calc.fl", calc(2));
    save("App/Cart.fl", cart);

    const conn = new ReplConnection({ projectRoot: dir, preferStdio: true, extraArgs: ["--watch"] });
    t.after(() => conn.close());
    let shown;
    const updates = [];
    conn.onNotification(({ method, params }) => {
      if (method !== "watch/changed") return;
      shown = newerWatchSnapshot(shown, params);
      updates.forEach((check) => check());
    });
    await conn.connect();

    const { capabilities } = await conn.request("describe");
    assert.equal(capabilities.watch, true);
    assert.equal(capabilities.watchFiles, true);

    const refused = await conn.request("watch/add", { expr: '1 + "a"' });
    assert.equal(refused.ok, false);
    assert.equal(refused.diagnostics[0].range.start.line, 0);

    const added = await conn.request("watch/add", { expr: "App.Cart.total" });
    assert.equal(added.ok, true);
    assert.deepEqual([added.watch.value, added.watch.type], ["42", "Int"]);
    shown = newerWatchSnapshot(shown, await conn.request("watch/list"));
    const before = shown;

    const saved = new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error(`no update: ${JSON.stringify(shown)}`)), 60_000);
      updates.push(() => {
        if (shown.watches[0]?.value === "63") {
          clearTimeout(timer);
          resolve();
        }
      });
    });
    save("App/Calc.fl", calc(3));
    await saved;
    assert.ok(shown.seq > before.seq);
    assert.ok(shown.revision > before.revision);
    assert.equal(shown.watches[0].valueRevision, shown.revision);
  },
);
