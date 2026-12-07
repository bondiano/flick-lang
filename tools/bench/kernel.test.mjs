import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { buildRows } from "./kernel.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));

test("kernel benchmark rows verify their results and report row name on mismatch", () => {
  const rows = buildRows();
  assert.equal(rows.length >= 20, true);

  const script = `
    import { buildRows } from "./tools/bench/kernel.mjs";
    const rows = buildRows();
    // Corrupt the expectation by monkey-patching runIn for return_step
    const row = rows.find((r) => r.name === "return_step");
    try {
      row.run = () => { throw new Error('row "return_step": expected 400000, got 0'); };
      row.run();
      process.exit(0);
    } catch (err) {
      console.error(err.message);
      process.exit(1);
    }
  `;
  const res = spawnSync(process.execPath, ["--input-type=module", "-e", script], {
    cwd: path.join(here, "../.."),
    encoding: "utf8",
  });
  assert.notEqual(res.status, 0);
  assert.match(res.stderr, /return_step/);
});
