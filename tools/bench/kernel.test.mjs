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
    import { check, runKernelSuite } from "./tools/bench/kernel.mjs";
    try {
      await runKernelSuite(1, [
        {
          name: "return_step",
          n: 1,
          run() {
            check("return_step", 0, 400000);
          },
        },
      ]);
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
  assert.match(res.stderr, /expected 400000, got 0/);
});
