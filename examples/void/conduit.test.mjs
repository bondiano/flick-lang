// Consume the Go application outside the checkout with only its own contract
// sources and the packages and backend pinned by the release fixture.
import { cpSync, mkdtempSync, realpathSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { runRealWorld } from "../conduit/run-realworld.mjs";
import { buildInstalled } from "./fixture.mjs";

test("locked offline Conduit on Go passes RealWorld and releases PostgreSQL", async () => {
  const root = realpathSync(mkdtempSync(join(tmpdir(), "void-conduit-")));
  try {
    for (const project of ["server", "contract"]) {
      for (const file of ["src", "flick.toml"]) {
        cpSync(join(import.meta.dirname, "../conduit", project, file),
          join(root, project, file), { recursive: true });
      }
    }
    buildInstalled(root, join(root, "server"), "go");
    await runRealWorld({ profile: "go", suite: "api", root });
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});
