import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import { test } from "node:test";

const dir = new URL("../workflows/", import.meta.url);
const read = (file) => readFileSync(new URL(file, dir), "utf8");
const called = ["ci", "vm", "semantic-identity"];
// top-level `permissions:` as { scope: access }
const permissions = (yaml) =>
  Object.fromEntries(
    [...(yaml.match(/^permissions:\n((?:  .+\n)+)/m)?.[1] ?? "").matchAll(/^  ([a-z-]+): (\w+)$/gm)].map((m) => [m[1], m[2]]),
  );

// A called workflow's jobs get at most what the caller grants. The repository
// default token has no pull-requests access, so a caller without the grant
// fails to start (the nightly of 2026-12-20).
for (const file of readdirSync(dir).filter((f) => f.endsWith(".yml"))) {
  const yaml = read(file);
  const calls = called.filter((name) => yaml.includes(`uses: ./.github/workflows/${name}.yml`));
  if (calls.length === 0) continue;
  test(`${file} grants what ${calls.join(", ")} ask for`, () => {
    const granted = permissions(yaml);
    for (const name of calls) {
      for (const [scope, access] of Object.entries(permissions(read(`${name}.yml`)))) {
        assert.equal(granted[scope], access, `${file} must grant ${scope}: ${access} for ${name}.yml`);
      }
    }
  });
}

// In a called workflow github.event_name is the caller's event, so the mode a
// caller passes must come from inputs.mode alone.
for (const name of called) {
  test(`${name} takes the mode a caller passes`, () => {
    const yaml = read(`${name}.yml`);
    assert.match(yaml, /if \[ -n "\$INPUT_MODE" \]; then\n\s+mode="\$INPUT_MODE"/);
    assert.doesNotMatch(yaml, /EVENT_NAME" = "workflow_call"/);
  });
}
