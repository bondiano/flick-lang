import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

const dist = new URL("../dist/", import.meta.url).href;

// A program over two arenas, a pool and an area, whose argument is how often it borrows a slot.
const main = `
import { bufferPoolMake, bufferPoolRelease, staticArea } from "${dist}core/BufferPool.js";
import { arenaElements } from "${dist}core/Arena.js";
import { bytesFromList, bytesSlice } from "${dist}core/bytes.js";
import { arenaMakeIn, bufferPoolAcquire } from "${dist}rt/arena-owner.js";
import { scopeRun } from "${dist}rt/owner.js";
import { takeEnv } from "${dist}rt/cause.js";
const area = staticArea(35, 100000, 0);
let kept;
export function* main() {
  if (takeEnv("FLICK_MEMORY") !== undefined) throw new Error("a process this one starts would inherit it");
  const turns = Number(process.argv[2]);
  yield scopeRun(function* () {
    const arena = (yield arenaMakeIn(0, 1000)).value;
    const pool = bufferPoolMake(arena, 35, [4, 2], 0).value;
    yield scopeRun(function* () { (yield arenaMakeIn(0, 500)).value.buffer(35, 1, 0); });
    for (let i = 0; i < turns; i++) {
      const lease = bufferPoolAcquire(pool).value;
      if (i === 0) arenaElements(lease);
      bufferPoolRelease(lease);
    }
    if (turns < 0) throw new Error("a defect");
  });
  yield scopeRun(function* () { (yield arenaMakeIn(0, 1200)); });
  if (turns === 7) kept = bytesSlice(0, 4, bytesFromList(new Array(2 ** 20).fill(1)).success).value;
}
export const holds = () => [kept, area];
`;

const files: Readonly<Record<string, string>> = {
  "flick-main.js": `import { runMain } from "${dist}rt/entry.js";\nimport { main } from "./App/Main.js";\nawait runMain(main);\n`,
  "App/Main.js": main,
  "App/Main.js.map": "{}",
  "App.mjs": "",
  ".flick-backend.cbor": "pins",
};

// Another reading of what the compiler hashes: the paths in the order of their bytes.
const identity = (): string => {
  const all = createHash("sha256");
  for (const path of [".flick-backend.cbor", "App.mjs", "App/Main.js", "flick-main.js"]) {
    all.update(`${path}\0${createHash("sha256").update(files[path] ?? "").digest("hex")}`);
  }
  return all.digest("hex");
};

test("a run writes what the runtime counted and what the engine holds, for this very program", () => {
  const dir = mkdtempSync(join(tmpdir(), "flick-memory-log-"));
  try {
    for (const inside of ["App", "node_modules"]) mkdirSync(join(dir, inside));
    for (const [path, text] of Object.entries(files)) writeFileSync(join(dir, path), text);
    writeFileSync(join(dir, "node_modules/other.js"), "");
    const path = join(dir, "run.json");
    const run = (turns: number, log = path): { status: number | null; stderr: string } =>
      spawnSync(process.execPath, ["--import", `${dist}rt/runner/memory.js`, join(dir, "flick-main.js"), `${turns}`], { env: { ...process.env, FLICK_MEMORY: log }, encoding: "utf8" });
    const logged = (turns: number): Record<string, unknown> => {
      const { status, stderr } = run(turns);
      assert.deepEqual([status, stderr], [0, ""]);
      // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- the assertions below check it
      return JSON.parse(readFileSync(path, "utf8")) as Record<string, unknown>;
    };

    const { engine, retained, backing, ...counted } = logged(10);
    assert.deepEqual(counted, {
      schema: 1,
      target: "js",
      artifact: identity(),
      // the two arenas that were open together; the third is larger than each
      peaks: { static: 400000 + 32, buffers: 1500 },
      // two slots of four numbers with three records, and one number with one
      used: 2 * 16 + 3 * 16 + 4 + 16,
      made: { blocks: 4, views: 3, leases: 10, copies: 1 },
    });
    assert.match(String(engine), /^node \d+\.\d+\.\d+, v8 /);
    assert.ok(Number(retained) > Number(backing) && Number(backing) >= 400032 && Number(backing) < 2 ** 20);

    // more turns take no more storage, but they are not free of allocations
    assert.deepEqual(logged(20)["made"], { blocks: 4, views: 3, leases: 20, copies: 1 });
    // four bytes hold the block of a million
    const short = logged(7);
    assert.deepEqual(short["made"], { blocks: 5, views: 4, leases: 7, copies: 2 });
    assert.ok(Number(short["backing"]) >= 2 ** 20 + 400032);

    rmSync(path);
    const failed = run(-1);
    assert.equal(failed.status, 1);
    assert.ok(existsSync(path), "a failed run is a run too");
    const refused = run(1, join(dir, "no/such/run.json"));
    assert.equal(refused.status, 0, "the log changes no exit code");
    assert.match(refused.stderr, /^error: the memory log was not written: /);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
